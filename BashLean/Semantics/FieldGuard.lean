import BashLean.Semantics.StaticWord

/-!
# Field-splitting and pathname-expansion guard

The static word expansion in `BashLean.Semantics.StaticWord` gives one
byte string per word. Bash 5.2 then splits the result of an *unquoted*
expansion into fields on `IFS` and pathname-expands it when it contains
an unquoted glob metacharacter (`*`, `?` or `[`). Neither step is
modelled here, so a word whose expansion reaches either step must be
rejected with `none` rather than reported as the single field the
static expansion produced: with `X='true false'`, `$X` runs `true` with
the argument `false`, not a command named `true false`.

The guard is checked on the *parts* of the word, not on the joined
string, so a literal space or a `*` inside quotes, or a quoted empty
expansion, is accepted exactly as before, and the check is a pure
function of the word and the environment. A word is rejected when one
of its unquoted parts is a substitution (a parameter, an arithmetic
expansion, or a brace arm or sequence containing one) whose statically
determined expansion contains a character of the current `IFS`, or an
unquoted glob metacharacter; a word is also rejected when its
expansion is not a single word at all (a brace expansion that yields
zero or several words), which the static layer already reports as
`none`. An unset `IFS` defaults to space, tab and newline; an empty
`IFS` disables splitting, as in Bash. A part that is not a substitution
(literals, escapes, quotes, tilde, glob parts themselves) contributes
its characters literally and cannot split, so it is not checked: only
expansion results are split or glob-expanded in Bash, and a literal
glob part is rejected separately by the single-word expander.

This is the fail-closed boundary of the same kind as the ones in
`StaticWord`: a construct the model cannot evaluate is refused, never
approximated. Word splitting and pathname expansion themselves are
not modelled; the guard keeps the evaluator from claiming them.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The characters that split an unquoted expansion in the current
environment: the characters of `IFS`, or space, tab and newline when
`IFS` is unset. An empty `IFS` disables splitting. -/
def ifsChars (env : Env) : List Char :=
  match Env.lookup env "IFS" with
  | none => [' ', '\t', '\n']
  | some v => v.toList

/-- Does a statically determined byte string contain a character of
`IFS`? Invalid UTF-8 bytes are not `IFS` characters: the caller has
already decoded the expansion to a string, so this predicate is only
used on the decoded form. -/
def hasIfsChar (env : Env) (s : String) : Bool :=
  s.toList.any fun c => (ifsChars env).contains c

/-- Does a statically determined byte string contain an unquoted glob
metacharacter? -/
def hasGlobChar (s : String) : Bool :=
  s.toList.any fun c => c == '*' || c == '?' || c == '['

/-- A part that is a substitution whose expansion must be checked for
splitting and globbing. -/
def isUnquotedSubst (p : WordPart) : Bool :=
  match p with
  | .parameter _ | .arithmetic _ _ => true
  | .alternatives _ _ _ | .sequence _ _ _ => true
  | _ => false

/-- The statically determined expansion of one unquoted substitution
part, as a string, or `none` when the part is not a substitution or
its expansion is dynamic. -/
def unquotedSubstString? (env : Env) (p : WordPart) : Option String :=
  match p with
  | .parameter _ | .arithmetic _ _ =>
    (expandPart env p).bind fun bytes => String.fromUTF8? (List.toByteArray bytes)
  | .alternatives _ _ _ | .sequence _ _ _ =>
    match staticWords? env ⟨⟨0, 0⟩, [p]⟩ with
    | some [bytes] => String.fromUTF8? (List.toByteArray bytes)
    | _ => none
  | _ => none

/-- Whether an unquoted substitution part's expansion must be rejected:
it contains an `IFS` character or a glob metacharacter. A dynamic
expansion is `none` here and is already rejected by the static
expander, so it does not need a second rejection. -/
def substNeedsSplitOrGlob (env : Env) (p : WordPart) : Bool :=
  match unquotedSubstString? env p with
  | some s => hasIfsChar env s || hasGlobChar s
  | none => false

/-- Whether every unquoted substitution part of a word expands to a
single field with no glob metacharacters. Quoted parts are exempt:
Bash never splits or glob-expands inside quotes. -/
def fieldGuard (env : Env) (w : Word) : Bool :=
  w.parts.all fun p =>
    match p with
    | .doubleQuoted _ | .singleQuoted _ | .ansiCQuoted _ | .localized _ => true
    | .parameter _ | .arithmetic _ _ | .alternatives _ _ _ | .sequence _ _ _ =>
      !substNeedsSplitOrGlob env p
    | _ => true

/-- Expand argument words, in order. An unquoted empty expansion yields no
field; a quoted word always yields one field, possibly empty. A word whose
unquoted expansion contains an `IFS` character or a glob metacharacter is
rejected by `fieldGuard`: Bash splits and glob-expands it, which this layer
does not model. -/
def expandArgs (env : Env) : List Word → Option (List String)
  | [] => some []
  | w :: ws =>
    if !fieldGuard env w then none
    else
      match staticString? env w with
      | none => none
      | some s =>
        match expandArgs env ws with
        | none => none
        | some rest =>
            if s.isEmpty && !wordHasQuotedPart w then some rest
            else some (s :: rest)

end BashLean.Semantics
