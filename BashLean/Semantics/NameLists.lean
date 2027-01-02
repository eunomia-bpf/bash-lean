import BashLean.Parser.Parser
import BashLean.OS.Env
import BashLean.Syntax.Ast

/-!
# Name lists and scalar indices

The `${!prefix*}` / `${!prefix@}` name lists and the
`${!name[@]}` / `${!name[*]}` scalar indices over `Env`, plus the
prefix matching and first-character `IFS` separator they share.
Kept apart from `BashLean.Semantics.StaticWord` so that module
stays under the line cap.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- Is `s` a plain variable name? -/
def isVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlpha || d.isDigit || d == '_')

/-- Character-list form of `hasNamePrefix`. -/
def hasNamePrefixList : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => (p == c) && hasNamePrefixList ps cs

/-- Does `name` begin with `prefix`, on character lists? -/
def hasNamePrefix (stem name : String) : Bool :=
  hasNamePrefixList stem.toList name.toList

/-- Deduplicate a name list, keeping the first occurrence. -/
def dedupNamesAux : List String → List String → List String
  | [], seen => seen
  | n :: ns, seen =>
    if n ∈ seen then dedupNamesAux ns seen
    else dedupNamesAux ns (n :: seen)

def dedupNames (l : List String) : List String := (dedupNamesAux l []).reverse

/-- The names in `env` beginning with `prefix`, once each, in order. -/
def matchingNames (env : Env) (stem : String) : List String :=
  dedupNames ((env.map Prod.fst).filter (hasNamePrefix stem))

/-- The separator joining a `${!prefix*}` result: the UTF-8 bytes of
the first character of `IFS`, so a multibyte separator is kept whole
rather than truncated to its low byte. -/
def starSeparator (env : Env) : List UInt8 :=
  match Env.lookup env "IFS" with
  | none => [32]
  | some "" => []
  | some v => match v.toList with
    | [] => []
    | c :: _ => (String.singleton c).toUTF8.toList

/-- Expand `${!prefix*}` and `${!prefix@}`. Empty or invalid prefixes
reject; an empty match is empty. -/
def expandNames (env : Env) (stem : ByteArray) (mode : AllElements) :
    Option (List UInt8) :=
  match String.fromUTF8? stem with
  | some stemStr =>
    if stemStr.isEmpty || !isVarName stemStr then none
    else some (List.intercalate
      (match mode with | .at => [32] | .star => starSeparator env)
      ((matchingNames env stemStr).map (fun n => n.toUTF8.toList)))
  | none => none

/-- Expand `${!name[@]}` and `${!name[*]}`: the indices of a variable.
Under the scalar reading of `Env` a set variable has the single index
`0`, including a set-but-empty value, and an unset variable has no
indices. A name that is not a plain variable name or not valid UTF-8
is a bad substitution and rejects with `none`, as in Bash. -/
def expandIndices (env : Env) (name : ByteArray) (_mode : AllElements) : Option (List UInt8) :=
  match String.fromUTF8? name with
  | some n =>
    if !isVarName n then none
    else match Env.lookup env n with
      | some _ => some [48]
      | none => some []
  | none => none


end BashLean.Semantics
