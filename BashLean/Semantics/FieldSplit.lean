import BashLean.Semantics.StaticWord
import BashLean.Semantics.Brace
import BashLean.Parser.AnsiC

/-! # Field splitting on `IFS`

Bash splits the result of an *unquoted* expansion into fields at
`IFS` characters, then pathnames-expands each field. This module is
the splitting half of that step; pathname expansion (globbing)
stays outside it, so a field containing an unquoted `*`, `?` or
`[` is rejected by the caller rather than approximated.

Splitting is per expansion, not per word: quoted text, literals
and escapes glue the fields around an expansion, and a word with
no splittable expansion keeps its single field even when its value
contains an `IFS` character. A brace alternative is one expansion
result, so each alternative is split on its own before the
surrounding parts are glued.

`IFS` is read from `Env`, as elsewhere in the semantics. Unset
`IFS` means the default `space`, `tab`, `newline`; empty `IFS`
disables splitting. Only space, tab and newline count as
*whitespace* IFS characters; every other IFS character is a
non-whitespace delimiter. The splitter follows Bash 5.2:

- A run of whitespace IFS characters is one delimiter and drops
  leading and trailing whitespace: `" a b "` gives `a`, `b`.
- A non-whitespace IFS character is a delimiter of its own, and
  every such character emits the field before it, empty or not:
  `"a::b"` gives `a`, ``, `b`, and a leading one produces a
  leading empty field (`":a"` gives ``, `a`), while a trailing one
  is dropped (`"a:"` gives `a`).
- A whitespace run adjoining a non-whitespace delimiter is
  absorbed by that delimiter: `"a: b"` gives `a`, `b`, and the
  empty field between two non-whitespace delimiters survives
  (`"a::b"`); `" :a"` gives ``, `a` and `"a: "` gives `a`.

The state machine carries `pending`, the field accumulated so far
from *splittable* expansions only, and `anchored`, whether the
word so far has any quoted or literal content: an empty expansion
contributes no field when the whole word is splittable and empty,
but `pre$X`, `$X"x"` and `"$X"` each keep one field.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.Parser BashLean.OS

/-- The field-splitting state while scanning a word left to right.
`pending` is the current field built only from splittable
expansions, stored reversed. `anchored` records quoted or literal
content, which makes an empty word still one field. -/
inductive SplitState where
  | start
  | inField (pending : List Char) (anchored : Bool)
  | afterSep (pending : List Char) (anchored : Bool)
deriving DecidableEq, Repr

/-- Whether `c` is an `IFS` character, classified as whitespace or
non-whitespace, from the parsed `IFS` value. -/
inductive IfsClass where
  | ws
  | nonWs
deriving DecidableEq, Repr

/-- Classify a character against the `IFS` value: whitespace means
space, tab or newline in `IFS`; non-whitespace means any other
character in `IFS`; `none` means not in `IFS`. -/
def ifsClass (ifs : String) (c : Char) : Option IfsClass :=
  if ifs.toList.contains c && (c == ' ' || c == '\t' || c == '\n') then some .ws
  else if ifs.toList.contains c then some .nonWs
  else none

/-- The `IFS` value for splitting: unset means the default
space-tab-newline, set means its value (possibly empty). -/
def splitIfs (env : Env) : String :=
  match Env.lookup env "IFS" with
  | none => " \t\n"
  | some v => v

/-- Emit one finished field, keeping empty fields only when the
field was anchored (quoted or literal content was glued to it).
An empty unquoted expansion produces no field. -/
def emitField (fields : List String) (pending : List Char) (anchored : Bool) :
    List String :=
  if pending.isEmpty && !anchored then fields
  else fields ++ [String.ofList pending.reverse]

/-- Advance the splitter by one character of a splittable expansion,
threading the fields emitted so far. Whitespace IFS characters
open or extend a separator run, keeping the field in `afterSep`;
a non-whitespace IFS character emits the field before it (empty
or not) and opens a new empty field, absorbing any whitespace run
before it. -/
def splitChar (ifs : String) (fields : List String) (state : SplitState)
    (c : Char) : List String × SplitState :=
  match state, ifsClass ifs c with
  | .start, some .ws => (fields, .afterSep [] false)
  | .start, some .nonWs => (fields ++ [""], .afterSep [] false)
  | .start, none => (fields, .inField [c] false)
  | .inField pending anchored, some .ws => (fields, .afterSep pending anchored)
  | .inField pending anchored, some .nonWs =>
      (emitField fields pending anchored, .afterSep [] false)
  | .inField pending anchored, none => (fields, .inField (c :: pending) anchored)
  | .afterSep pending anchored, some .ws => (fields, .afterSep pending anchored)
  | .afterSep pending _, some .nonWs =>
      (fields ++ [String.ofList pending.reverse], .afterSep [] false)
  | .afterSep pending anchored, none =>
      (emitField fields pending anchored, .inField [c] false)

/-- Finish a word: the pending field is emitted unless it is an
empty unanchored field left by a trailing separator. A word that
never left `start` (no parts, or only empty splittable expansions)
yields no fields. -/
def finishWord (fields : List String) : SplitState → List String
  | .start => fields
  | .inField pending anchored => emitField fields pending anchored
  | .afterSep pending anchored => emitField fields pending anchored

/-- Whether a word part's expansion is splittable by `IFS` in Bash:
unquoted parameter expansions, arithmetic expansions and tilde
prefixes are. Quoted parts, literals, escapes, continuations and
glob operators are literal text. Brace alternatives and sequences
are handled by the word-list layer, which splits each alternative
on its own. -/
def isSplittable : WordPart → Bool
  | .parameter _ => true
  | .arithmetic _ _ => true
  | .tilde _ => true
  | _ => false

/-- Expand one part to the bytes that must be glued (literal text)
or split (an unquoted expansion), or reject when the part is
dynamic. Glob parts expand through `expandPart`, which rejects
them, so an unquoted glob metacharacter fails closed here. -/
def partBytes (env : Env) : WordPart → Option (List UInt8)
  | .literal b => some b.toList
  | .escaped b => some [b]
  | .continuation => some []
  | .singleQuoted b => some b.toList
  | .ansiCQuoted spelling =>
    match decodeAnsiC .utf8 spelling with
    | .ok b => some b.toList
    | .error _ => none
  | .doubleQuoted parts => whenQuotedOk parts (expandParts env parts)
  | .localized parts => whenQuotedOk parts (expandParts env parts)
  | .tilde stem => expandTilde env stem
  | .parameter (.bare p) => expandParam env p
  | .parameter (.braced indirect p op) => expandBraced env indirect p op
  | .parameter (.names stem mode) => expandNames env stem mode
  | .parameter (.indices name mode) => expandIndices env name mode
  | .arithmetic _ parts => expandArith env parts
  | _ => none

/-- Apply one expanded part to a splitting state: split it on `IFS`
when the part is splittable, glue it (anchoring the field)
otherwise. Non-UTF-8 bytes reject with `none`. -/
def applyPartBytes (ifs : String) (p : WordPart) (bs : List UInt8)
    (fields : List String) (state : SplitState) :
    Option (List String × SplitState) :=
  if isSplittable p then
    match String.fromUTF8? bs.toByteArray with
    | none => none
    | some s => some (s.toList.foldl (fun acc c => splitChar ifs acc.1 acc.2 c) (fields, state))
  else
    match String.fromUTF8? bs.toByteArray with
    | none => none
    | some s =>
      match state with
      | .start => some (fields, .inField s.toList.reverse true)
      | .inField pending _ => some (fields, .inField (s.toList.reverse ++ pending) true)
      | .afterSep pending anchored =>
          some (emitField fields pending anchored, .inField s.toList.reverse true)

mutual
/-- Expand a part list from one starting state into a list of
resulting states, branching at brace parts. `fuel` bounds the
recursion; each call spends one unit of fuel for the head part
and each brace arm is strictly smaller than the part list that
contains it, so fuel `listMeasure ps + 1` suffices, as in
`expandPartsWords`. -/
def expandStates (env : Env) (ifs : String) (fuel : Nat)
    (state : List String × SplitState) : List WordPart →
    Option (List (List String × SplitState))
  | [] => some [state]
  | p :: ps => match fuel with
    | 0 => none
    | fuel + 1 =>
      match expandPartStates env ifs fuel p state with
      | none => none
      | some states =>
        states.flatMapM fun state' => expandStates env ifs fuel state' ps

/-- Expand one word part from one state into a list of states.
Brace alternatives branch, sequences enumerate, and every other
part transforms the state through its expanded bytes. -/
def expandPartStates (env : Env) (ifs : String) (fuel : Nat) (p : WordPart)
    (state : List String × SplitState) :
    Option (List (List String × SplitState)) :=
  match p with
  | .alternatives first second rest =>
    (first :: second :: rest).flatMapM fun arm =>
      expandStates env ifs fuel state arm
  | .sequence start stop step =>
    match expandSequence start stop step with
    | none => none
    | some seqs => seqs.mapM fun bs =>
        match String.fromUTF8? bs.toByteArray with
        | none => none
        | some s => some (state.1, .inField s.toList.reverse true)
  | _ =>
    match partBytes env p with
    | none => none
    | some bs => (applyPartBytes ifs p bs state.1 state.2).map fun out => [out]
end

/-- The field strings of a word, splitting unquoted expansions on
`IFS` (read from `env`) and gluing quoted and literal text. Empty
unquoted expansions yield no field; a quoted or literal word
always yields at least one. -/
def expandWordFields (env : Env) (w : Word) : Option (List String) :=
  match expandStates env (splitIfs env) (listMeasure w.parts + 1) ([], .start) w.parts with
  | some [] => none
  | some outs => some (outs.flatMap fun (fields, state) => finishWord fields state)
  | none => none

end BashLean.Semantics
