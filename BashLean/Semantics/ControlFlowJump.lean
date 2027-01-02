import BashLean.Semantics.ExitFlow
import BashLean.Semantics.Redirection

namespace BashLean.Semantics

open BashLean.OS

/-- Trim leading and trailing spaces and tabs, as Bash's numeric
parser does. Other whitespace is not trimmed. -/
def trimWs (s : String) : String :=
  String.ofList (trimLeft (trimRight s.toList))
where
  trimLeft : List Char → List Char
    | ' ' :: rest => trimLeft rest
    | '\t' :: rest => trimLeft rest
    | cs => cs
  trimRight : List Char → List Char
    | [] => []
    | c :: rest =>
      let r := trimRight rest
      if r.isEmpty && (c == ' ' || c == '\t') then [] else c :: r

/-- The outcome of parsing a `break` / `continue` argument list:
a count, or too many arguments (a normal status `2` in Bash). -/
inductive JumpParse where
  | count : Nat → JumpParse
  | tooMany : JumpParse
  deriving DecidableEq, Repr

/-- Parse the argument of `break` / `continue` (already expanded).
A single leading `--` is consumed. No argument means level `1`.
The argument must be an optionally signed decimal integer: a
leading `+` / `-` and leading zeros are accepted, as is leading
and trailing space and tab. Negative values collapse to `0` (out
of range), matching Bash's out-of-range handling. Two or more
arguments report `tooMany` when the first is numeric; a
non-numeric, empty, or whitespace-only first argument is `none`
(a fatal error, status `2`, in Bash). -/
def jumpParse : List String → Option JumpParse
  | [] => some (.count 1)
  | ["--"] => some (.count 1)
  | ("--" :: rest) =>
    match rest with
    | [] => some (.count 1)
    | [s] => signedValue? s |>.map (.count ·)
    | s :: _ :: _ =>
      if (signedValue? s).isSome then some .tooMany else none
  | [s] => signedValue? s |>.map (.count ·)
  | s :: _ :: _ =>
    if (signedValue? s).isSome then some .tooMany else none
where
  signedValue? (s : String) : Option Nat :=
    let t := trimWs s
    match t.toList with
    | [] => none
    | '+' :: rest => boundedDigits? (String.ofList rest)
    | '-' :: rest =>
      match boundedDigits? (String.ofList rest) with
      | none => none
      | some 0 => some 0
      | some _ => some 0
    | _ => boundedDigits? t
  /-- Parse a decimal digit string, rejecting values above the
  signed 64-bit bound Bash parses counts with. -/
  boundedDigits? (s : String) : Option Nat :=
    match digitsValue? s with
    | none => none
    | some v => if v ≤ 9223372036854775807 then some v else none

end BashLean.Semantics
