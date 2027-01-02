import BashLean.Semantics.ExitFlow
import BashLean.Semantics.Redirection

/-! # `exit` argument handling

The `exit` builtin's argument parsing, as in Bash 5.2: a signed
decimal (not an arithmetic constant) modulo 256, leading whitespace
skipped, trailing space or tab only, signed 64-bit bounds, a leading
`--` terminator, and `2` for a bad argument or `1` for extra
arguments after a valid first argument. -/

namespace BashLean.Semantics

/-- Whether `c` is whitespace Bash skips before an `exit` argument:
space, tab, newline, carriage return, vertical tab and form feed. -/
def exitLeadingSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

/-- The status of one `exit` argument, or `none` when Bash reports
it as not a number. Leading whitespace is skipped and a single
optional sign is accepted; the rest must be decimal digits and
then only spaces or tabs may follow, as in Bash 5.2. The value is
decimal, not an arithmetic constant: `exit 010` is `10` and
`exit 0x10` is rejected. The magnitude is a signed 64-bit integer:
past `9223372036854775807`, or below `-9223372036854775808`, is
rejected. A valid value is reduced modulo 256, so `-1` is `255`
and `256` is `0`. -/
def exitIntValue? (s : String) : Option UInt8 :=
  let chars := s.toList.dropWhile exitLeadingSpace
  let chars := chars.reverse.dropWhile (fun c => c == ' ' || c == '\t') |>.reverse
  let (neg, digits) := match chars with
    | '-' :: rest => (true, String.ofList rest)
    | '+' :: rest => (false, String.ofList rest)
    | _ => (false, String.ofList chars)
  if digits.isEmpty then none
  else (digitsValue? digits).bind fun n =>
    if neg then
      if n ≤ 9223372036854775808 then some ((256 - n % 256) % 256).toUInt8 else none
    else if n ≤ 9223372036854775807 then some (n % 256).toUInt8 else none

/-- `exit` on arguments after any leading `--` terminator. No
argument takes the previous status; a single integer ends the
shell with its value modulo 256 and a single bad argument ends
it with `2`; extra arguments end it with `1` when the first
argument is a valid integer and `2` when it is not. -/
def exitFlowArgs (prev : UInt8) (args : List String) : Option ExitFlow :=
  match args with
  | [] => some (.exit prev)
  | [s] =>
    match exitIntValue? s with
    | some st => some (.exit st)
    | none => some (.exit 2)
  | s :: _ =>
    match exitIntValue? s with
    | some _ => some (.exit 1)
    | none => some (.exit 2)

/-- What `exit` does with its arguments, as in Bash 5.2. A leading
`--` is a terminator, so `exit -- 3` is `3` and a bare `exit --`
takes the previous status. Every other list also ends the shell:
a bad or out-of-range argument gives `2`, and extra arguments
give `1` when the first argument is valid and `2` when it is
not. -/
def exitFlow (prev : UInt8) (args : List String) : Option ExitFlow :=
  match args with
  | "--" :: rest => exitFlowArgs prev rest
  | _ => exitFlowArgs prev args

end BashLean.Semantics
