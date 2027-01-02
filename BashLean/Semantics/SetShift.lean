import BashLean.OS.Env

/-!
# The `set` and `shift` builtins

Positional parameters are shell state, not `environ`, so `set` and
`shift` operate on a `List String` carried alongside `Env`. The
shell options themselves are not modelled: only the positional
parameters and the status are observable.
-/

namespace BashLean.Semantics

open BashLean.OS

/-- The option-name form of `set`: only `-o` / `+o` take a name.
A bare `-o` or `+o` reports the options (stdout, not modelled), so
the parameters are left unchanged and the status is 0. A name is
valid when it is one of the names `set -o` reports; the toggle
itself is not modelled, so any valid name leaves the parameters
unchanged and reports 0. An unknown name reports 1. -/
def setOptNameValid (s : String) : Bool :=
  s ∈ ["allexport", "braceexpand", "emacs", "errexit", "errtrace", "functrace",
    "hashall", "histexpand", "history", "ignoreeof", "interactive-comments",
    "keyword", "monitor", "noclobber", "noexec", "noglob", "nolog", "notify",
    "nounset", "onecmd", "physical", "pipefail", "posix", "privileged",
    "verbose", "vi", "xtrace"]

/-- The letters `set` accepts in a `-` / `+` cluster (excluding
`o`, which takes an option name). -/
def setFlagLetters : List Char := "abefhkmnptuvxBCEHPT".toList

/-- Scan one `-` / `+` cluster's letters from the left, threading
the arguments after the cluster. A bad letter reports status 2
(and `none` for the params). An `o` consumes the next argument as
an option name: a valid name reports 0, an unknown name reports
1, and no following argument reports the option list (status 0).
Letters after an `o` in the same cluster are still scanned, so a
bad letter there still reports 2. The params component is `none`
when the cluster made no positional assignment, meaning the
current parameters are kept. -/
def scanSetCluster (letters : List Char) (rest : List String) :
    Option (Option (List String) × UInt8) :=
  match letters with
  | [] => some (none, 0)
  | 'o' :: more =>
    match rest with
    | [] => some (none, 0)
    | name :: rest' =>
      if setOptNameValid name then
        match more with
        | [] => some (if rest'.isEmpty then none else some rest', 0)
        | _ :: _ =>
          match scanSetCluster more rest' with
          | none => none
          | some (params, st) => some (params, st)
      else some (none, 1)
  | c :: more =>
    if c ∈ setFlagLetters then scanSetCluster more rest else none

/-- Parse `set` arguments, starting from the current parameters.
Returns `some (params, status)` when the arguments are valid, or
`none` when an option letter is unknown (status 2). The shell
options themselves are not modelled, so only the positional
parameters and the status are observable: a command that sets
only flags (or reports the options) leaves the parameters
unchanged. `--` ends option parsing and is not itself a
parameter; `-` alone and `+` alone leave the parameters
unchanged. Once a non-option argument appears, it and everything
after it are the new positional parameters. -/
def parseSetArgs (params : List String) : List String → Option (List String × UInt8)
  | [] => none
  | "--" :: rest => some (rest, 0)
  | "-" :: rest => some (if rest.isEmpty then params else rest, 0)
  | "+" :: rest => some (if rest.isEmpty then params else rest, 0)
  | arg :: rest =>
    if arg.startsWith "-" && arg.length > 1 then
      match arg.toList with
      | _ :: letters =>
        match scanSetCluster letters rest with
        | none => none
        | some (newParams, st) => some (newParams.getD params, st)
      | [] => some (params, 0)
    else if arg.startsWith "+" && arg.length > 1 then
      match arg.toList with
      | _ :: letters =>
        match scanSetCluster letters rest with
        | none => none
        | some (newParams, st) => some (newParams.getD params, st)
      | [] => some (params, 0)
    else some (arg :: rest, 0)

/-- `set` with no arguments prints the environment (stdout, not
modelled), so the parameters are unchanged and the status is 0. -/
def evalSetBuiltin (params : List String) (args : List String) : Option (UInt8 × List String) :=
  match args with
  | [] => some (0, params)
  | _ =>
    match parseSetArgs params args with
    | some (newParams, st) => some (st, newParams)
    | none => some (2, params)

/-- Parse a `shift` count the way Bash does: surrounding whitespace
is ignored, an optional `+` is allowed, and the digits parse as
base 8 when they start with `0` and base 10 otherwise, wrapping
modulo 2^64. A leading `0` with an 8 or 9 digit falls back to base
10 (so `08` parses as 8, and is then out of range), while `0x…`
and other non-digits are invalid. -/
def shiftCount? (s : String) : Option Nat :=
  let digits := (match s.trimAscii.toString.toList with | '+' :: cs => cs | '-' :: cs => cs | cs => cs)
  if digits.isEmpty || !digits.all (fun c => 48 ≤ c.toNat && c.toNat ≤ 57) then none
  else
    let base := if digits.length > 1 && digits.head? == some '0' then 8 else 10
    let badOctal := base == 8 && digits.any (fun c => c == '8' || c == '9')
    let base' := if badOctal then 10 else base
    let value := digits.foldl (fun acc c => (acc * base' + (c.toNat - 48)) % (2 ^ 64)) 0
    some value

/-- `shift` drops `n` positional parameters (one by default). A
count past the end or a negative count reports 1 with the
parameters unchanged; a non-numeric argument or more than one
argument reports 2, as in Bash. -/
def evalShiftBuiltin (params : List String) (args : List String) : Option (UInt8 × List String) :=
  match args with
  | [] =>
    if params.isEmpty then some (1, params) else some (0, params.tail)
  | [s] =>
    if s.trimAscii.toString.startsWith "-" then
      match shiftCount? s with
      | some 0 => some (0, params)
      | some _ => some (1, params)
      | none => some (2, params)
    else
      match shiftCount? s with
      | none => some (2, params)
      | some n =>
        if n > params.length then some (1, params)
        else some (0, params.drop n)
  | _ :: _ => some (2, params)


end BashLean.Semantics
