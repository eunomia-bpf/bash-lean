import BashLean.Semantics.ControlFlow
import BashLean.Semantics.StaticWord
import BashLean.Parser.Parser

open BashLean.Syntax BashLean.Semantics BashLean.Parser BashLean.OS BashLean.PosixFS

/-- The value of a single hex digit, or `none` for anything else. -/
private def hexDigitVal : Char → Option Nat
  | c => if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
         else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
         else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
         else none

/-- Decode a pair of hex digits, or `none` when either is invalid. -/
private def hexPair (hi lo : Char) : Option UInt8 :=
  match hexDigitVal hi, hexDigitVal lo with
  | some h, some l => some (h * 16 + l).toUInt8
  | _, _ => none

/-- Decode a base-16 field to its bytes. An odd-length field or a
non-hex digit rejects the whole frame. -/
private def unhex : String → Option ByteArray
  | "" => some ByteArray.empty
  | s =>
    if s.length % 2 = 1 then none
    else
      let rec go : List Char → List UInt8 → Option (List UInt8)
        | [], acc => some acc.reverse
        | hi :: lo :: rest, acc =>
          match hexPair hi lo with
          | some b => go rest (b :: acc)
          | none => none
        | _ :: _, _ => none
      (go s.toList []).map List.toByteArray

/-- Hex-encode a byte list, two lower-case digits per byte. -/
private def hexOf : List UInt8 → String
  | [] => ""
  | b :: rest =>
    let digits := "0123456789abcdef".toList
    digits[b.toNat / 16]!.toString ++ digits[b.toNat % 16]!.toString ++ hexOf rest

/-- Parse `name=hexvalue` bindings in fixture order. A binding
whose name is not a plain variable name, or whose value does not
decode, rejects the whole frame. -/
private def parseBindings : List String → Option Env
  | [] => some []
  | field :: rest =>
    match field.splitOn "=" with
    | [name, hex] =>
      match unhex hex with
      | some bytes =>
        match String.fromUTF8? bytes with
        | some val =>
          if isVarName name then
            match parseBindings rest with
            | some env => some ((name, val) :: env)
            | none => none
          else none
        | none => none
      | none => none
    | _ => none

/-- The initial environment for a frame, built from its binding
fields. -/
private def initialEnv (bindings : List String) : Option Env :=
  parseBindings bindings

/-- The watched bindings of an environment as a space-separated
list, `-` for an unset name. -/
private def watchedVals (env : Env) (watched : List String) : String :=
  String.intercalate " " (watched.map fun n =>
    match Env.lookup env n with
    | some s => s
    | none => "-")

/-- The ` | <watched>` suffix of an observation, or empty when no
variable is watched. -/
private def watchedSuffix (env : Env) (watched : List String) : String :=
  if watched.isEmpty then "" else " | " ++ watchedVals env watched

/-- Whether an expression writes to an array element that the scalar
environment cannot represent: an assignment, compound assignment,
or increment or decrement of a subscript whose index is a literal
other than `0`. Index-`0` writes collapse onto the scalar binding
(`scalarWrite`), but a write to a nonzero index has no scalar
image, so the frame reports `none` rather than a value that
drops the write. -/
private def writesNonzeroIndex : Arith → Bool
  | .assignSub _ (.lit n) _ | .addAssignSub _ (.lit n) _ | .subAssignSub _ (.lit n) _
  | .mulAssignSub _ (.lit n) _ | .divAssignSub _ (.lit n) _ | .modAssignSub _ (.lit n) _
  | .shlAssignSub _ (.lit n) _ | .shrAssignSub _ (.lit n) _ | .bitAndAssignSub _ (.lit n) _
  | .bitXorAssignSub _ (.lit n) _ | .bitOrAssignSub _ (.lit n) _ => n ≠ 0
  | .preIncSub _ (.lit n) | .preDecSub _ (.lit n) | .postIncSub _ (.lit n)
  | .postDecSub _ (.lit n) => n ≠ 0
  | .neg e | .pos e | .not e | .bitNot e => writesNonzeroIndex e
  | .add l r | .sub l r | .mul l r | .div l r | .mod l r | .pow l r | .shl l r | .shr l r
  | .lt l r | .le l r | .gt l r | .ge l r | .eq l r | .ne l r | .bitAnd l r | .bitXor l r
  | .bitOr l r | .land l r | .lor l r | .comma l r => writesNonzeroIndex l || writesNonzeroIndex r
  | .ternary c t e => writesNonzeroIndex c || writesNonzeroIndex t || writesNonzeroIndex e
  | .assign _ e | .addAssign _ e | .subAssign _ e | .mulAssign _ e | .divAssign _ e
  | .modAssign _ e | .shlAssign _ e | .shrAssign _ e | .bitAndAssign _ e
  | .bitXorAssign _ e | .bitOrAssign _ e => writesNonzeroIndex e
  | .assignSub _ idx e | .addAssignSub _ idx e | .subAssignSub _ idx e | .mulAssignSub _ idx e
  | .divAssignSub _ idx e | .modAssignSub _ idx e | .shlAssignSub _ idx e
  | .shrAssignSub _ idx e | .bitAndAssignSub _ idx e | .bitXorAssignSub _ idx e
  | .bitOrAssignSub _ idx e => writesNonzeroIndex idx || writesNonzeroIndex e
  | .subscript _ idx | .preIncSub _ idx | .preDecSub _ idx | .postIncSub _ idx
  | .postDecSub _ idx => writesNonzeroIndex idx
  | _ => false

/-- Report one arithmetic-text frame: `ok <value>` with the watched
bindings of the resulting environment, or `err` with the reached
environment. -/
private def reportText (bindings : List String) (src : String)
    (watched : List String) : IO UInt32 := do
  match initialEnv bindings with
  | none =>
    IO.println "bad"
    return 3
  | some env =>
    match parseArith src with
    | some e =>
      if writesNonzeroIndex e then
        IO.println "none"
        return 2
      else
        match evalArithDefault env e with
        | .ok v env2 =>
          IO.println (s!"ok {v}" ++ watchedSuffix env2 watched)
          return 0
        | .err env2 =>
          IO.println ("err" ++ watchedSuffix env2 watched)
          return 1
    | none =>
      IO.println ("err" ++ watchedSuffix env watched)
      return 1

mutual
private def collectListFuel : Nat → CommandListF Command → List ByteArray
  | 0, _ => []
  | fuel + 1, l =>
    l.terminated.flatMap (fun _ao => collectAndOrFuel fuel _ao.1) ++
      (l.final.map (collectAndOrFuel fuel)).getD []

private def collectAndOrFuel : Nat → AndOrF Command → List ByteArray
  | 0, _ => []
  | fuel + 1, a =>
    collectPipelineFuel fuel a.first ++
      a.rest.flatMap (fun _op => collectPipelineFuel fuel _op.2)

private def collectPipelineFuel : Nat → PipelineF Command → List ByteArray
  | 0, _ => []
  | fuel + 1, .commands _ first rest =>
    collectCommandFuel fuel first.value ++
      rest.flatMap (fun _p => collectCommandFuel fuel _p.2.value)
  | _, _ => []

private def collectCommandFuel : Nat → Command → List ByteArray
  | 0, _ => []
  | fuel + 1, .simple parts => parts.toList.flatMap (fun sp => match sp with
        | .word w => collectWordFuel fuel w
        | .assignment b => match b.value.value with
            | .scalar w => collectWordFuel fuel w
            | .array elements => elements.flatMap (fun el => match el with
                | .plain w => collectWordFuel fuel w
                | .keyed _ _ w => collectWordFuel fuel w)
        | .redirection _ => [])
  | fuel + 1, .compound form _ => collectCompoundFuel fuel form
  | fuel + 1, .function _ _ body _ => collectCompoundFuel fuel body.value
  | fuel + 1, .coproc _ body => collectCommandFuel fuel body.value

private def collectCompoundFuel : Nat → CompoundF Command → List ByteArray
  | 0, _ => []
  | fuel + 1, .subshell body => collectListFuel fuel body
  | fuel + 1, .braceGroup body => collectListFuel fuel body
  | fuel + 1, .ifThen branches otherwise =>
    branches.toList.flatMap (fun b => collectListFuel fuel b.condition ++ collectListFuel fuel b.body) ++
      (otherwise.map (collectListFuel fuel)).getD []
  | fuel + 1, .loop _ condition body => collectListFuel fuel condition ++ collectListFuel fuel body
  | fuel + 1, .iterate _ _ source body =>
    (match source with | .positional => [] | .explicitWords ws => ws.flatMap (collectWordFuel fuel)) ++
      collectListFuel fuel body
  | fuel + 1, .arithmeticFor init test step body =>
    (init.map (collectWordFuel fuel)).getD [] ++ (test.map (collectWordFuel fuel)).getD [] ++
      (step.map (collectWordFuel fuel)).getD [] ++ collectListFuel fuel body
  | fuel + 1, .caseOf subject arms =>
    collectWordFuel fuel subject ++
      arms.terminated.flatMap (fun _arm => collectCaseArmFuel fuel _arm.1) ++
      (arms.final.map (collectCaseArmFuel fuel)).getD []
  | fuel + 1, .arithmetic expr => collectArithWordFuel fuel expr
  | fuel + 1, .conditional expr => collectConditionalFuel fuel expr

private def collectCaseArmFuel : Nat → CaseArmF Command → List ByteArray
  | 0, _ => []
  | fuel + 1, arm => collectListFuel fuel arm.body

private def collectConditionalFuel : Nat → Conditional Word → List ByteArray
  | 0, _ => []
  | fuel + 1, .word w => collectWordFuel fuel w
  | fuel + 1, .unary _ w => collectWordFuel fuel w
  | fuel + 1, .binary _ l r => collectWordFuel fuel l ++ collectWordFuel fuel r
  | fuel + 1, .negate c => collectConditionalFuel fuel c
  | fuel + 1, .group c => collectConditionalFuel fuel c
  | fuel + 1, .connect _ l r => collectConditionalFuel fuel l ++ collectConditionalFuel fuel r

private def collectWordFuel : Nat → Word → List ByteArray
  | 0, _ => []
  | fuel + 1, w => w.parts.flatMap (collectPartFuel fuel)

private def collectArithWordFuel : Nat → Word → List ByteArray
  | 0, _ => []
  | fuel + 1, w => [w.parts.foldl (fun acc q => match q with
      | .literal b => acc ++ b
      | .escaped c => acc ++ ⟨⟨[c]⟩⟩
      | .doubleQuoted parts | .localized parts => parts.foldl (fun acc q => match q with
          | .literal b => acc ++ b
          | .escaped c => acc ++ ⟨⟨[c]⟩⟩
          | _ => acc) acc
      | _ => acc) ByteArray.empty]

private def collectPartFuel : Nat → WordPart → List ByteArray
  | 0, _ => []
  | fuel + 1, .arithmetic _ parts =>
    [parts.foldl (fun acc q => match q with
      | .literal b => acc ++ b
      | .escaped c => acc ++ ⟨⟨[c]⟩⟩
      | _ => acc) ByteArray.empty]
  | fuel + 1, .doubleQuoted parts =>
    parts.flatMap (collectPartFuel fuel)
  | fuel + 1, .localized parts =>
    parts.flatMap (collectPartFuel fuel)
  | fuel + 1, .command _ body => collectListFuel fuel body
  | fuel + 1, .process _ body => collectListFuel fuel body
  | fuel + 1, .bracket parts => parts.flatMap (collectPartFuel fuel)
  | fuel + 1, .extglob _ patterns =>
    patterns.toList.flatMap (fun ps => ps.flatMap (collectPartFuel fuel))
  | fuel + 1, .unclosedExtglob _ patterns =>
    patterns.toList.flatMap (fun ps => ps.flatMap (collectPartFuel fuel))
  | _, _ => []

end

/-- Whether any arithmetic part of the script writes a nonzero
array element, which the scalar environment cannot represent
(see `writesNonzeroIndex`). The literal bytes of every arithmetic
part are collected with a fuel bound and re-parsed; parts that do
not parse already report `none` through `evalScript`. -/
private def scriptWritesNonzeroIndex (script : Script) : Bool :=
  (collectListFuel 64 script.body).any (fun bytes =>
    match String.fromUTF8? bytes with
    | some src => (parseArith src).map writesNonzeroIndex |>.getD false
    | none => false)

/-- Report one arithmetic-command frame through the parsed script:
the flow status and the watched bindings of the final
environment, or `none` when the script is outside the modelled
fragment. -/
private def reportScript (bindings : List String) (scriptSrc : String)
    (watched : List String) : IO UInt32 := do
  match initialEnv bindings with
  | none =>
    IO.println "bad"
    return 3
  | some env =>
    match parseScript {} scriptSrc.toUTF8 with
    | .failed _ =>
      IO.println "none"
      return 2
    | .parsed script _ =>
      if scriptWritesNonzeroIndex script then
        IO.println "none"
        return 2
      match evalScript 64 ({}, env) script with
      | none =>
        IO.println "none"
        return 2
      | some (flow, (_, env2)) =>
        IO.println (s!"status {flowStatus flow}" ++ watchedSuffix env2 watched)
        return 0

/-- Report one quoted-word frame: the `staticWord?` expansion of
the single word `"<src>"`, as a hex field, or `none` when the word
is outside the static fragment. -/
private def reportWord (bindings : List String) (src : String)
    (_watched : List String) : IO UInt32 := do
  match initialEnv bindings with
  | none =>
    IO.println "bad"
    return 3
  | some env =>
    let word : Word :=
      ⟨⟨0, 0⟩, [.doubleQuoted [.arithmetic .doubleParen [.literal src.toUTF8]]]⟩
    match staticWord? env word with
    | some bs =>
      IO.println s!"bytes {hexOf bs}"
      return 0
    | none =>
      IO.println "none"
      return 2

/-- Run one frame in the given mode, printing its observation line.
Returns the process exit code for the frame. -/
private def runFrame (mode : String) (bindings : List String)
    (src : String) (watched : List String) : IO UInt32 :=
  match mode with
  | "text" => reportText bindings src watched
  | "script" => reportScript bindings src watched
  | "word" => reportWord bindings src watched
  | _ => do
    IO.println "bad"
    return 3

/-- Read batch frames on stdin, one header line per frame:
`id<TAB>hex(src)<TAB>bindings<TAB>watched`, where `bindings` is a
comma list of `name=hex(value)` and `watched` a comma list of
names. Each frame prints its observation line followed by the id
and exit code, so a caller can match observations to cases. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--batch", mode] =>
    unless ["text", "script", "word"].contains mode do
      IO.eprintln "usage: bashlean-arith --batch text|script|word"
      return 1
    let input ← IO.getStdin
    repeat
      let header ← input.getLine
      if header.isEmpty then break
      unless header.endsWith "\n" do throw (IO.userError "truncated frame header")
      match header.dropEnd 1 |>.toString.splitOn "\t" with
      | [id, srcHex, bindings, watched] =>
        match unhex srcHex with
        | some bytes =>
          match String.fromUTF8? bytes with
          | some src =>
            let bindList := if bindings = "" then [] else bindings.splitOn ","
            let watchList := if watched = "" then [] else watched.splitOn ","
            let rc ← runFrame mode bindList src watchList
            IO.println s!"{id}\t{rc}"
          | none =>
            IO.println s!"{id}\tbad"
            return 3
        | none =>
          IO.println s!"{id}\tbad"
          return 3
      | _ =>
        IO.println "bad"
        return 3
    return 0
  | _ =>
    IO.eprintln "usage: bashlean-arith --batch text|script|word"
    return 1
