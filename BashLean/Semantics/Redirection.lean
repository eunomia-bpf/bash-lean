import BashLean.Semantics.StaticWord
import BashLean.Semantics.Brace
import BashLean.Semantics.Heredoc
import BashLean.OS.Refinement

/-!
# Generic redirection and pipeline setup

Redirections are applied to the calling process's descriptor table, in
source order, through the existing `OS.run` requests — `open`, `dup2`,
`close` and `pipe` — over `BashLean/OS` and `PosixFS`. Nothing here is
specific to a command name: any parsed `Redirection` whose operands are
statically determined (see `BashLean.Semantics.StaticWord`) produces the
same plan, and any redirection whose operand needs expansion, substitution
or a dynamic descriptor is rejected with `none` rather than approximated.

`planRedir` is pure and deterministic: it maps one parsed redirection to
a list of primitive descriptor steps. `runSteps` executes those steps in
order, threading the world, and stops at the first non-successful step,
leaving the world as the last successful step produced it. A successful
file redirection ends with the opened file installed on its target
descriptors; a successful `dup` step ends with the source description
installed on the target, which is exactly `OS.dup2_replace` and
`OS.dup2_self` (with `OS.dup2_bad_source` covering the failure case).

A quoted `${!prefix@}` yields one field per matching name, so as a
redirection operand it is ambiguous unless exactly one name matches:
Bash reports `ambiguous redirect` and opens nothing for zero or two
matching names, while the quoted `${!prefix*}` always joins to a single
field. `operandPath?` and `dupWord?` reject an ambiguous operand before
any `open` step is planned, so no plan ever opens the joined name.

Pipelines are set up by forking a child per stage and wiring adjacent
stages with `pipe`, then `dup2`-ing each stage's read end onto `0` and
its write end onto `1`, and closing the stage's pipe ends. The child's
descriptor state is the parent's table after `fork` (see
`OS.fork_shares`), so the wiring is expressed only through the generic
descriptor steps above.
-/

namespace BashLean.Semantics

open BashLean.Syntax BashLean.OS BashLean.PosixFS

/-- The default descriptor a redirection targets when no explicit number
is given, by direction. -/
def defaultFd (dir : Direction) : Fd :=
  match dir with
  | .input => 0
  | .output => 1

/-- A primitive step, in the only forms redirection and pipeline setup
can need. `open` names the descriptors to install the file on, so a plan
never refers to the number the kernel will return. -/
inductive RedirStep where
  | open (path : String) (flags : OpenFlags) (targets : List Fd)
  | dup2 (src dst : Fd)
  | close (fd : Fd)
deriving DecidableEq, Repr

/-- `open` flags for a file redirection operator. `readWrite` is the
`<>` form. `clobber` (`>|`) opens with truncation and creation but
without `O_EXCL`, so it maps to the same flags as a plain write. -/
def fileFlags : FileOp → OpenFlags
  | .read => { access := .rdonly }
  | .write => { access := .wronly, creat := true, trunc := true }
  | .append => { access := .wronly, creat := true, append := true }
  | .clobber => { access := .wronly, creat := true, trunc := true }
  | .readWrite => { access := .rdwr, creat := true }

/-- The descriptor a redirection operates on: the explicit number, or
the default for the operator's direction. A named `{varname}` source is
dynamic — it is assigned by the shell at runtime — so it is rejected. -/
def targetFd? (dir : Direction) : FdSource → Option Fd
  | .implicitFd => some (defaultFd dir)
  | .number n => some n
  | .variable _ => none

/-- An unquoted parameter is split on `IFS` and globbed, and the redirection
fails unless one word remains. `IFS` is not part of `Env`, so only quoted
parameters have a known path. -/
def unquotedParam : WordPart → Bool
  | .parameter _ => true
  | _ => false

mutual
/-- Whether a part list contains a quoted `${!prefix@}` that does not
match exactly one name, with fuel. Unquoted such parts are already
rejected by `unquotedParam`; a quoted one inside any nested part list
(a defaulting operand, a substring bound, a pattern, an arithmetic
body) makes the whole word ambiguous, as does a quoted one joined to
surrounding text. A `${!prefix*}` always yields one joined field, and
`${!name[@]}` one index field, so neither is ambiguous. Fuel bounds
the recursion; callers pass `sizeOf` of the word. -/
def ambiguousNames?Fuel (env : Env) : Nat → List WordPart → Bool
  | 0, _ => false
  | fuel + 1, parts => parts.any (partAmbiguousFuel env fuel)
termination_by fuel => fuel

def partAmbiguousFuel (env : Env) : Nat → WordPart → Bool
  | 0, _ => false
  | fuel + 1, p => match p with
    | .doubleQuoted parts => ambiguousNames?Fuel env fuel parts
    | .localized parts => ambiguousNames?Fuel env fuel parts
    | .parameter e => expansionAmbiguousFuel env fuel e
    | .arithmetic _ parts => ambiguousNames?Fuel env fuel parts
    | .alternatives first second rest =>
        ambiguousNames?Fuel env fuel first || ambiguousNames?Fuel env fuel second ||
          rest.any (ambiguousNames?Fuel env fuel)
    | .bracket parts => ambiguousNames?Fuel env fuel parts
    | .extglob _ patterns => OneOrMore.toList patterns |>.any (ambiguousNames?Fuel env fuel)
    | .unclosedExtglob _ patterns => OneOrMore.toList patterns |>.any (ambiguousNames?Fuel env fuel)
    | _ => false
termination_by fuel => fuel

def expansionAmbiguousFuel (env : Env) : Nat → Expansion (List WordPart) → Bool
  | 0, _ => false
  | fuel + 1, e => match e with
    | .names stem .at =>
      match String.fromUTF8? stem with
      | some stemStr =>
        if stemStr.isEmpty || !isVarName stemStr then false
        else match (matchingNames env stemStr).length with
          | 1 => false
          | _ => true
      | none => false
    | .names _ .star => false
    | .indices _ _ => false
    | .bare p => match p with
        | .variable _ sub => subscriptAmbiguousFuel env fuel sub
        | _ => false
    | .braced _ p op => (match p with
        | .variable _ sub => subscriptAmbiguousFuel env fuel sub
        | _ => false) || paramOpAmbiguousFuel env fuel op
    | _ => false
termination_by fuel => fuel

def paramOpAmbiguousFuel (env : Env) : Nat → ParamOp (List WordPart) → Bool
  | 0, _ => false
  | fuel + 1, op => match op with
    | .defaulting _ _ operand => ambiguousNames?Fuel env fuel operand
    | .substring offset length => ambiguousNames?Fuel env fuel offset ||
        (length.map (ambiguousNames?Fuel env fuel)).getD false
    | .remove _ _ pattern => ambiguousNames?Fuel env fuel pattern
    | .replace _ pattern replacement => ambiguousNames?Fuel env fuel pattern ||
        (replacement.map (ambiguousNames?Fuel env fuel)).getD false
    | .changeCase _ _ pattern => (pattern.map (ambiguousNames?Fuel env fuel)).getD false
    | .toggleCase _ pattern => (pattern.map (ambiguousNames?Fuel env fuel)).getD false
    | _ => false
termination_by fuel => fuel

def subscriptAmbiguousFuel (env : Env) : Nat → Option (Subscript (List WordPart)) → Bool
  | 0, _ => false
  | fuel + 1, sub => match sub with
    | some (.index expr) => ambiguousNames?Fuel env fuel expr
    | _ => false
termination_by fuel => fuel
end

/-- A depth bound for the ambiguity scan: one more than the number of
nested part lists. `partMeasure`/`listMeasure` from
`BashLean.Semantics.Brace` count exactly the nesting the scan descends
into, so fuel `listMeasure parts + 3` always reaches every quoted
`${!prefix@}`. -/
def ambiguousFuel (parts : List WordPart) : Nat := listMeasure parts + 3

/-- Whether a word contains an ambiguous quoted `${!prefix@}`. -/
def ambiguousNames? (env : Env) (parts : List WordPart) : Bool :=
  ambiguousNames?Fuel env (ambiguousFuel parts) parts

/-- The path named by a statically determined redirect operand. An
ambiguous quoted `${!prefix@}` (zero or several matching names) is
rejected here, before any step is planned, so an ambiguous redirect
never opens the joined name. -/
def operandPath? (env : Env) (w : Word) : Option String :=
  if w.parts.any unquotedParam then none
  else if ambiguousNames? env w.parts then none
  else staticString? env w

/-- Plan a file redirection onto its target descriptor. -/
def planFile (env : Env) (dir : Direction) (source : FdSource)
    (op : FileOp) (w : Word) : Option (List RedirStep) := do
  let dst ← targetFd? dir source
  let path ← operandPath? env w
  pure [.open path (fileFlags op) [dst]]

/-- The value of a nonempty decimal string, or `none` when it is empty or
contains a non-digit. Leading zeros do not change the value. -/
def digitsValue? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | _ => s.toList.foldl (fun acc c =>
      match acc with
      | some n => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (n * 10 + c.toNat - 48) else none
      | none => none) (some 0)

/-- How the last character of a duplication operand is written. Bash takes a
final `-` for the move form before it expands the word, so the dash counts
only outside quotes. After a backslash the redirection fails. -/
inductive FinalDash where
  | bare | escaped | absent
deriving DecidableEq

def finalDash (w : Word) : FinalDash :=
  match w.parts.getLast? with
  | some (.literal b) => if b.toList.getLast? = some 45 then .bare else .absent
  | some (.escaped 45) => .escaped
  | _ => .absent

/-- Plan a `DupTarget.word` operand, expanded in the static fragment. `-`
closes the target, and a number followed by a bare `-` is moved onto it.
Otherwise a number is duplicated, and any other string names a file, which
is allowed only for output to `1` and is installed on both `1` and `2`.
Unquoted parameters stay rejected: their expansion may split or vanish. -/
def dupWord? (env : Env) (dir : Direction) (source : FdSource)
    (w : Word) : Option (List RedirStep) := do
  if w.parts.any unquotedParam then none
  else if ambiguousNames? env w.parts then none
  else
    let dst ← targetFd? dir source
    let s ← staticString? env w
    if s = "-" then pure [.close dst]
    else match finalDash w with
      | .escaped => none
      | .bare =>
        match digitsValue? (String.ofList s.toList.dropLast) with
        | some src => pure (if src = dst then [] else [.dup2 src dst, .close src])
        | none => none
      | .absent =>
        match digitsValue? s with
        | some src => pure (if src = dst then [] else [.dup2 src dst])
        | none =>
          if dir = .output ∧ dst = 1 then pure [.open s (fileFlags .write) [1, 2]] else none

/-- Plan a descriptor duplication. Copying or moving a descriptor onto
itself does nothing, even when it is closed. A word target is planned by
`dupWord?`. -/
def planDup (env : Env) (dir : Direction) (source : FdSource)
    (target : DupTarget Word) : Option (List RedirStep) := do
  let dst ← targetFd? dir source
  match target with
  | .copy src => pure (if src = dst then [] else [.dup2 src dst])
  | .move src => pure (if src = dst then [] else [.dup2 src dst, .close src])
  | .close => pure [.close dst]
  | .word w => dupWord? env dir source w

theorem dupWord?_close {env : Env} {dir : Direction} {source : FdSource}
    {w : Word} {dst : Fd}
    (hparts : w.parts.any unquotedParam = false)
    (hamb : ambiguousNames? env w.parts = false)
    (ht : targetFd? dir source = some dst)
    (hs : staticString? env w = some "-") :
    dupWord? env dir source w = some [.close dst] := by
  simp [dupWord?, hparts, hamb, ht, hs]

theorem dupWord?_move {env : Env} {dir : Direction} {source : FdSource}
    {w : Word} {s : String} {src dst : Fd}
    (hparts : w.parts.any unquotedParam = false)
    (hamb : ambiguousNames? env w.parts = false)
    (ht : targetFd? dir source = some dst)
    (hs : staticString? env w = some s) (hclose : s ≠ "-")
    (hdash : finalDash w = .bare)
    (hmove : digitsValue? (String.ofList s.toList.dropLast) = some src) (hne : src ≠ dst) :
    dupWord? env dir source w = some [.dup2 src dst, .close src] := by
  simp [dupWord?, hparts, hamb, ht, hs, hclose, hdash, hmove, hne]

theorem dupWord?_number {env : Env} {dir : Direction} {source : FdSource}
    {w : Word} {s : String} {src dst : Fd}
    (hparts : w.parts.any unquotedParam = false)
    (hamb : ambiguousNames? env w.parts = false)
    (ht : targetFd? dir source = some dst)
    (hs : staticString? env w = some s) (hclose : s ≠ "-")
    (hdash : finalDash w = .absent)
    (hnum : digitsValue? s = some src) (hne : src ≠ dst) :
    dupWord? env dir source w = some [.dup2 src dst] := by
  simp [dupWord?, hparts, hamb, ht, hs, hclose, hdash, hnum, hne]

/-- Every other word is a file, and only for output to descriptor `1`. -/
theorem dupWord?_file {env : Env} {dir : Direction} {source : FdSource}
    {w : Word} {s : String} {dst : Fd}
    (hparts : w.parts.any unquotedParam = false)
    (hamb : ambiguousNames? env w.parts = false)
    (ht : targetFd? dir source = some dst)
    (hs : staticString? env w = some s) (hclose : s ≠ "-")
    (hdash : finalDash w = .absent) (hnum : digitsValue? s = none) :
    dupWord? env dir source w =
      if dir = .output ∧ dst = 1 then some [.open s (fileFlags .write) [1, 2]] else none := by
  simp [dupWord?, hparts, hamb, ht, hs, hclose, hdash, hnum]

/-- Plan a `&>` / `&>>` redirection: install the file on both `1` and `2`,
so the two descriptors share one open file description and one offset. -/
def planBoth (env : Env) (append : Bool) (w : Word) :
    Option (List RedirStep) := do
  let path ← operandPath? env w
  pure [.open path (if append then fileFlags .append else fileFlags .write) [1, 2]]

/-- Plan one parsed redirection. Heredocs and here-strings are rejected
here: their bodies are read by the parser and bound in source order
(see `BashLean.Parser.enqueueHereDocs_collect`), and feeding a body
into a descriptor needs a fresh pipe, so it is a runtime step
(`deliverBody`), not a pure plan. -/
def planRedir (env : Env) (r : Redirection) : Option (List RedirStep) :=
  match r.op with
  | .file op w =>
    planFile env (match op with | .read | .readWrite => .input | _ => .output) r.source op w
  | .dup dir target => planDup env dir r.source target
  | .both append w => planBoth env append w
  | .hereDoc _ => none
  | .hereString _ => none

/-- Plan a list of redirections in source order. -/
def planRedirs (env : Env) : List Redirection → Option (List RedirStep)
  | [] => some []
  | r :: rs => (planRedir env r).bind fun steps =>
      (planRedirs env rs).map (steps ++ ·)

theorem planRedirs_nil (env : Env) : planRedirs env [] = some [] := rfl

theorem planRedirs_cons {env : Env} {r : Redirection} {rs : List Redirection}
    {steps : List RedirStep} {rest : List RedirStep}
    (hp : planRedir env r = some steps) (hr : planRedirs env rs = some rest) :
    planRedirs env (r :: rs) = some (steps ++ rest) := by
  simp only [planRedirs, hp, hr, Option.bind_some, Option.map_some]

/-- An ambiguous quoted `${!prefix@}` never yields a redirect operand,
so it never reaches an `open` step. -/
theorem operandPath?_none_of_ambiguous {env : Env} {w : Word}
    (h : ambiguousNames? env w.parts = true) :
    operandPath? env w = none := by
  simp [operandPath?, h]

/-- A file redirection with an ambiguous operand plans nothing. -/
theorem planFile_ambiguous_none {env : Env} {dir : Direction} {source : FdSource}
    {op : FileOp} {w : Word} (h : ambiguousNames? env w.parts = true) :
    planFile env dir source op w = none := by
  simp [planFile, operandPath?_none_of_ambiguous h]

/-- A `&>` / `&>>` redirection with an ambiguous operand plans nothing. -/
theorem planBoth_ambiguous_none {env : Env} {append : Bool} {w : Word}
    (h : ambiguousNames? env w.parts = true) :
    planBoth env append w = none := by
  simp [planBoth, operandPath?_none_of_ambiguous h]

/-- A `dup` word operand with an ambiguous quoted `${!prefix@}` plans
nothing, for any direction. -/
theorem dupWord?_ambiguous_none {env : Env} {dir : Direction} {source : FdSource}
    {w : Word} (hparts : w.parts.any unquotedParam = false)
    (h : ambiguousNames? env w.parts = true) :
    dupWord? env dir source w = none := by
  simp [dupWord?, hparts, h]

/-- Two matching names make a quoted `${!prefix@}` ambiguous. -/
theorem ambiguousNames?_names_at_two :
    ambiguousNames? [("F_a", "1"), ("F_b", "2")]
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = true := by
  unfold ambiguousNames? ambiguousFuel
  show ambiguousNames?Fuel [("F_a", "1"), ("F_b", "2")]
      (listMeasure [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] + 3)
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = true
  simp only [partMeasure, listMeasure]
  show ambiguousNames?Fuel [("F_a", "1"), ("F_b", "2")] 5
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = true
  simp [ambiguousNames?Fuel, partAmbiguousFuel, expansionAmbiguousFuel,
    matchingNames, dedupNames, dedupNamesAux, hasNamePrefix, isVarName]
  decide
/-- Exactly one matching name keeps a quoted `${!prefix@}` unambiguous. -/
theorem ambiguousNames?_names_at_one :
    ambiguousNames? [("F_a", "1")]
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = false := by
  unfold ambiguousNames? ambiguousFuel
  show ambiguousNames?Fuel [("F_a", "1")]
      (listMeasure [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] + 3)
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = false
  simp only [partMeasure, listMeasure]
  show ambiguousNames?Fuel [("F_a", "1")] 5
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = false
  simp [ambiguousNames?Fuel, partAmbiguousFuel, expansionAmbiguousFuel,
    matchingNames, dedupNames, dedupNamesAux, hasNamePrefix, isVarName]
  decide
/-- Zero matching names make a quoted `${!prefix@}` ambiguous. -/
theorem ambiguousNames?_names_at_zero :
    ambiguousNames? []
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = true := by
  unfold ambiguousNames? ambiguousFuel
  show ambiguousNames?Fuel []
      (listMeasure [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] + 3)
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = true
  simp only [partMeasure, listMeasure]
  show ambiguousNames?Fuel [] 5
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .at)]] = true
  simp [ambiguousNames?Fuel, partAmbiguousFuel, expansionAmbiguousFuel,
    matchingNames, dedupNames, dedupNamesAux, hasNamePrefix, isVarName]
  decide
/-- A quoted `${!prefix*}` is one joined field however many names match. -/
theorem ambiguousNames?_names_star :
    ambiguousNames? [("F_a", "1"), ("F_b", "2")]
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .star)]] = false := by
  unfold ambiguousNames? ambiguousFuel
  show ambiguousNames?Fuel [("F_a", "1"), ("F_b", "2")]
      (listMeasure [.doubleQuoted [.parameter (.names "F_".toUTF8 .star)]] + 3)
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .star)]] = false
  simp only [partMeasure, listMeasure]
  show ambiguousNames?Fuel [("F_a", "1"), ("F_b", "2")] 5
      [.doubleQuoted [.parameter (.names "F_".toUTF8 .star)]] = false
  simp [ambiguousNames?Fuel, partAmbiguousFuel, expansionAmbiguousFuel]

/-- A file redirection plans to a single open onto its target. -/
theorem planFile_shape {env : Env} {dir : Direction} {source : FdSource}
    {op : FileOp} {w : Word} {dst : Fd} {path : String}
    (ht : targetFd? dir source = some dst)
    (hp : operandPath? env w = some path) :
    planFile env dir source op w = some [.open path (fileFlags op) [dst]] := by
  simp [planFile, ht, hp]

/-- A numeric duplication of another descriptor plans to a single `dup2`. -/
theorem planDup_copy {env : Env} {dir : Direction} {source : FdSource}
    {src dst : Fd} (ht : targetFd? dir source = some dst) (different : src ≠ dst) :
    planDup env dir source (.copy src) = some [.dup2 src dst] := by
  simp [planDup, ht, different]

/-- A move of another descriptor plans to a `dup2` and a close of the source. -/
theorem planDup_move {env : Env} {dir : Direction} {source : FdSource}
    {src dst : Fd} (ht : targetFd? dir source = some dst) (different : src ≠ dst) :
    planDup env dir source (.move src) = some [.dup2 src dst, .close src] := by
  simp [planDup, ht, different]

/-- A dynamic `{varname}` source never plans. -/
theorem planRedir_variable_source_none {env : Env} {op : FileOp} {w : Word} :
    planRedir env ⟨⟨0, 0⟩, .variable "fd".toUTF8, .file op w⟩ = none := by
  simp [planRedir, planFile, targetFd?]

/-- A heredoc never plans as a descriptor step. -/
theorem planRedir_hereDoc_none {env : Env} {doc : HereDoc} :
    planRedir env ⟨⟨0, 0⟩, .implicitFd, .hereDoc doc⟩ = none := rfl

/-- A here-string never plans as a descriptor step. -/
theorem planRedir_hereString_none {env : Env} {w : Word} :
    planRedir env ⟨⟨0, 0⟩, .implicitFd, .hereString w⟩ = none := rfl

/-- Run one request, keeping only success or failure. -/
def runOp (w : World) (op : PosixOp) : Result Unit × World :=
  let (res, w') := w.syscall op
  (match res with
    | .ok _ => .ok ()
    | .error e => .error e
    | .blocked => .blocked
    | .unsupported why => .unsupported why, w')

/-- Run `step` in the world left by a successful `acc`. -/
def andThen (acc : Result Unit × World) (step : World → Result Unit × World) :
    Result Unit × World :=
  match acc with
  | (.ok (), w) => step w
  | failed => failed

/-- Install the newly opened `fd` on each target, then close it unless it
is itself a target, which happens when that target was closed before. -/
def installFd (w : World) (fd : Fd) (targets : List Fd) : Result Unit × World :=
  let installed := (targets.filter (· != fd)).foldl
    (fun acc dst => andThen acc (runOp · (.dup2 fd dst))) (.ok (), w)
  if fd ∈ targets then installed else andThen installed (runOp · (.close fd))

/-- Execute one planned step. Like Bash, closing a descriptor that is
already closed succeeds. -/
def runStep (w : World) : RedirStep → Result Unit × World
  | .open path flags targets =>
    match w.syscall (.open path flags 0o666) with
    | (.ok (.okFd fd), w') => installFd w' fd targets
    | (.ok _, w') => (.unsupported "open returned no descriptor", w')
    | (.error e, w') => (.error e, w')
    | (.blocked, w') => (.blocked, w')
    | (.unsupported why, w') => (.unsupported why, w')
  | .dup2 src dst => runOp w (.dup2 src dst)
  | .close fd => if w.fdEntry fd = none then (.ok (), w) else runOp w (.close fd)

/-- Execute a plan in order, threading the world. The first failing step
stops the run. -/
def runSteps (w : World) (steps : List RedirStep) : Result Unit × World :=
  steps.foldl (fun acc step => andThen acc (runStep · step)) (.ok (), w)

/-- Write all of `bytes`. A short write is `unsupported`: nobody reads the
pipe while redirections are set up, so the rest could not be delivered. -/
def writeAll (w : World) (fd : Fd) (bytes : List UInt8) : Result Unit × World :=
  match w.syscall (.write fd bytes) with
  | (.ok (.okNat n), w') =>
    if n = bytes.length then (.ok (), w') else (.unsupported "body exceeds the pipe capacity", w')
  | (.ok _, w') => (.unsupported "write returned no count", w')
  | (.error e, w') => (.error e, w')
  | (.blocked, w') => (.blocked, w')
  | (.unsupported why, w') => (.unsupported why, w')

/-- Success means that the kernel accepted every byte. -/
theorem writeAll_ok {w w' : World} {fd : Fd} {bytes : List UInt8}
    (h : writeAll w fd bytes = (.ok (), w')) :
    w.syscall (.write fd bytes) = (.ok (.okNat bytes.length), w') := by
  unfold writeAll at h
  split at h <;> simp_all
  split at h <;> simp_all

/-- Deliver a heredoc or here-string body on `dst`: open a fresh pipe,
write the expanded bytes to the write end, close it, install the read
end on `dst` with `dup2`, and close the read end unless it already is
`dst`. The read end then holds exactly `bytes` from offset zero, and
the parent keeps no pipe ends. When the pipe returns the target itself
as its read end, the duplication is a self-duplication and the read
end is left open. Bash uses a temporary file for a body larger than the
pipe; that case is `unsupported`. -/
def deliverBody (w : World) (bytes : List UInt8) (dst : Fd) :
    Result Unit × World :=
  match w.makePipe false false with
  | (.ok (readFd, writeFd), w') =>
    let wrote := andThen (writeAll w' writeFd bytes) (runOp · (.close writeFd))
    let wired := andThen wrote (runOp · (.dup2 readFd dst))
    if readFd == dst then wired else andThen wired (runOp · (.close readFd))
  | (.error e, w') => (.error e, w')
  | (.blocked, w') => (.blocked, w')
  | (.unsupported why, w') => (.unsupported why, w')

theorem deliverBody_pipe {w : World} {bytes : List UInt8} {dst : Fd}
    {readFd writeFd : Fd} {w' : World}
    (hpipe : w.makePipe false false = (.ok (readFd, writeFd), w')) :
    deliverBody w bytes dst =
      if readFd == dst then
        andThen (andThen (writeAll w' writeFd bytes) (runOp · (.close writeFd)))
          (runOp · (.dup2 readFd dst))
      else
        andThen (andThen (andThen (writeAll w' writeFd bytes)
            (runOp · (.close writeFd))) (runOp · (.dup2 readFd dst)))
          (runOp · (.close readFd)) := by
  simp [deliverBody, hpipe]

theorem deliverBody_pipe_fail {w w' : World} {bytes : List UInt8} {dst : Fd}
    {e : Errno} (hpipe : w.makePipe false false = (.error e, w')) :
    deliverBody w bytes dst = (.error e, w') := by
  simp [deliverBody, hpipe]

/-- Run one redirection. Heredocs and here-strings resolve their body
bytes and deliver them on the input descriptor; every other form runs
its pure plan. A dynamic operand fails before any step of that
redirection runs. -/
def runRedir (w : World) (env : Env) (r : Redirection) : Result Unit × World :=
  match r.op with
  | .hereDoc doc =>
    match hereBodyBytes env doc with
    | none => (.unsupported "dynamic heredoc body", w)
    | some bytes =>
      match targetFd? .input r.source with
      | none => (.unsupported "dynamic descriptor", w)
      | some dst => deliverBody w bytes dst
  | .hereString w' =>
    match hereStringBytes env w' with
    | none => (.unsupported "dynamic here-string operand", w)
    | some bytes =>
      match targetFd? .input r.source with
      | none => (.unsupported "dynamic descriptor", w)
      | some dst => deliverBody w bytes dst
  | _ =>
    match planRedir env r with
    | none => (.unsupported "dynamic redirection operand", w)
    | some steps => runSteps w steps

/-- A static word always reaches the delivery step for a resolved
here-string target. This includes unquoted parameters and leaves
descriptor allocation, capacity limits and errors to `deliverBody`. -/
theorem runRedir_hereString {w : World} {env : Env} {s : Span} {source : FdSource}
    {word : Word} {bytes : List UInt8} {dst : Fd}
    (ht : targetFd? .input source = some dst)
    (hs : expandParts env word.parts = some bytes) :
    runRedir w env ⟨s, source, .hereString word⟩ = deliverBody w (bytes ++ [10]) dst := by
  simp only [runRedir, hereStringBytes_of_static hs, ht]

/-- For quote-safe operands the same parameter node can be wrapped in
double quotes without changing the result or final world, even on failure. -/
theorem runRedir_hereString_quote_param (w : World) (env : Env) (source : FdSource)
    (r s r' t : Span) (xs ys : List WordPart) (e : Expansion (List WordPart))
    (ok : quotedPartOk (.parameter e) = true) :
    runRedir w env ⟨r, source, .hereString ⟨s, xs ++ .parameter e :: ys⟩⟩ =
    runRedir w env ⟨r', source, .hereString ⟨t, xs ++ .doubleQuoted [.parameter e] :: ys⟩⟩ := by
  simp only [runRedir, hereStringBytes_quote_param env s t xs ys e ok]

/-- Quoting a plain scalar variable preserves the entire redirection. -/
theorem runRedir_hereString_quote_bare (w : World) (env : Env) (source : FdSource)
    (r s r' t : Span) (xs ys : List WordPart) (name : String) :
    let p : WordPart := .parameter (.bare (.variable name.toUTF8 none))
    runRedir w env ⟨r, source, .hereString ⟨s, xs ++ p :: ys⟩⟩ =
    runRedir w env ⟨r', source, .hereString ⟨t, xs ++ .doubleQuoted [p] :: ys⟩⟩ :=
  runRedir_hereString_quote_param w env source r s r' t xs ys
    (.bare (.variable name.toUTF8 none)) rfl

/-- Plan and run the redirections of one command, in source order,
stopping at the first failing redirection. -/
def runRedirs (w : World) (env : Env) (rs : List Redirection) :
    Result Unit × World :=
  rs.foldl (fun acc r => andThen acc (runRedir · env r)) (.ok (), w)

/-- When the kernel returns the target itself, the file is already in
place: nothing is duplicated and the target stays open. -/
theorem installFd_self (w : World) (fd : Fd) : installFd w fd [fd] = (.ok (), w) := by
  simp [installFd]

/-- Otherwise the file is duplicated onto the target and the temporary
descriptor is closed. -/
theorem installFd_other (w : World) {fd dst : Fd} (different : fd ≠ dst) :
    installFd w fd [dst] = andThen (runOp w (.dup2 fd dst)) (runOp · (.close fd)) := by
  simp [installFd, andThen, different, Ne.symm different]

/-- A successful `dup2` step in a plan is exactly the `OS.dup2_replace`
shape: the target acquires the source's open file description and a
clear CLOEXEC bit. -/
theorem planDup2_replace {w : World} {p : ProcState} {src dst : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get src = some entry)
    (different : src ≠ dst) :
    ∃ after : World, OS.Dup2Step w src dst after ∧ after.fdEntry dst = some ⟨entry.ofd, false⟩ := by
  obtain ⟨after, step, hpid, table, _⟩ := OS.dup2_replace hp source different
  refine ⟨after, step, ?_⟩
  have hproc : after.fs.procs.get after.pid =
      some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
    rw [hpid, table]
    exact AssocMap.get_set_eq _ _ _
  simp [World.fdEntry, hproc, AssocMap.get_set_eq]

/-- A successful `dup2` of a descriptor onto itself leaves the world
unchanged, even its CLOEXEC bit. -/
theorem planDup2_self {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get fd = some entry) :
    OS.Dup2Step w fd fd w := OS.dup2_self hp source

/-- A missing source descriptor fails with `EBADF` and leaves the
world unchanged, even when source and target coincide. -/
theorem planDup2_bad_source {w : World} {src dst : Fd}
    (missing : w.fdEntry src = none) :
    OS.step w (.syscall (.dup2 src dst)) (.error .EBADF)
      [.syscall w.pid (.dup2 src dst) (.error .EBADF)] w :=
  OS.dup2_bad_source dst missing

/-- The syscall equation behind an `OS.step`: a step through the
`syscall` request is exactly `World.syscall` returning that result in
that world. -/
theorem syscall_of_step {w after : World} {op : PosixOp} {r : Result PosixResult}
    {evs : List Event} (h : OS.step w (.syscall op) r evs after) :
    w.syscall op = (r, after) := by
  have h' : OS.run w (.syscall op) = (r, evs, after) := h
  rw [OS.run, observe] at h'
  obtain ⟨h1, -, h2⟩ : (w.syscall op).1 = r ∧ _ ∧ (w.syscall op).2 = after := by
    simpa only [Prod.mk.injEq] using h'
  exact Prod.ext h1 h2

/-- The syscall equation behind a `Dup2Step`. -/
theorem dup2Step_syscall {w after : World} {src dst : Fd}
    (h : OS.Dup2Step w src dst after) :
    w.syscall (.dup2 src dst) = (.ok (.okFd dst), after) :=
  syscall_of_step h

/-- `runOp` is the syscall result with its value discarded, in the
world the syscall produced. -/
theorem runOp_of_syscall {w after : World} {op : PosixOp}
    {r : Result PosixResult} (hsys : w.syscall op = (r, after)) :
    runOp w op = (match r with
      | .ok _ => .ok ()
      | .error e => .error e
      | .blocked => .blocked
      | .unsupported why => .unsupported why, after) := by
  cases r <;> simp [runOp, hsys]

/-- Executing a planned `dup2` through `runOp` is exactly
`OS.dup2_replace`: the target acquires the source's open file
description and a clear CLOEXEC bit, in the world the syscall step
produces. -/
theorem runOp_dup2_replace {w : World} {p : ProcState} {src dst : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get src = some entry)
    (different : src ≠ dst) :
    ∃ after : World, runOp w (.dup2 src dst) = (.ok (), after) ∧
      after.fdEntry dst = some ⟨entry.ofd, false⟩ ∧
      after.pid = w.pid ∧
      after.fs.procs = w.fs.procs.set w.pid
        { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } ∧
      after.fs.openFiles = w.fs.openFiles ∧ after.fs.inodes = w.fs.inodes := by
  obtain ⟨after, step, hpid, table, hof, hin⟩ := OS.dup2_replace hp source different
  refine ⟨after, ?_, ?_, hpid, table, hof, hin⟩
  · simp only [runOp_of_syscall (dup2Step_syscall step)]
  · have hproc : after.fs.procs.get after.pid =
        some { p with fds := p.fds.set dst ⟨entry.ofd, false⟩ } := by
      rw [hpid, table]
      exact AssocMap.get_set_eq _ _ _
    simp [World.fdEntry, hproc, AssocMap.get_set_eq]

/-- Executing a self-duplication through `runOp` leaves the world
unchanged, even its CLOEXEC bit. -/
theorem runOp_dup2_self {w : World} {p : ProcState} {fd : Fd} {entry : FdEntry}
    (hp : w.fs.procs.get w.pid = some p) (source : p.fds.get fd = some entry) :
    runOp w (.dup2 fd fd) = (.ok (), w) := by
  simp only [runOp_of_syscall (dup2Step_syscall (OS.dup2_self hp source))]

/-- Executing a `dup2` from a missing source through `runOp` fails with
`EBADF` and leaves the world unchanged, even when source and target
coincide. -/
theorem runOp_dup2_bad_source {w : World} {src dst : Fd}
    (missing : w.fdEntry src = none) :
    runOp w (.dup2 src dst) = (.error .EBADF, w) := by
  simp only [runOp_of_syscall (syscall_of_step (OS.dup2_bad_source dst missing))]

/-- Pipeline wiring for one stage: install `readFd` on `0` and
`writeFd` on `1`, then close each pipe end unless it already is its
target. The stage's other pipe ends are closed by the caller in the
parent. -/
def planStageWire (readFd writeFd : Fd) : List RedirStep :=
  (if readFd == 0 then [] else [.dup2 readFd 0, .close readFd]) ++
    (if writeFd == 1 then [] else [.dup2 writeFd 1, .close writeFd])

theorem planStageWire_self (readFd writeFd : Fd)
    (hr : readFd = 0) (hw : writeFd = 1) : planStageWire readFd writeFd = [] := by
  simp [planStageWire, hr, hw]

theorem planStageWire_distinct (readFd writeFd : Fd)
    (hr : readFd ≠ 0) (hw : writeFd ≠ 1) :
    planStageWire readFd writeFd =
      [.dup2 readFd 0, .close readFd, .dup2 writeFd 1, .close writeFd] := by
  simp [planStageWire, hr, hw]

/-- Fork a child for a pipeline stage. -/
def forkStage (w : World) : Result Pid × World := w.fork

theorem forkStage_shares {w w' : World} {child : Pid} {events : List Event}
    {p : ProcState} (hp : w.fs.procs.get w.pid = some p)
    (hs : OS.step w .fork (.ok child) events w') :
    w'.fs.procs.get child = some p ∧ w'.fs.procs.get w.pid = some p ∧
    w'.fs.openFiles = w.fs.openFiles ∧ w'.inactive.get child = some w.toProcessImage :=
  OS.fork_shares hp hs

end BashLean.Semantics


