import Lean

open Lean

/-!
# Negative axiom selftest

This module is deliberately NOT imported by `BashLean.lean`. It introduces a
fresh axiom and checks that the same `Lean.collectAxioms` scan reports it,
proving the audit is not vacuous. It also checks that a standard-axiom proof
passes the trust-base filter.
-/

namespace BashLean.Selftest

axiom customBadAxiom : True

/-- A declaration that depends on `customBadAxiom`; the audit must flag it. -/
theorem usesBad : True := customBadAxiom

/-- A declaration using only standard axioms; the audit must accept it. -/
theorem usesStd : (True ∧ True) ↔ (True ∧ True) := Iff.rfl

def allowed : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

end BashLean.Selftest

namespace BashLean.Selftest

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `BashLean.Audit.AxiomSelftest }] {} (trustLevel := 0)
  let ctx : Core.Context := { fileName := "bashlean-selftest", fileMap := default }
  let st : Core.State := { env := env }
  let (res, _) ← Core.CoreM.toIO
    (do
      let bad ← (Lean.collectAxioms `BashLean.Selftest.usesBad : CoreM (Array Name))
      let std ← (Lean.collectAxioms `BashLean.Selftest.usesStd : CoreM (Array Name))
      return (bad, std))
    ctx st
  let bad := res.1
  let std := res.2
  let badHasCustom := bad.contains `BashLean.Selftest.customBadAxiom
  let stdOk := std.all (fun a => allowed.contains a)
  IO.println s!"selftest: usesBad axioms = {bad.toList}"
  IO.println s!"selftest: usesStd axioms = {std.toList}"
  if badHasCustom && stdOk then
    IO.println "selftest: OK (bad axiom detected, standard axiom accepted)"
    return 0
  else
    IO.println "selftest: FAIL"
    return 1

end BashLean.Selftest

def main : IO UInt32 := BashLean.Selftest.main
