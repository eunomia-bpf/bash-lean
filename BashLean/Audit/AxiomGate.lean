import Lean

open Lean

/-!
# `bashlean-axioms`

Standalone executable that re-checks the trust base of the compiled library and
prints a machine-readable report. It scans every `BashLean.*` declaration of the
imported `BashLean` environment and exits non-zero when any axiom outside
`{propext, Classical.choice, Quot.sound}` is reachable.
-/

namespace BashLean.Audit

def allowed : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

def isOwnedName (n : Name) : Bool :=
  let s := (Lean.privateToUserName n).getRoot.toString
  s == "BashLean" || s.startsWith "BashLean."

/-- Import `BashLean` and scan every owned constant. -/
def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `BashLean }] {} (trustLevel := 0)
  let names := env.constants.toList.toArray.map Prod.fst
  let owned := names.filter isOwnedName
  let ctx : Core.Context := { fileName := "bashlean-axioms", fileMap := default }
  let st : Core.State := { env := env }
  let (res, _) ← Core.CoreM.toIO
    (do
      let mut bad : Array (Name × Array Name) := #[]
      let mut checked := 0
      for n in owned do
        checked := checked + 1
        let axs ← (Lean.collectAxioms n : CoreM (Array Name))
        let disallowed := axs.filter (fun a => !allowed.contains a)
        if !disallowed.isEmpty then
          bad := bad.push (n, disallowed)
      return (bad, checked))
    ctx st
  let bad := res.1
  let checked := res.2
  if args.contains "--json" then
    let quoted (a : Name) : String := "\"" ++ toString a ++ "\""
    let entries := bad.toList.map fun (n, axs) =>
      let arr := "[" ++ ", ".intercalate (axs.toList.map quoted) ++ "]"
      let nm := "\"" ++ toString n ++ "\""
      "{\"decl\": " ++ nm ++ ", \"axioms\": " ++ arr ++ "}"
    let body := "[" ++ ", ".intercalate entries ++ "]"
    let allowedJson := "[\"propext\", \"Classical.choice\", \"Quot.sound\"]"
    IO.println ("{\"checked\": " ++ toString checked ++
      ", \"allowed\": " ++ allowedJson ++ ", \"violations\": " ++ body ++ "}")
  else if bad.isEmpty then
    IO.println s!"bashlean-axioms: OK ({checked} declarations, axioms subset of propext, Classical.choice, Quot.sound)"
  else
    IO.println s!"bashlean-axioms: FAIL ({bad.size} declarations outside trust base)"
    for (n, axs) in bad do
      let rendered := ", ".intercalate (axs.toList.map toString)
      IO.println s!"  {n}: {rendered}"
  return if bad.isEmpty then 0 else 1

end BashLean.Audit

def main (args : List String) : IO UInt32 := BashLean.Audit.main args
