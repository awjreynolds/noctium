import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

/-- Replay the independently pinned theorem closure in an empty kernel.
The checked channel report supplies the exact root set and expected axioms.
No proof modules are imported into this verifier. -/
def main (args : List String) : IO Unit := do
  let [report, model, candidate] := args |
    throw (IO.userError "expected REPORT MODEL PROOFS")
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile report))
  let rows ← IO.ofExcept <| (data.getObjVal? "evidence").bind Json.getArr?
  if rows.isEmpty then throw (IO.userError "empty observer report")
  let mut roots := #[]
  for row in rows do
    let name ← IO.ofExcept <| (row.getObjVal? "declaration").bind Json.getStr?
    let root := name.toName
    if root.isAnonymous || root.toString != name || roots.contains root then
      throw (IO.userError s!"invalid observer root {name}")
    roots := roots.push root
  let env ← GenericStateExportAudit.replayExports model candidate [] roots.toList
  for row in rows, root in roots do
    let some (.thmInfo _) := env.toKernelEnv.find? root |
      throw (IO.userError s!"expected observer theorem {root}")
    let expected : Array String ← IO.ofExcept <| (row.getObjVal? "axioms").bind fromJson?
    let actual ← IO.ofExcept (Audit.axiomsIn env root)
    unless (actual.map Name.toString).qsort (· < ·) == expected.qsort (· < ·) do
      throw (IO.userError s!"observer axiom mismatch {root}")
  IO.println s!"Fresh kernel checked {roots.size} observer theorems and their transitive axioms."
