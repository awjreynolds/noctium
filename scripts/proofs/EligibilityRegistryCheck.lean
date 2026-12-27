import proofs.EligibilityRegistryOperation

open Lean Noctium Noctium.Verification
open EligibilityRegistryIdentity EligibilityRegistryOperation
open EligibilityRegistryRelation (program)

run_cmd do
  for root in [``check_sound, ``EligibilityRegistryRelation.satisfies_iff,
      ``EligibilityRegistryRelation.program_skips, ``EligibilityRegistryRelation.program_returns,
      ``EligibilityRegistryImpact.reads_exact, ``preservation, ``soundness, ``completeness,
      ``replay_rejected] do
    for name in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"

private def replace (obj : Json) (key : String) (value : Json) : Except String Json := do
  discard (obj.getObjVal? key)
  pure (.obj ((← obj.getObj?).insert key value))

/-- Require the independent decoders to detect changes even without the
production byte comparison. -/
private def controls (plan call : ArtifactBytes.Bytes) : Except String Unit := do
  let relation := ArtifactBytes.tree call
  let rows ← relation.getObjValAs? (Array Json) "instructions"
  let args ← relation.getObjValAs? (Array Json) "inputs"
  let reject := fun (changed : Json) => do
    let bytes := fileBytes changed.pretty
    let parsed ← decode bytes
    if parsed == header program || checked plan bytes then throw "changed circuit accepted"
  reject (← replace relation "inputs" (.arr args.reverse))
  for i in [3, 9, 11, 13] do
    unless (← rows[i]!.getObjValAs? String "op") == "assert" do throw "missing assertion"
    reject (← replace relation "instructions" (.arr (rows.eraseIdx! i)))
  let impact := ArtifactBytes.tree plan
  NativeRelationJson.refuseLayouts
    (fun raw => fileBytes raw.compress == fileBytes (expectedPlan EligibilityRegistryImpact.referencePlan).compress)
    impact
  let ops ← impact.getObjValAs? (Array Json) "operations"
  let setFalse ← replace ops[10]! "expression" (json% {"tag":"constant","value":"0"})
  let wrongSlot ← replace ops[9]! "expression" (json% {"tag":"constant","value":"1"})
  for mutated in [ops.set! 10 setFalse, ops.set! 9 wrongSlot, ops.eraseIdx! 11] do
    let changed ← replace impact "operations" (.arr mutated)
    if ImpactScheduleComparison.«matches» 4 changed EligibilityRegistryImpact.referencePlan ||
        checked (fileBytes changed.compress) call then throw "changed write accepted"

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected registry artifact directory")
  let root : System.FilePath := directory
  let plan := (← IO.FS.readBinFile (root / "EligibilityRegistry.authorize.impact.json")).data.toList
  let call := (← IO.FS.readBinFile (root / "EligibilityRegistry.authorize.zkir")).data.toList
  unless checked plan call do throw (IO.userError "registry artifact certificate rejected")
  IO.ofExcept (controls plan call)
  IO.println "EligibilityRegistry.authorize: 28 instructions, 12 operations, 12 mutations rejected"
