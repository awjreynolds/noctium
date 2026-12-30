import proofs.EitherKeyPlan
import tests.EitherKey.PlanRefusals

namespace EitherKeyPlanFields

open Lean Elab Command Noctium EitherKeyPlan EitherKeyPlanRefusals

artifact_bytes schemaVersion_ "EITHER_KEY_PLANS" "schemaVersion/EitherKey.stop.impact.json"
artifact_bytes contractName_ "EITHER_KEY_PLANS" "contractName/EitherKey.stop.impact.json"
artifact_bytes entrypoint_ "EITHER_KEY_PLANS" "entrypoint/EitherKey.stop.impact.json"
artifact_bytes nativeCircuitFile_ "EITHER_KEY_PLANS" "nativeCircuitFile/EitherKey.stop.impact.json"
artifact_bytes target_ "EITHER_KEY_PLANS" "target/EitherKey.stop.impact.json"
artifact_bytes targetProfile_ "EITHER_KEY_PLANS" "targetProfile/EitherKey.stop.impact.json"
artifact_bytes stateLayout_ "EITHER_KEY_PLANS" "stateLayout/EitherKey.stop.impact.json"
artifact_bytes state_ "EITHER_KEY_PLANS" "state/EitherKey.stop.impact.json"
artifact_bytes constructor_ "EITHER_KEY_PLANS" "constructor/EitherKey.stop.impact.json"
artifact_bytes circuit_ "EITHER_KEY_PLANS" "circuit/EitherKey.stop.impact.json"
artifact_bytes fifteenth_ "EITHER_KEY_PLANS" "fifteenth/EitherKey.stop.impact.json"

macro "refused_field " name:ident : command => do
  let refused := mkIdent (name.getId.appendAfter "refused")
  let label := Syntax.mkStrLit (name.getId.toString.dropEnd 1).toString
  `(theorem $refused : hasOtherFields $name = Bool.false := by
      rw [fastFields.EitherKeyPlan.hasOtherFields.equal]
      by_kernel
    run_cmd do
      let used ← collectAxioms (← liftCoreM (realizeGlobalConstNoOverload (mkIdent $(quote refused.getId))))
      for assumed in used do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
          throwError "unapproved axiom {assumed}"
      logInfo m!"KERNEL REFUSED field {$label}")

refused_field schemaVersion_
refused_field contractName_
refused_field entrypoint_
refused_field nativeCircuitFile_
refused_field target_
refused_field targetProfile_
refused_field stateLayout_
refused_field state_
refused_field constructor_
refused_field circuit_
refused_field fifteenth_

#eval show IO Unit from do
  let some directory ← IO.getEnv "EITHER_KEY_PLANS"
    | throw (IO.userError "EITHER_KEY_PLANS must name the directory of the plans")
  let emitted ← IO.FS.readBinFile (System.FilePath.mk directory / "EitherKey.stop.impact.json")
  let plan ← IO.ofExcept (judge emitted)
  unless hasOtherFields emitted.data.toList do throw (IO.userError "the emitted plan is refused")
  let some text := String.fromUTF8? emitted | throw (IO.userError "not text")
  let after (first : String) := (first ++ (text.drop 1).toString).toUTF8.data.toList
  unless hasOtherFields (after "{ ") do throw (IO.userError "a space is refused")
  if hasOtherFields (after "{\"schemaVersion\":2,") then
    throw (IO.userError "accepted a repeated field")
  let covered := otherFields.map Prod.fst
  let copies := (variants plan).filter fun copy => (differing plan copy).any fun name =>
    covered.contains name || !(EitherKeyPlan.fieldNames.contains name)
  for copy in copies do
    if hasOtherFields (written copy).data.toList then
      throw (IO.userError s!"accepted a change in {differing plan copy}")
  let reached := (copies.flatMap (differing plan)).eraseDups
  unless covered.all reached.contains do throw (IO.userError "a field has no fault")
  IO.println s!"REFUSED {copies.length} single changes in the ten other fields"

end EitherKeyPlanFields
