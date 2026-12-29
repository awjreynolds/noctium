import Noctium.Compiler
import contracts.WitnessSource
import contracts.ConstructorPreflight
import proofs.SDKConstructorInspectImpact
import proofs.SDKInitializerRelation
import proofs.SDKPairCallerImpact
import proofs.SDKScalarImpact
import proofs.SDKPairArgumentsImpact
import proofs.ConfidentialTokenMintImpactPlan

open Lean Noctium Noctium.Verification OpenZeppelinPort

private def emitted (name : Name) (contract : Contract) (operation : String) : Except String Json := do
  let some ep := contract.entrypoints.find? (·.name == operation) | throw "missing entrypoint"
  let ep := Passes.pruneEntrypoint ep
  let (plan, _) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).mapError
    (·.message)
  Compiler.nativePlanJsonChecked .current name contract.state contract.constructor ep plan Bool.false

private def checkSDKPlan (accept : Json → _root_.Bool) (plan : Json) : Except String Unit := do
  NativeRelationJson.refuseStateChanges accept plan
  if accept (Json.obj ((← plan.getObj?).erase "constructor")) then throw "accepted missing constructor"
  let ctor ← plan.getObjVal? "constructor"
  if accept (plan.setObjVal! "constructor" (ctor.setObjVal! "initializers" (.arr #[.null]))) then
    throw "accepted invalid initializer"

private def checkRecordView (accept : Json → _root_.Bool) (plan : Json) : Except String Unit := do
  if accept (Json.obj ((← plan.getObj?).erase "callInputViews")) then throw "accepted a missing record"
  let #[view] ← plan.getObjValAs? (Array Json) "callInputViews" | throw "expected one record"
  let fields ← view.getObjValAs? (Array Json) "fields"
  let refuse := fun (changed : Json) =>
    if accept (plan.setObjVal! "callInputViews" (.arr #[changed])) then throw "accepted a changed record"
    else pure ()
  refuse (view.setObjVal! "name" "other")
  for (field, index) in fields.toList.zipIdx do
    refuse (view.setObjVal! "fields" (.arr (fields.eraseIdx! index)))
    refuse (view.setObjVal! "fields" (.arr (fields.push field)))
    for key in ["name", "type"] do
      refuse (view.setObjVal! "fields" (.arr (fields.set! index (field.setObjVal! key "other"))))
  refuse (view.setObjVal! "fields" (.arr fields.reverse))

private def checkPlans : Except String Unit := do
  checkSDKPlan SDKScalarImpact.matchesPlan
    (← emitted ``TypedWitness.ScalarWitness TypedWitness.ScalarWitness "claim")
  let arguments ← emitted ``TypedWitness.PairCallArguments TypedWitness.PairCallArguments "claim"
  checkSDKPlan SDKPairArgumentsImpact.matchesPlan arguments
  checkRecordView SDKPairArgumentsImpact.matchesPlan arguments
  let pair ← emitted ``TypedWitness.PairWitness TypedWitness.PairWitness "claim"
  let bindings ← NativeRelationJson.arrayField (pair.getObjValD "circuit") "sharedBindings"
  if bindings.isEmpty then throw "expected shared bindings"
  checkSDKPlan SDKPairWitnessImpact.identified pair
  checkSDKPlan SDKPairCallerImpact.matchesPlan
    (← emitted ``TypedWitness.PairCaller TypedWitness.PairCaller "forward")
  let inspect ← emitted ``ConstructorPreflight ConstructorPreflight "inspect"
  NativeRelationJson.refuseStateChanges SDKInitializerRelation.checked inspect
  NativeRelationJson.refuseStateChanges SDKConstructorInspectImpact.matchesPlan inspect
  for operation in ["burn", "burnFrom", "transfer"] do
    let raw ← emitted ``ConfidentialToken ConfidentialToken operation
    let allowed := ["constructor", "returns"]
    NativeRelationJson.refuseStateChanges (fun value =>
      ConfidentialTokenPlanState.validHeader value && NativeRelationJson.currentPlan value allowed) raw
  let mint ← emitted ``ConfidentialToken ConfidentialToken "mint"
  NativeRelationJson.refuseStateChanges (fun raw => (ConfidentialTokenMintImpactPlan.decode raw).isOk) mint

#eval IO.ofExcept checkPlans
