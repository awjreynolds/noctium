import proofs.BoundedScalarsOperation
import proofs.EligibilityRegistryOperation
import proofs.EscrowVaultIdentity
import proofs.EscrowVaultSchedule
import Noctium.Compiler
import proofs.ArtifactCheckDomains
import proofs.GuardedWitnessImpact
import proofs.SDKConstructorInspectImpact
import proofs.SDKPairArgumentsImpact
import proofs.SDKPairCallerImpact
import proofs.SDKScalarImpact
import contracts.ConstructorPreflight
import contracts.GuardedWitness
import contracts.WitnessSource

namespace Noctium.ArtifactCheckDomains

open Lean Verification

private def rejectsConstructorChanges (raw : Json) (check : Json → _root_.Bool) : _root_.Bool :=
  match raw.getObj? with
  | .error _ => Bool.false
  | .ok obj =>
    !check (.obj (obj.erase "constructor")) &&
      !check (raw.setObjVal! "constructor" (json% {"parameters":[],"initializers":[null]}))

private def acceptsEmission (name : Name) (contract : Contract)
    (circuitCheck planCheck : Json → _root_.Bool) : _root_.Bool :=
  let result : Option _root_.Bool := do
    let [operation] := contract.entrypoints | none
    let ep := Passes.pruneEntrypoint operation
    let (plan, call) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).toOption
    let raw ← (Compiler.nativePlanJsonChecked TargetProfile.current name contract.state
      contract.constructor ep plan Bool.false).toOption
    let circuit ← (Json.parse call.pretty).toOption
    let impact ← (Json.parse raw.compress).toOption
    return circuitCheck circuit && planCheck impact &&
      !circuitCheck (circuit.setObjVal! "instructions" (.arr #[])) &&
      !planCheck (impact.setObjVal! "stateLayout" .null) &&
      (name != ``GuardedWitness || rejectsConstructorChanges impact planCheck)
  result.getD Bool.false

#guard acceptsEmission ``TypedWitness.ScalarWitness TypedWitness.ScalarWitness
  SDKScalarRelation.checked SDKScalarImpact.matchesPlan

#guard acceptsEmission ``TypedWitness.PairWitness TypedWitness.PairWitness
  SDKPairWitnessRelation.checked fun raw => SDKPairWitnessImpact.identified raw &&
    ImpactScheduleComparison.«matches» 4 raw SDKPairWitnessImpact.referencePlan

#guard acceptsEmission ``TypedWitness.PairCallArguments TypedWitness.PairCallArguments
  SDKPairArgumentsRelation.checked SDKPairArgumentsImpact.matchesPlan

#guard acceptsEmission ``TypedWitness.PairCaller TypedWitness.PairCaller
  SDKPairCallerRelation.checked SDKPairCallerImpact.matchesPlan

#guard acceptsEmission ``ConstructorPreflight ConstructorPreflight
  SDKConstructorInspectRelation.checked fun raw =>
    SDKConstructorInspectImpact.matchesPlan raw && SDKInitializerRelation.checked raw

#guard acceptsEmission ``GuardedWitness GuardedWitness GuardedWitnessRelation.checked fun raw =>
  GuardedWitnessImpact.planHeader raw &&
    ImpactScheduleComparison.«matches» 4 raw GuardedWitnessImpact.referencePlan

private def acceptsBytes (lowering : Except Diagnostic (Backend.Impact.Plan × Json))
    (render : Backend.Impact.Plan → Json)
    (check : ArtifactBytes.Bytes → ArtifactBytes.Bytes → _root_.Bool) : _root_.Bool :=
  match lowering with
  | .error _ => Bool.false
  | .ok (plan, call) =>
    let impact := EligibilityRegistryIdentity.fileBytes (render plan).compress
    let zkir := EligibilityRegistryIdentity.fileBytes call.pretty
    check impact zkir && !check [] zkir && !check impact [] &&
      rejectsConstructorChanges (render plan) fun raw =>
        check (EligibilityRegistryIdentity.fileBytes raw.compress) zkir

#guard acceptsBytes BoundedScalarsIdentity.lowering BoundedScalarsIdentity.planJson
  (BoundedScalarsIdentity.check BoundedScalarsRelation.program BoundedScalarsImpact.referencePlan)

#guard acceptsBytes EligibilityRegistryIdentity.lowering EligibilityRegistryIdentity.planJson
  EligibilityRegistryOperation.checked

#guard acceptsBytes EscrowVaultRelation.lowering EscrowVaultIdentity.planJson
  (EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan)

end Noctium.ArtifactCheckDomains
