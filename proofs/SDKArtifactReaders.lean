import proofs.SDKInitializerInspection
import proofs.SDKInspectConformance
import proofs.SDKConstructorInspectReconstruction
import proofs.SDKPairArgumentsConformance
import proofs.SDKPairWitnessConformance
import proofs.SDKPairNativeJoin
import proofs.SDKPairPending
import proofs.SDKScalarGeneral
import proofs.SDKScalarABI

namespace Noctium.SDKArtifactReaders

open Lean Verification NativeRelation

private def schedule (raw : Json) (fuel : Nat) (ctx : EvalContext) (env : EvalEnv)
    (expected : List NativeState.Op) : Except String Unit := do
  unless decide (ImpactPlanAgreement.evaluatePlan fuel ctx env raw = some expected) do
    throw "wrong evaluated Impact operations"
  unless ImpactTranscriptSchedule.evaluateSchedule fuel ctx env (fun _ => none) raw ==
      some (List.replicate expected.length none) do
    throw "wrong Impact transcript schedule"

def inspect (raw call : Json) : Except String Unit := do
  unless SDKInitializerRelation.checked raw && SDKConstructorInspectImpact.matchesPlan raw &&
      SDKConstructorInspectRelation.checked call do throw "wrong inspection artifacts"
  unless (SDKInspectABI.decodePublic .null).isNone && (SDKInspectABI.decodePrivate .null).isNone &&
      (SDKInspectABI.decodeState .null).isNone do throw "accepted malformed inspection inputs"
  for n in ([0, 257, 65535] : List (Fin 65536)) do
    let x := scalar n.val
    unless SDKInitializerABI.decode (SDKInitializerABI.encode n) == some n &&
        SDKInitializerABI.decode (json% {"seedValue":"65536"}) == none do
      throw "wrong initializer argument"
    for allow in [Bool.true, Bool.false] do
      for spent in [Bool.true, Bool.false] do
        unless SDKInspectABI.decodePublic (SDKInspectABI.encodePublic allow) == some allow &&
            SDKInspectABI.decodePrivate SDKInspectABI.encodePrivate == some () &&
            SDKInspectABI.decodeState (SDKInspectABI.encodeState n spent) == some (n, spent) do
          throw "wrong inspection inputs"
        schedule raw 3 SDKConstructorInspectImpact.context
          (SDKConstructorInspectImpact.environment allow x spent)
          (SDKConstructorInspectImpact.operations allow x spent)

def scalarClaim (raw call : Json) : Except String Unit := do
  unless SDKScalarImpact.matchesPlan raw && SDKScalarRelation.checked call do
    throw "wrong scalar artifacts"
  unless SDKScalarGeneral.validates SDKScalarRecording.ctx TypedWitness.scalarProgram
      "TypedWitness.ScalarWitness.claim" do throw "scalar compiler validation failed"
  schedule raw 2 SDKScalarImpact.context (SDKScalarImpact.environment (scalar 7) (scalar 19))
    (SDKScalarImpact.operations (scalar 7) (scalar 19))

def pair (argsPlan argsCall witnessPlan witnessCall callerPlan callerCall : Json) :
    Except String Unit := do
  unless SDKPairArgumentsImpact.matchesPlan argsPlan && SDKPairArgumentsRelation.checked argsCall &&
      SDKPairWitnessImpact.identified witnessPlan &&
      ImpactScheduleComparison.«matches» 4 witnessPlan SDKPairWitnessImpact.referencePlan &&
      SDKPairWitnessRelation.checked witnessCall && SDKPairCallerImpact.matchesPlan callerPlan &&
      SDKPairCallerRelation.checked callerCall do throw "wrong pair artifacts"
  for raw in [argsPlan, witnessPlan] do
    schedule raw 3 SDKPairWitnessImpact.context
      (SDKPairWitnessImpact.environment (scalar 7) (scalar 19))
      (SDKPairWitnessImpact.operations (scalar 7) (scalar 19))
  let r : SDKPairWitnessVerification.Request := ⟨7, ⟨19, Bool.false⟩, ⟨7, Bool.true⟩⟩
  let pub := json% {"expected":"7"}
  let priv := Json.mkObj [("request", SDKPairABI.encodePair r.request)]
  let reply := SDKPairABI.encodePair r.answer
  let some answer := SDKPairPending.decodeReply reply | throw "refused canonical provider reply"
  unless answer.amount == r.answer.amount && answer.okay == r.answer.okay do
    throw "wrong pending provider reply"
  let route := SDKPairABI.pairRoute
  unless decide (SDKPairABI.projectFrame pub priv route priv reply =
      some (SDKPairABI.canonicalFrame r)) do throw "wrong pair frame"
  let some decoded := SDKPairABI.decode pub priv route priv reply | throw "refused pair frame"
  unless decoded.env == r.env do throw "wrong pair arguments"

end Noctium.SDKArtifactReaders
