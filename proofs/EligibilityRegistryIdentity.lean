import proofs.EligibilityRegistryVerification
import Noctium.Compiler
import Noctium.Verification.ArtifactCertificate
import Noctium.Verification.ImpactScheduleComparison

namespace Noctium.EligibilityRegistryIdentity

open Lean Backend Verification ArtifactBytes NativeRelation NativeRelationJson
open EligibilityRegistryVerification (authorize)

theorem selected : EligibilityRegistry.entrypoints = [authorize] ∧ authorize.name = "authorize" :=
  ⟨rfl, rfl⟩

def lowering : Except Diagnostic (Impact.Plan × Json) :=
  Zkir.lowerPrunedEntrypoint EligibilityRegistry.state (Passes.pruneEntrypoint authorize)
    .rangeAndAssertions

def planJson (plan : Impact.Plan) : Json :=
  Compiler.nativePlanJson TargetProfile.current `EligibilityRegistry EligibilityRegistry.state
    EligibilityRegistry.constructor (Passes.pruneEntrypoint authorize) plan Bool.false []

def fileBytes (content : String) : ArtifactBytes.Bytes := (content ++ "\n").toUTF8.data.toList

/-- Reproduce the two ledger files from the selected source entry. -/
def produced (plan call : ArtifactBytes.Bytes) : _root_.Bool :=
  match lowering with
  | .error _ => Bool.false
  | .ok (p, z) => plan == fileBytes (planJson p).compress && call == fileBytes z.pretty

private def ref (name : String) : Json := json% {"name":$(toJson name),"tag":"reference"}

/-- The independent VM specification supplies the operations. Check the
remaining schema, layout, guards and argument order separately. -/
def expectedPlan (reference : Json) : Json :=
  let operations := (reference.getObjVal? "operations").toOption.getD .null
  json% {
    "schemaVersion":2, "target":"midnight-ledger-10-zkir-4.0.0-rc.2",
    "targetProfile":$(toJson TargetProfile.current),
    "contractName":"EligibilityRegistry","entrypoint":"authorize",
    "nativeCircuitFile":"EligibilityRegistry.authorize.zkir",
    "stateLayout":$(NativeRelationJson.checkedLayout),
    "constructor":{"parameters":[
      {"name":"eligibleBeneficiary","type":"Native"},
      {"name":"eligibilityTag","type":"Native"}],
      "initializers":[
      {"state":"eligibleBeneficiary","type":"Native",
       "value":{"kind":"scalarExpression","expression":$(ref "eligibleBeneficiary")}},
      {"state":"eligibilityTag","type":"Native",
       "value":{"kind":"scalarExpression","expression":$(ref "eligibilityTag")}}]},
    "callInputs":["beneficiary","tag"],
    "state":[{"kind":{"cell":"Native"},"name":"eligibleBeneficiary"},
             {"kind":{"cell":"Native"},"name":"eligibilityTag"},
             {"kind":{"cell":"Bool"},"name":"used"}],
    "circuit":{"sharedBindings":[],"name":"authorizeEligibility","inputs":[
      {"name":"beneficiary","type":"Native","visibility":"private"},
      {"name":"tag","type":"Native","visibility":"private"},
      {"name":"credential","type":"Native","visibility":"private"}],
      "outputs":[],"constraints":[{"tag":"eq","left":{"tag":"poseidon2","domain":"17",
        "left":$(ref "credential"),"right":$(ref "beneficiary")},"right":$(ref "tag")}]},
    "guards":[{"tag":"eq","left":$(ref "registeredBeneficiary"),"right":$(ref "beneficiary")},
              {"tag":"eq","left":$(ref "registeredTag"),"right":$(ref "tag")},
              {"tag":"eq","left":$(ref "spent"),"right":{"tag":"bool","value":false}}],
    "reads":[{"name":"registeredBeneficiary","type":"Native"},
             {"name":"registeredTag","type":"Native"},{"name":"spent","type":"Bool"}],
    "operations":$(operations)}

def decode (call : ArtifactBytes.Bytes) := (parse call).bind decodeScalarCall

def header (program : Program) : ScalarCall :=
  ⟨["%input_beneficiary", "%input_tag"], program⟩

private def profile (j : Json) :=
  (j.getObjVal? "targetProfile").bind ArtifactCertificate.profile

private def acceptsValue {α : Type} [DecidableEq α] (r : Except String α) (a : α) : _root_.Bool :=
  decide (r.toOption = some a)

private theorem accepted {α : Type} [DecidableEq α] {r : Except String α} {a : α}
    (ok : acceptsValue r a = Bool.true) : r = .ok a := by
  cases r <;> simp_all [acceptsValue, Except.toOption]

def check (program : Program) (reference : Json) (plan call : ArtifactBytes.Bytes) : _root_.Bool :=
  produced plan call &&
  (plan == fileBytes (expectedPlan reference).compress) &&
  acceptsValue ((parse plan).bind profile) ArtifactCertificate.selectedProfile &&
  ImpactScheduleComparison.«matches» 4 (ArtifactBytes.tree plan) reference &&
  acceptsValue (decode call) (header program)

structure Certified (program : Program) (reference : Json) (plan call : ArtifactBytes.Bytes) : Prop where
  emitted : ∃ p z, lowering = .ok (p, z) ∧
    plan = fileBytes (planJson p).compress ∧ call = fileBytes z.pretty
  complete : plan = fileBytes (expectedPlan reference).compress
  parsed : parse plan = .ok (ArtifactBytes.tree plan)
  pinned : profile (ArtifactBytes.tree plan) = .ok ArtifactCertificate.selectedProfile
  matched : ImpactScheduleComparison.«matches» 4 (ArtifactBytes.tree plan) reference = Bool.true
  decoded : decode call = .ok (header program)

theorem check_sound {program : Program} {reference : Json} {plan call : ArtifactBytes.Bytes}
    (ok : check program reference plan call = Bool.true) :
    Certified program reference plan call := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨source, complete⟩, pin⟩, matched⟩, decoded⟩ := ok
  obtain ⟨parsed, pinned⟩ := validated_tree profile plan _ (accepted pin)
  refine ⟨?_, complete, parsed, pinned, matched, accepted decoded⟩
  unfold produced at source
  split at source
  · contradiction
  · rename_i p z eq
    exact ⟨p, z, eq, by simpa only [Bool.and_eq_true, beq_iff_eq] using source⟩

end Noctium.EligibilityRegistryIdentity
