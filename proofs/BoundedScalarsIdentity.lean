import proofs.BoundedScalarsVerification
import Noctium.Compiler
import Noctium.Verification.ArtifactCertificate
import Noctium.Verification.ImpactScheduleComparison

namespace Noctium.Verification.BoundedScalarsIdentity

open Lean Backend ArtifactBytes NativeRelation NativeRelationJson

/-- The policy selects the only entrypoint of the imported source contract. -/
abbrev «entry» := BoundedScalarsVerification.applyEntry

theorem selected : BoundedScalars.entrypoints = [«entry»] ∧ «entry».name = "apply" :=
  ⟨rfl, rfl⟩

/-- `--emit ledger` prunes once, uses the production rewrite mode, emits the
pretty ZKIR and compresses the non-standalone plan. Both files end in LF. -/
def lowering : Except Diagnostic (Impact.Plan × Json) :=
  Zkir.lowerPrunedEntrypoint BoundedScalars.state (Passes.pruneEntrypoint «entry»)
    .rangeAndAssertions

def planJson (plan : Impact.Plan) : Json :=
  Compiler.nativePlanJson TargetProfile.current `BoundedScalars BoundedScalars.state
    BoundedScalars.constructor (Passes.pruneEntrypoint «entry») plan Bool.false []

def fileBytes (content : String) : ArtifactBytes.Bytes := (content ++ "\n").toUTF8.data.toList

def Emitted (planBytes callBytes : ArtifactBytes.Bytes) : Prop :=
  ∃ plan relation, lowering = .ok (plan, relation) ∧
    planBytes = fileBytes (planJson plan).compress ∧
    callBytes = fileBytes relation.pretty

private def emittedBytes (result : Except Diagnostic (Impact.Plan × Json))
    (planBytes callBytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match result with
  | .error _ => Bool.false
  | .ok (plan, relation) =>
      planBytes == fileBytes (planJson plan).compress && callBytes == fileBytes relation.pretty

private theorem emittedBytes_sound {result : Except Diagnostic (Impact.Plan × Json)}
    {planBytes callBytes : ArtifactBytes.Bytes} (h : emittedBytes result planBytes callBytes = Bool.true) :
    ∃ plan relation, result = .ok (plan, relation) ∧
      planBytes = fileBytes (planJson plan).compress ∧ callBytes = fileBytes relation.pretty := by
  cases result with
  | error _ => contradiction
  | ok pair =>
    obtain ⟨plan, relation⟩ := pair
    simp only [emittedBytes, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨plan, relation, rfl, h⟩

/-- Independent description of every plan field. The VM proof supplies the
operations. In particular, the two ordered add operands and both assertions
are specified here, before any commutativity or constraint simplification.
The internal result has a public circuit type and no committed return. -/
def expectedPlan (referencePlan : Json) : Json :=
  let sum := json% {
    "tag":"uadd", "maximum":"510",
    "left":{"tag":"reference","name":"left"}, "right":{"tag":"reference","name":"right"}}
  let expected := json% {"tag":"reference","name":"expected"}
  let operations := (referencePlan.getObjVal? "operations").toOption.getD .null
  json% {
    "schemaVersion":2,
    "target":"midnight-ledger-10-zkir-4.0.0-rc.2",
    "targetProfile":$(toJson TargetProfile.current),
    "contractName":"BoundedScalars", "entrypoint":"apply",
    "constructor":{"parameters":[],"initializers":[]},
    "nativeCircuitFile":"BoundedScalars.apply.zkir",
    "stateLayout":$(NativeRelationJson.checkedLayout),
    "state":[{"kind":{"cell":"UIntRange<511>"},"name":"total"}],
    "circuit":{"sharedBindings":[],
      "name":"boundedRelation",
      "inputs":[
        {"name":"expected","type":"UIntRange<511>","visibility":"public"},
        {"name":"left","type":"UIntRange<256>","visibility":"private"},
        {"name":"right","type":"UIntRange<256>","visibility":"private"}],
      "outputs":[{"name":"result","type":"UIntRange<511>","visibility":"public",
        "expression":$(expected)}],
      "constraints":[{"tag":"eq","left":$(sum),"right":$(sum)},
        {"tag":"eq","left":$(sum),"right":$(expected)}]},
    "guards":[{"tag":"eq",
      "left":{"tag":"reference","name":"old"},
      "right":{"tag":"uint","maximum":"510","value":"0"}}],
    "reads":[{"name":"expected","type":"UIntRange<511>"},{"name":"old","type":"UIntRange<511>"}],
    "operations":$(operations)}

def readProfile (raw : Json) : Except String ArtifactCertificate.Profile :=
  (raw.getObjVal? "targetProfile").bind ArtifactCertificate.profile

private def decodesTo {α : Type} [DecidableEq α] (result : Except String α)
    (expected : α) : _root_.Bool :=
  match result with
  | .error _ => Bool.false
  | .ok value => decide (value = expected)

private theorem decodesTo_sound {α : Type} [DecidableEq α] {result : Except String α}
    {expected : α} (h : decodesTo result expected = Bool.true) : result = .ok expected := by
  cases result <;> simp_all [decodesTo]

/-- The program and the VM reference come from the independent operation
proofs. The checker consumes actual byte lists, never caller-supplied JSON. -/
def check (program : Program) (referencePlan : Json) (planBytes callBytes : ArtifactBytes.Bytes) : _root_.Bool :=
  emittedBytes lowering planBytes callBytes &&
  (planBytes == fileBytes (expectedPlan referencePlan).compress) &&
  decodesTo ((parse planBytes).bind readProfile) ArtifactCertificate.selectedProfile &&
  ImpactScheduleComparison.«matches» 4 (ArtifactBytes.tree planBytes) referencePlan &&
  decide (program.instructions.length = 35 ∧ program.outputArity = 0 ∧
    program.communicationsCommitment = Bool.true) &&
  decodesTo ((parse callBytes).bind decodeScalarCall) ⟨[], program⟩

/-- This certificate links an exact production emission to a decoded call and
complete plan for this entry only. It does not authenticate source or toolchain
provenance, establish agreement with a host parser or imply proof acceptance. -/
structure Certified (program : Program) (referencePlan : Json) (planBytes callBytes : ArtifactBytes.Bytes) : Prop where
  emitted : Emitted planBytes callBytes
  completePlan : planBytes = fileBytes (expectedPlan referencePlan).compress
  parsed : parse planBytes = .ok (ArtifactBytes.tree planBytes)
  profile : readProfile (ArtifactBytes.tree planBytes) = .ok ArtifactCertificate.selectedProfile
  matched : ImpactScheduleComparison.«matches» 4 (ArtifactBytes.tree planBytes) referencePlan = Bool.true
  header : program.instructions.length = 35 ∧ program.outputArity = 0 ∧
    program.communicationsCommitment = Bool.true
  callParsed : parse callBytes = .ok (ArtifactBytes.tree callBytes)
  decoded : (parse callBytes).bind decodeScalarCall = .ok ⟨[], program⟩

theorem check_sound {program : Program} {referencePlan : Json} {planBytes callBytes : ArtifactBytes.Bytes}
    (h : check program referencePlan planBytes callBytes = Bool.true) :
    Certified program referencePlan planBytes callBytes := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨produced, complete⟩, pinned⟩, matched⟩, header⟩, decoded⟩ := h
  have hp := validated_tree readProfile planBytes _ (decodesTo_sound pinned)
  have hd := decodesTo_sound decoded
  have hc := validated_tree decodeScalarCall callBytes _ hd
  exact ⟨emittedBytes_sound produced, complete, hp.1, hp.2, matched, header, hc.1, hd⟩

end Noctium.Verification.BoundedScalarsIdentity
