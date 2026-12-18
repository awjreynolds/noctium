import proofs.SDKScalarReconstruction
import Noctium.Verification.ImpactCallStatement
import Noctium.Verification.ImpactStatementScalar

/-! Public fields for TypedWitness.ScalarWitness.claim. The caller supplies the
binding input and communications commitment. This models their positions and the
ordered transcript, without deriving either digest or modeling proof verification. -/
namespace Noctium.SDKScalarStatement

open Lean Verification NativeRelation SDKScalarImpact SDKScalarReconstruction
open ImpactCallStatement ImpactCallPreview ImpactNoopPreview ImpactStatementPayload
open ImpactStatementScalar

abbrev Partitions := CallTranscripts (PreviewEntry NativeState.Op)

def Partitioned (parts : Partitions) (ops : List NativeState.Op) : Prop :=
  partitionEntries parts.guaranteed ++ partitionEntries parts.fallible =
    ops.map PreviewEntry.active

def fields (header : Header) (x : Scalar) : List Scalar :=
  [header.bindingInput, header.communicationsCommitment] ++ (SDKScalarRelation.groups x).flatten

theorem layout (header : Header) (x : Scalar) :
    fields header x =
      let marker := scalar (Field.modulus - 2)
      [header.bindingInput, header.communicationsCommitment,
       scalar 16, one, one, marker, x,
       scalar 12, one, marker, x,
       scalar 16, one, one, marker, zero,
       scalar 17, one, one, marker, x,
       scalar 145] := rfl

theorem fields_eq_iff (h k : Header) (x y : Scalar) :
    fields h x = fields k y ↔ h = k ∧ x = y := by
  cases h
  cases k
  simp [layout, Header.mk.injEq, and_assoc]

private theorem payload_append (a b : List (PreviewEntry NativeState.Op)) :
    payload opFields (a ++ b) = payload opFields a ++ payload opFields b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [payload, ih]

/-- Every ordered partition of the five active operations fits the ledger cap.
The proof allows either transcript to be absent. -/
theorem statement (header : Header) (x : Scalar) (parts : Partitions)
    (split : Partitioned parts (operations x x)) :
    publicInputs opFields header parts = some (fields header x) := by
  unfold Partitioned at split
  have count : (partitionEntries parts.guaranteed).length +
      (partitionEntries parts.fallible).length = 5 := by
    rw [← List.length_append, split]
    rfl
  have width : (payload opFields (partitionEntries parts.guaranteed)).length +
      (payload opFields (partitionEntries parts.fallible)).length = 20 := by
    rw [← List.length_append, ← payload_append, split]
    rfl
  apply (publicInputs_success_iff _ _ _ _).mpr
  constructor
  · rw [List.append_assoc, ← payload_append, split]
    rfl
  · simp only [publicInputsLength, maxPublicInputs, ← payload_length_eq_payloadWidth]
    omega

/-- The program evaluated by the actual decoded plan has the claimed grouping.
The single Popeq result appears on the public output tape, separate from the
empty ZKIR return vector. -/
theorem accepted_transcript (plan call : Json) (matched : Matches plan)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (x old given proposed : Scalar) (inputs : List Scalar) (after : NativeState.Machine)
    (native : Accepted plan call hash x old given proposed inputs after) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment given proposed) plan =
        some (operations x x) ∧
      (operations x x).map opFields = SDKScalarRelation.groups x ∧
      after.reads.map NativeState.Cell.value = [x] ∧
      ImpactTranscriptSchedule.evaluateSchedule 2 context (environment given proposed)
        (fun _ => none) plan = some (List.replicate 5 none) ∧
      ∀ w, SDKScalarRelation.program.returns w = [] := by
  obtain ⟨bound, _, rfl, rfl, rfl⟩ :=
    (accepted_raw_iff plan call matched checked hash _ _ _ _ _ _).mp native
  exact ⟨evaluate plan matched _ _ (Nat.le_of_lt_succ bound) (Nat.le_of_lt_succ bound),
    rfl, rfl, activity plan matched _, fun _ => rfl⟩

/-- These are independent candidate vectors at the Rust processor boundary. -/
structure Transcript where
  privateTape : List Scalar
  publicOutputs : List Scalar
  publicInputs : List Scalar
  statement : List Scalar
  deriving DecidableEq

def checkTranscript (header : Header) (x supplied proposed : Scalar) (t : Transcript) : _root_.Bool :=
  checkInputs x supplied proposed t.privateTape &&
    decide (t.publicOutputs = [x] ∧ t.publicInputs = (SDKScalarRelation.groups x).flatten ∧
      t.statement = fields header x)

/-- Under both artifact checks, the executable comparison is equivalent to a
decoded execution with matching read, ordered operation fields and ledger
statement. No fixed initial total or hidden witness is assumed. -/
theorem check_iff (plan call : Json) (matched : Matches plan)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (header : Header) (x old given proposed : Scalar) (t : Transcript) :
    checkTranscript header x given proposed t = Bool.true ↔
      ∃ after ops, Accepted plan call hash x old given proposed t.privateTape after ∧
        ImpactPlanAgreement.evaluatePlan 2 context (environment given proposed) plan = some ops ∧
        t.publicOutputs = after.reads.map NativeState.Cell.value ∧
        t.publicInputs = (ops.map opFields).flatten ∧
        ∀ parts, Partitioned parts ops → publicInputs opFields header parts = some t.statement := by
  simp only [checkTranscript, Bool.and_eq_true, decide_eq_true_eq,
    checkInputs_iff plan call matched checked hash x old given proposed]
  constructor
  · rintro ⟨⟨after, native⟩, out, tape, exactFields⟩
    obtain ⟨evaluated, encoded, reads, _⟩ :=
      accepted_transcript plan call matched checked hash _ _ _ _ _ _ native
    refine ⟨after, _, native, evaluated, out.trans reads.symm, ?_, ?_⟩
    · rw [encoded, tape]
    · intro parts split
      rw [exactFields]
      exact statement header x parts split
  · rintro ⟨after, ops, native, ran, out, tape, all⟩
    obtain ⟨evaluated, encoded, reads, _⟩ :=
      accepted_transcript plan call matched checked hash _ _ _ _ _ _ native
    rw [evaluated] at ran
    cases ran
    let parts : Partitions := ⟨some ⟨(operations x x).map PreviewEntry.active, 0⟩, none⟩
    have split : Partitioned parts (operations x x) := by rfl
    refine ⟨⟨after, native⟩, out.trans reads, ?_, ?_⟩
    · rw [tape, encoded]
    · exact Option.some.inj ((all parts split).symm.trans (statement header x parts split))

end Noctium.SDKScalarStatement
