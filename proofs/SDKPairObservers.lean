import proofs.SDKPairWitnessControl
import proofs.SDKPairArgumentsOperation

/-! Compare the two successful-only source policies with the observations of
the PairWitness provider and staged journal, and the opened PairCallArguments
header. An opened header means the ordered argument fields themselves. These
theorems give no observer access to an opening, prove no linkage to a caller
and make no claim about distinguishability of unopened commitments. -/
namespace Noctium.SDKPairObservers

open Lean Verification NativeRelation
open SDKPairWitnessVerification (Request ledger)
open SDKPairWitnessControl (interpret fields)
open SDKPairArgumentsVerification (HeaderMatches committedFields privateFields embed)
open SDKPairArgumentsImpact (Matches Accepted)

def invocation (ctx : EvalContext) (old : Fin 256) (r : Request) : Invocation :=
  ⟨ctx, r.env, ledger old⟩

def outcome (p : AuditPolicy) (ctx : EvalContext) (old : Fin 256) (r : Request) :=
  p.subject.execute (invocation ctx old r)

def covered (p : AuditPolicy) (ctx : EvalContext) (old : Fin 256) (a b : Request) : Prop :=
  p.privacy.scope.covers (outcome p ctx old a) (outcome p ctx old b)

/-- For both source operations the caller learns the same acceptance bit
as the staged control. No error messages are part of this observation. -/
theorem status_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) (r : Request) :
    ((outcome SDKPairWitnessVerification.policy ctx old r).toOption.isSome = Bool.true ↔
      r.valid) ∧
    ((outcome SDKPairArgumentsVerification.policy ctx old r).toOption.isSome = Bool.true ↔
      r.valid) ∧
    ((interpret r).disclosed.isSome = Bool.true ↔ r.valid) := by
  refine ⟨?_, ?_, SDKPairWitnessControl.status_iff r⟩
  · change (SDKPairWitnessVerification.subject.entry.run ctx r.env (ledger old)).toOption.isSome =
      Bool.true ↔ _
    rw [SDKPairWitnessVerification.claim_result ctx modulus r old]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by decide) (by assumption)
  · change (SDKPairArgumentsVerification.subject.entry.run ctx r.env (ledger old)).toOption.isSome =
      Bool.true ↔ _
    rw [SDKPairArgumentsVerification.claim_result ctx modulus r old]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by decide) (by assumption)

private theorem covers_iff (l r : Outcome) :
    ObservationScope.successfulOnly.covers l r ↔
      l.toOption.isSome = Bool.true ∧ r.toOption.isSome = Bool.true := by
  cases l <;> cases r <;> simp [ObservationScope.covers, Except.toOption]
  exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem scope_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) (a b : Request) :
    (covered SDKPairWitnessVerification.policy ctx old a b ↔ a.valid ∧ b.valid) ∧
    (covered SDKPairArgumentsVerification.policy ctx old a b ↔ a.valid ∧ b.valid) := by
  constructor
  · exact (covers_iff _ _).trans (and_congr (status_iff ctx modulus old a).1
      (status_iff ctx modulus old b).1)
  · exact (covers_iff _ _).trans (and_congr (status_iff ctx modulus old a).2.1
      (status_iff ctx modulus old b).2.1)

/-- Instantiate each registered privacy theorem on the same pair of typed
invocations. Both policies have no release function. Compare each operation
to itself, since only PairCallArguments has an explicit return slot. -/
theorem successful_sources (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) (a b : Request) (same : a.expected = b.expected)
    (left : a.valid) (right : b.valid) :
    outcome SDKPairWitnessVerification.policy ctx old a =
      outcome SDKPairWitnessVerification.policy ctx old b ∧
    outcome SDKPairArgumentsVerification.policy ctx old a =
      outcome SDKPairArgumentsVerification.policy ctx old b := by
  have admissible (r : Request) :
      SDKPairWitnessVerification.subject.admissible (invocation ctx old r) :=
    ⟨⟨old, rfl⟩, modulus, r, rfl⟩
  have equal : SDKPairWitnessVerification.subject.publicEquivalent
      (invocation ctx old a) (invocation ctx old b) := by
    refine ⟨rfl, rfl, ?_⟩
    change [("expected", some (Value.uint 255 a.expected.val))] =
      [("expected", some (Value.uint 255 b.expected.val))]
    rw [same]
  obtain ⟨witnessScope, argumentScope⟩ := scope_iff ctx modulus old a b
  exact ⟨SDKPairWitnessVerification.privacy _ _ (admissible a) (admissible b) equal
      trivial (witnessScope.mpr ⟨left, right⟩),
    SDKPairArgumentsVerification.privacy _ _ (admissible a) (admissible b) equal
      trivial (argumentScope.mpr ⟨left, right⟩)⟩

/-- Changing only the private answer flag changes the success bit. Neither
source policy extends to all outcomes under its existing no-release rule. -/
theorem all_outcomes_refuted :
    ¬ PrivacyObligation {SDKPairWitnessVerification.policy with
      privacy := {releases := .none, scope := .allOutcomes}} ∧
    ¬ PrivacyObligation {SDKPairArgumentsVerification.policy with
      privacy := {releases := .none, scope := .allOutcomes}} := by
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let yes : Request := ⟨7, ⟨1, Bool.false⟩, ⟨7, Bool.true⟩⟩
  let no : Request := ⟨7, ⟨1, Bool.false⟩, ⟨7, Bool.false⟩⟩
  have valid : yes.valid := ⟨rfl, rfl⟩
  have invalid : ¬ no.valid := fun h => Bool.false_ne_true h.2
  have adm (r : Request) :
      SDKPairWitnessVerification.subject.admissible (invocation ctx 0 r) :=
    ⟨⟨0, rfl⟩, rfl, r, rfl⟩
  have same : SDKPairWitnessVerification.subject.publicEquivalent
      (invocation ctx 0 yes) (invocation ctx 0 no) := ⟨rfl, rfl, rfl⟩
  constructor
  · intro privacy
    have eq : outcome SDKPairWitnessVerification.policy ctx 0 yes =
        outcome SDKPairWitnessVerification.policy ctx 0 no :=
      privacy _ _ (adm yes) (adm no) same trivial trivial
    have signal := (status_iff ctx rfl 0 yes).1.mpr valid
    rw [eq] at signal
    exact invalid ((status_iff ctx rfl 0 no).1.mp signal)
  · intro privacy
    have eq : outcome SDKPairArgumentsVerification.policy ctx 0 yes =
        outcome SDKPairArgumentsVerification.policy ctx 0 no :=
      privacy _ _ (adm yes) (adm no) same trivial trivial
    have signal := (status_iff ctx rfl 0 yes).2.1.mpr valid
    rw [eq] at signal
    exact invalid ((status_iff ctx rfl 0 no).2.1.mp signal)

/-- At fixed public input, both the disclosure and the staged journal
distinguish precisely success from failure, including failed pairs excluded
from the registered policies. No durable store is involved. -/
theorem stages_iff (a b : Request) (same : a.expected = b.expected) :
    ((interpret a).disclosed = (interpret b).disclosed ↔ (a.valid ↔ b.valid)) ∧
    ((interpret a).writes = (interpret b).writes ↔ (a.valid ↔ b.valid)) := by
  by_cases left : a.valid <;> by_cases right : b.valid <;>
    simp [SDKPairWitnessControl.successful, SDKPairWitnessControl.refused, left, right, same]

/-- The callback precedes validation, so even two failed invocations can
have different provider observations. -/
theorem provider_iff (a b : Request) :
    (interpret a).providerView = (interpret b).providerView ↔
      fields a.request = fields b.request ∧ fields a.answer = fields b.answer := by
  simp [SDKPairWitnessControl.Observation.providerView, SDKPairWitnessControl.callback_fields]

theorem opened_iff (a b : Request) (argsA argsB : List Scalar)
    (openedA : HeaderMatches a argsA) (openedB : HeaderMatches b argsB) :
    argsA = argsB ↔ fields a.request = fields b.request := by
  rw [(SDKPairArgumentsVerification.header_iff _ _).mp openedA,
    (SDKPairArgumentsVerification.header_iff _ _).mp openedB]
  have flag (x y : _root_.Bool) : bit x = bit y ↔ x = y := by
    cases x <;> cases y <;> decide
  simp only [committedFields, List.cons.injEq, and_true, flag, fields, Prod.mk.injEq]
  simp [embed, Fin.ext_iff]

/-- For two accepted and aligned calls the private replies and returned
amounts agree. Comparing opened arguments distinguishes exactly the same
requests as comparing the PairWitness provider's request/reply pairs. -/
theorem successful_native (plan call : Json) (matched : Matches plan)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true) (hash : Hash)
    (a b : Request) (same : a.expected = b.expected)
    (old givenA writtenA givenB writtenB : Fin 256)
    (argsA argsB returnsA returnsB : List Scalar) (afterA afterB : NativeState.Machine)
    (openedA : HeaderMatches a argsA) (openedB : HeaderMatches b argsB)
    (left : Accepted plan call hash (embed a.expected) (embed old) (embed givenA)
      (embed writtenA) argsA (privateFields a) returnsA afterA)
    (right : Accepted plan call hash (embed b.expected) (embed old) (embed givenB)
      (embed writtenB) argsB (privateFields b) returnsB afterB) :
    privateFields a = privateFields b ∧ returnsA = returnsB ∧ afterA = afterB ∧
    (interpret a).writes = (interpret b).writes ∧
    ((interpret a).providerView = (interpret b).providerView ↔ argsA = argsB) := by
  obtain ⟨_, validA, retA, _, _, finalA⟩ :=
    (SDKPairArgumentsVerification.native_iff plan call matched checked hash a old _ _ _ _ _).mp
      ⟨openedA, left⟩
  obtain ⟨_, validB, retB, _, _, finalB⟩ :=
    (SDKPairArgumentsVerification.native_iff plan call matched checked hash b old _ _ _ _ _).mp
      ⟨openedB, right⟩
  have replies : fields a.answer = fields b.answer := by
    simp [fields, validA.1, validA.2, validB.1, validB.2, same]
  refine ⟨?_, by rw [retA, retB, same], by rw [finalA, finalB, same],
    (stages_iff a b same).2.mpr (iff_of_true validA validB), ?_⟩
  · simp [privateFields, validA.1, validA.2, validB.1, validB.2, same]
  · rw [provider_iff, opened_iff a b argsA argsB openedA openedB]
    exact and_iff_left replies

end Noctium.SDKPairObservers
