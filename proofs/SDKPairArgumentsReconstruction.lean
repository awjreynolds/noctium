import proofs.SDKPairArgumentsOperation
import proofs.SDKPairWitnessReconstruction

/-! Recover the typed invocation from arbitrary scalar streams and ordered
CALL fields. The header supplies the values entering the communications
commitment. This model neither opens a commitment nor authenticates its caller.
The header and witness tapes are separate even when their values coincide. -/
namespace Noctium.SDKPairArgumentsReconstruction

open Lean Verification NativeRelation SDKPairArgumentsImpact SDKPairArgumentsVerification
open SDKPairWitnessImpact (context environment)

/-- The two operations have the same five Impact operations. Transfer only
the operand bounds, independently of their distinct circuit layouts. -/
theorem operand_bounds (plan : Json) (matched : Matches plan)
    (supplied proposed : Scalar) (ops : List NativeState.Op)
    (ran : ImpactPlanAgreement.evaluatePlan 3 context (environment supplied proposed) plan = some ops) :
    supplied.val ≤ 255 ∧ proposed.val ≤ 255 := by
  let sibling := (((referencePlan.setObjVal! "contractName" (.str "TypedWitness.PairWitness")).setObjVal!
    "entrypoint" (.str "claim")).setObjVal! "nativeCircuitFile"
      (.str "TypedWitness.PairWitness.claim.zkir")).setObjVal! "target"
      (.str "midnight-ledger-9-zkir-3.2.1")
  have ok : SDKPairWitnessImpact.Matches sibling := by
    constructor <;> with_unfolding_all rfl
  apply SDKPairWitnessReconstruction.operand_bounds sibling ok supplied proposed ops
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches ok.2 3 context
    (environment supplied proposed) (fun _ => none)).1]
  exact (ImpactScheduleComparison.evaluations_eq_of_matches matched.2 3 context
    (environment supplied proposed) (fun _ => none)).1.symm.trans ran

/-- Start with one satisfying assignment and arbitrary public, private,
argument and return tapes. The checked plan's return expression follows
from successful execution and the recovered bound on the proposed write. -/
def RawAccepted (plan call : Json) (hash : Hash) (old supplied proposed : Scalar)
    (raw : InputStreams) (args returns : List Scalar) (after : NativeState.Machine) : Prop :=
  ∃ ops p w,
    ImpactPlanAgreement.evaluatePlan 3 context (environment supplied proposed) plan = some ops ∧
    NativeRelationJson.decodeScalarCall call = .ok p ∧
    CircuitSatisfies hash p.body raw w (NativeState.groups ops) ∧
    SDKPairArgumentsRelation.Header p w args returns ∧
    ImpactTranscriptSchedule.evaluateSchedule 3 context (environment supplied proposed)
      (fun _ => none) plan = some (p.body.skips w) ∧
    NativeState.run ops (initial old) = some after

variable {plan call : Json} {hash : Hash} {old supplied proposed : Scalar}
  {raw : InputStreams} {args returns : List Scalar} {after : NativeState.Machine}

theorem accepted_raw_iff (matched : Matches plan)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true) :
    RawAccepted plan call hash old supplied proposed raw args returns after ↔
      raw.publicValues = [supplied] ∧ supplied.val < 256 ∧
      (∃ a b : Scalar, a.val < 256 ∧ b.val < 2 ∧ args = [a, b]) ∧
      raw.privateValues = [supplied, one] ∧ returns = [supplied] ∧
      proposed = supplied ∧ after = successor supplied := by
  obtain ⟨pub, priv⟩ := raw
  constructor
  · rintro ⟨ops, p, w, ran, decoded, sat, header, skips, final⟩
    obtain ⟨hs, hp⟩ := operand_bounds plan matched supplied proposed ops ran
    have shape : pub = [w "%input_expected"] := by
      rw [SDKPairArgumentsRelation.decode_checked checked] at decoded
      cases decoded
      exact sat.publicInputs.symm
    subst pub
    have native : Accepted plan call hash (w "%input_expected") old supplied proposed
        args priv returns after :=
      ⟨ops, p, w, ran, decoded, sat, header, skips, final,
        evaluate_return plan matched supplied proposed hp⟩
    obtain ⟨byte, pair, reply, returned, rfl, writeEq, stateEq⟩ :=
      (accepted_iff plan call matched checked hash _ _ _ _ _ _ _ _ hs hp).mp native
    exact ⟨rfl, byte, pair, reply, returned, writeEq, stateEq⟩
  · rintro ⟨shape, byte, pair, reply, returned, rfl, stateEq⟩
    change pub = [proposed] at shape
    subst pub
    obtain ⟨ops, p, w, ran, decoded, sat, header, skips, final, _⟩ :=
      (accepted_iff plan call matched checked hash proposed old proposed proposed args priv returns after
        (Nat.le_of_lt_succ byte) (Nat.le_of_lt_succ byte)).mpr
          ⟨byte, pair, reply, returned, rfl, rfl, stateEq⟩
    exact ⟨ops, p, w, ran, decoded, sat, header, skips, final⟩

/-- For each successful trace, every typed request fits the same private
reply, public input, return field, Impact operands and successor, by varying
only the two argument fields. The caller must independently bind those fields. -/
theorem free_arguments (matched : Matches plan)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true)
    (native : RawAccepted plan call hash old supplied proposed raw args returns after)
    (amount : Fin 256) (flag : _root_.Bool) :
    RawAccepted plan call hash old supplied proposed raw [embed amount, bit flag] returns after := by
  obtain ⟨pub, byte, _, reply, returned, writeEq, final⟩ :=
    (accepted_raw_iff matched checked).mp native
  exact (accepted_raw_iff matched checked).mpr
    ⟨pub, byte, ⟨embed amount, bit flag, amount.isLt, by cases flag <;> decide, rfl⟩,
      reply, returned, writeEq, final⟩

/-- The decoded argument header and both streams uniquely identify a typed
request and answer. Concatenation here only reuses the pair encoding lemma. -/
theorem request_unique (a b : Request) (pub : embed a.expected = embed b.expected)
    (argsEq : committedFields a = committedFields b)
    (replyEq : privateFields a = privateFields b) : a = b := by
  apply SDKPairWitnessReconstruction.request_unique a b pub
  change committedFields a ++ privateFields a = committedFields b ++ privateFields b
  rw [argsEq, replyEq]

private theorem bit_value (x : Scalar) (bound : x.val < 2) : bit (decide (x = one)) = x := by
  by_cases eq : x = one
  · simp [eq, bit]
  · have ne : x.val ≠ 1 := fun h => eq (Fin.ext h)
    rw [decide_eq_false eq]
    exact Fin.ext (show 0 = x.val by omega)

abbrev Encodes (r : Request) (raw : InputStreams) (args : List Scalar) : Prop :=
  raw.publicValues = [embed r.expected] ∧ HeaderMatches r args ∧
    raw.privateValues = privateFields r

theorem reconstruct (matched : Matches plan)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (prior : Fin 256)
    (native : RawAccepted plan call hash (embed prior) supplied proposed raw args returns after) :
    ∃ r : Request, Encodes r raw args ∧ r.valid ∧
      subject.entry.run ctx r.env (ledger prior) = .ok (result r.expected, ledger r.expected) ∧
      ReturnMatches (result r.expected) returns ∧ supplied = embed r.expected ∧
      proposed = embed r.expected ∧ after = successor (embed r.expected) ∧
      ∀ other : Request, Encodes other raw args → other = r := by
  obtain ⟨pub, byte, ⟨a, b, ha, hb, fields⟩, reply, returned, written, final⟩ :=
    (accepted_raw_iff matched checked).mp native
  let x : Fin 256 := ⟨supplied.val, byte⟩
  let r : Request := ⟨x, ⟨⟨a.val, ha⟩, decide (b = one)⟩, ⟨x, Bool.true⟩⟩
  have valid : r.valid := ⟨rfl, rfl⟩
  have header : args = committedFields r := by
    change args = [a, bit (decide (b = one))]
    rw [bit_value b hb, fields]
  refine ⟨r, ⟨pub, (header_iff _ _).mpr header, reply⟩, valid,
    (accepted ctx modulus r prior _ _).mpr ⟨valid, rfl, rfl⟩, (return_iff _ _).mpr returned,
    rfl, written, final, ?_⟩
  rintro other ⟨samePublic, sameHeader, samePrivate⟩
  exact request_unique other r (List.cons.inj (samePublic.symm.trans pub)).1
    (((header_iff _ _).mp sameHeader).symm.trans header) (samePrivate.symm.trans reply)

/-- Executable existence test for the raw evidence. It intentionally has no
caller identity input. Compare the authenticated request separately. -/
def checkInputs (raw : InputStreams) (args returns : List Scalar)
    (supplied proposed : Scalar) : _root_.Bool :=
  match args with
  | [a, b] => decide (raw.publicValues = [supplied] ∧ supplied.val < 256 ∧
      a.val < 256 ∧ b.val < 2 ∧ raw.privateValues = [supplied, one] ∧
      returns = [supplied] ∧ proposed = supplied)
  | _ => Bool.false

theorem checkInputs_iff (matched : Matches plan)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true)
    (hash : Hash) (old supplied proposed : Scalar) (raw : InputStreams) (args returns : List Scalar) :
    checkInputs raw args returns supplied proposed = Bool.true ↔
      ∃ after, RawAccepted plan call hash old supplied proposed raw args returns after := by
  constructor
  · intro valid
    unfold checkInputs at valid
    split at valid
    · rename_i a b
      obtain ⟨pub, byte, ha, hb, reply, returned, written⟩ := of_decide_eq_true valid
      exact ⟨_, (accepted_raw_iff matched checked).mpr
        ⟨pub, byte, ⟨a, b, ha, hb, rfl⟩, reply, returned, written, rfl⟩⟩
    · contradiction
  · rintro ⟨after, native⟩
    obtain ⟨pub, byte, ⟨a, b, ha, hb, header⟩, reply, returned, written, _⟩ :=
      (accepted_raw_iff matched checked).mp native
    simp [checkInputs, header, pub, byte, ha, hb, reply, returned, written]

/-- Check the ordered header against an independently supplied caller request.
A caller must authenticate the opening before using this value comparison. -/
def checkHeader (r : Request) (args : List Scalar) : _root_.Bool :=
  decide (args = committedFields r)

theorem checkHeader_iff (r : Request) (args : List Scalar) :
    checkHeader r args = Bool.true ↔ HeaderMatches r args := by
  rw [checkHeader, decide_eq_true_eq, header_iff]

end Noctium.SDKPairArgumentsReconstruction
