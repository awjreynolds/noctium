import proofs.SDKPairCallerReconstruction
import proofs.SDKPairArgumentsReconstruction
import proofs.SDKCallerObservers

/-! Join two decoded executions of PairCaller.forward and PairCallArguments.claim.
The target, opening and communication commitment come from the surrounding
call offer. The checker compares both hash observations and the ordered
preimages. It does not authenticate the offer, deliver the claim or settle
a transaction. The observers below omit fees, timing, proof bytes and hash
traffic. No cryptographic hiding or collision resistance is assumed. -/

namespace Noctium.SDKPairNativeJoin

open Lean Verification NativeRelation SDKPairComposition
open SDKPairCallerVerification (privateFields HashAgrees)
open SDKPairCallerReconstruction (decodeInputs encode expectedView)
open SDKPairArgumentsVerification (Request embed committedFields result ledger)
open SDKPairArgumentsImpact (successor)

@[ext] structure Frame where
  callerTape : InputStreams
  groups : List (List Scalar)
  target : List Nat
  opening : Scalar
  calleeTape : InputStreams
  header : List Scalar
  returns : List Scalar
  supplied : Scalar
  proposed : Scalar
  commitment : Scalar

def Frame.preimage (t : Frame) := t.opening :: (t.header ++ t.returns)

/-- Two local checks with no relation between their subjects. -/
def legs (callerHash : Hash) (t : Frame) : _root_.Bool :=
  SDKPairCallerReconstruction.checkInputs callerHash t.callerTape t.groups &&
  SDKPairArgumentsReconstruction.checkInputs t.calleeTape t.header t.returns t.supplied t.proposed

def check (callerHash offerHash : Hash) (t : Frame) : _root_.Bool :=
  legs callerHash t &&
    match decodeInputs t.callerTape with
    | none => Bool.false
    | some (route, _) => decide (route = t.target ∧ t.callerTape.privateValues = t.preimage ∧
        callerHash t.callerTape.privateValues = t.commitment ∧ offerHash t.preimage = t.commitment)

/-- The callee's scalar circuit is independent of its supplied hash.
Its three call fields and the offer opening are checked separately. -/
theorem check_iff {callerCall plan call : Json}
    (checkedCaller : SDKPairCallerRelation.checked callerCall = Bool.true)
    (matched : SDKPairArgumentsImpact.Matches plan)
    (checkedCallee : SDKPairArgumentsRelation.checked call = Bool.true)
    (callerHash offerHash : Hash) (old : Scalar) (t : Frame) :
    check callerHash offerHash t = Bool.true ↔
      (SDKPairCallerReconstruction.RawAccepted callerCall callerHash t.callerTape t.groups ∧
        ∃ after, SDKPairArgumentsReconstruction.RawAccepted plan call offerHash old
          t.supplied t.proposed t.calleeTape t.header t.returns after) ∧
      (∃ f, decodeInputs t.callerTape = some (t.target, f)) ∧
      t.callerTape.privateValues = t.preimage ∧
      callerHash t.callerTape.privateValues = t.commitment ∧ offerHash t.preimage = t.commitment := by
  rw [check, legs, Bool.and_eq_true, Bool.and_eq_true,
    SDKPairCallerReconstruction.checkInputs_iff checkedCaller,
    SDKPairArgumentsReconstruction.checkInputs_iff matched checkedCallee offerHash old]
  cases h : decodeInputs t.callerTape with
  | none => simp
  | some pair =>
    obtain ⟨route, f⟩ := pair
    simp

def request (f : Forward) : Request := ⟨f.expected, f.request, f.expected, Bool.true⟩

def emit (route : List Nat) (f : Forward) (digest : Scalar) : Frame :=
  let x := embed f.expected
  ⟨encode route f, SDKPairCallerRelation.groups (SDKPairCallerImpact.high route)
    (SDKPairCallerImpact.low route) digest, route, f.opening, ⟨[x], [x, one]⟩,
    committedFields (request f), [x], x, x, digest⟩

theorem complete (callerHash offerHash : Hash) (route : List Nat) (ok : Address route)
    (f : Forward) (digest : Scalar)
    (callerOk : callerHash (privateFields f) = digest)
    (offerOk : offerHash (privateFields f) = digest) :
    check callerHash offerHash (emit route f digest) = Bool.true := by
  have flag : (bit f.request.okay).val < 2 := by cases f.request.okay <;> decide
  have payload : (emit route f digest).preimage = privateFields f := rfl
  have decoded := SDKPairCallerReconstruction.decode_encode route ok f
  have priv : (encode route f).privateValues = privateFields f := rfl
  unfold check legs SDKPairCallerReconstruction.checkInputs
  rw [payload]
  simp only [emit, decoded, priv, callerOk, offerOk, expectedView, SDKPairArgumentsReconstruction.checkInputs,
    committedFields, request, decide_eq_true_eq, Bool.and_eq_true]
  simp only [true_and, and_true]
  exact ⟨f.expected.isLt, f.request.amount.isLt, flag⟩

/-- Every accepted pair fixes the entire typed caller, the callee's two
argument slots, private reply, return, and public write. -/
theorem reconstruct {callerHash offerHash : Hash} {t : Frame}
    (accepted : check callerHash offerHash t = Bool.true) :
    ∃ f, Address t.target ∧ t = emit t.target f t.commitment ∧
      callerHash (privateFields f) = t.commitment ∧ offerHash (privateFields f) = t.commitment := by
  rw [check, legs, Bool.and_eq_true, Bool.and_eq_true] at accepted
  obtain ⟨⟨callerOk, calleeOk⟩, linked⟩ := accepted
  unfold SDKPairCallerReconstruction.checkInputs at callerOk
  cases decoded : decodeInputs t.callerTape with
  | none => simp [decoded] at callerOk
  | some pair =>
    obtain ⟨route, f⟩ := pair
    rw [decoded] at callerOk linked
    obtain ⟨rfl, inputs, left, right⟩ := of_decide_eq_true linked
    obtain ⟨address, encoded⟩ := (SDKPairCallerReconstruction.decode_iff _ _ _).mp decoded
    have tape : t.callerTape.privateValues = privateFields f := by rw [encoded]; rfl
    rw [← inputs, tape] at right
    rw [tape] at inputs left
    have groups := of_decide_eq_true callerOk
    rw [expectedView, left] at groups
    unfold SDKPairArgumentsReconstruction.checkInputs at calleeOk
    split at calleeOk
    · rename_i a b header
      obtain ⟨pub, _, _, _, priv, ret, written⟩ := of_decide_eq_true calleeOk
      rw [Frame.preimage, header, ret, privateFields] at inputs
      simp only [List.cons.injEq, List.cons_append, List.nil_append, and_true] at inputs
      obtain ⟨nonce, amount, flag, expected⟩ := inputs
      have both : t.calleeTape = ⟨[t.supplied], [t.supplied, one]⟩ := by
        rw [← pub, ← priv]
      refine ⟨f, address, ?_, left, right⟩
      apply Frame.ext
      · exact encoded
      · exact groups
      · rfl
      · exact nonce.symm
      · rw [both, ← expected]; rfl
      · rw [header, ← amount, ← flag]; rfl
      · rw [ret, ← expected]; rfl
      · exact expected.symm
      · exact written.trans expected.symm
      · rfl
    · contradiction


variable {callerHash offerHash : Hash} {t : Frame}

/-- For each supplied prior cell, the checked artifacts agree on one
source composition. Only the source inspection needs the source oracle.
The reference evaluator still refuses actual foreign dispatch. -/
theorem preserves {callerPlan callerCall plan call : Json}
    (matchedCaller : SDKPairCallerImpact.Matches callerPlan)
    (checkedCaller : SDKPairCallerRelation.checked callerCall = Bool.true)
    (matched : SDKPairArgumentsImpact.Matches plan)
    (checkedCallee : SDKPairArgumentsRelation.checked call = Bool.true)
    (old : Fin 256) (accepted : check callerHash offerHash t = Bool.true) :
    ∃ f, t = emit t.target f t.commitment ∧
      SDKPairCallerVerification.Inspected callerPlan callerCall callerHash t.target f
        (SDKPairCallerImpact.trace t.target t.commitment) ∧
      SDKPairArgumentsReconstruction.RawAccepted plan call offerHash (embed old)
        t.supplied t.proposed t.calleeTape t.header t.returns (successor t.supplied) ∧
      ∀ ctx : EvalContext, ctx.modulus = Field.modulus →
        Composed ctx f t.target t.target t.opening (request f) old (result f.expected)
          (ledger f.expected) ∧
        (HashAgrees ctx callerHash f →
          SDKPairCallerVerification.evaluate ctx f t.target =
            .ok (t.target, EntryPointHash.hash SDKPairArgumentsVerification.subject.entry.name,
              t.commitment.val)) := by
  obtain ⟨f, address, shape, left, _⟩ := reconstruct accepted
  obtain ⟨⟨_, after, native⟩, _⟩ :=
    (check_iff checkedCaller matched checkedCallee callerHash offerHash (embed old) t).mp accepted
  have final := (SDKPairArgumentsReconstruction.accepted_raw_iff matched checkedCallee).mp native
  rw [final.2.2.2.2.2.2] at native
  have inspected := (SDKPairCallerVerification.native_iff callerPlan callerCall matchedCaller
    checkedCaller callerHash t.target address f (SDKPairCallerImpact.trace t.target t.commitment)).mpr
      (by rw [left])
  refine ⟨f, shape, inspected, native, fun ctx modulus => ⟨?_, fun agrees => ?_⟩⟩
  · have nonce : t.opening = f.opening := congrArg Frame.opening shape
    exact (composed_iff ctx modulus f t.target t.target address _ _ _ _ _).mpr
      ⟨rfl, SDKCallerObservers.claim_selector.2, nonce.symm, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  · have seen := (SDKPairCallerVerification.soundness callerPlan callerCall matchedCaller
      checkedCaller callerHash ctx modulus t.target address f agrees _ inspected).1
    rw [← SDKCallerObservers.claim_selector.2, ← SDKCallerObservers.claim_selector.1]
    exact seen

/-- Include the full caller transcript and the callee public input.
The opened view additionally includes the callee argument and return slots.
Neither view includes the opening or the oracle's input list. -/
def publicView (t : Frame) := (t.groups, t.calleeTape.publicValues)

def openedView (t : Frame) := (publicView t, t.header, t.returns)

private theorem selected (ok : check callerHash offerHash t = Bool.true) :
    Address t.target ∧
    publicView t = (SDKPairCallerImpact.transcript t.target t.target
      SDKPairCallerRelation.selectorBytes t.commitment, [t.supplied]) ∧
    t.returns = [t.supplied] := by
  obtain ⟨f, address, shape, _, _⟩ := reconstruct ok
  refine ⟨address, ?_⟩
  rw [shape]
  simp only [publicView, emit, SDKPairCallerImpact.transcript,
    SDKPairCallerImpact.selector_encoding.1, SDKPairCallerImpact.selector_encoding.2]
  exact ⟨rfl, trivial⟩

variable {otherHash otherOffer : Hash} {u : Frame}

theorem public_iff (left : check callerHash offerHash t = Bool.true)
    (right : check otherHash otherOffer u = Bool.true) :
    publicView t = publicView u ↔
      t.target = u.target ∧ t.commitment = u.commitment ∧ t.supplied = u.supplied := by
  obtain ⟨a, first, _⟩ := selected left
  obtain ⟨b, second, _⟩ := selected right
  rw [first, second, Prod.mk.injEq, SDKCallerObservers.transcript_iff _ _ a b]
  simp [and_assoc]

theorem opened_iff (left : check callerHash offerHash t = Bool.true)
    (right : check otherHash otherOffer u = Bool.true) :
    openedView t = openedView u ↔
      publicView t = publicView u ∧ t.header = u.header := by
  constructor
  · intro same
    exact ⟨congrArg Prod.fst same, congrArg (fun v => v.2.1) same⟩
  · rintro ⟨same, header⟩
    rw [openedView, openedView, same, header, (selected left).2.2, (selected right).2.2,
      ((public_iff left right).mp same).2.2]

/-- A disagreement on this exact input fails even if each leg satisfies
its own relation. No agreement elsewhere is needed. -/
theorem oracle_mismatch (different : callerHash t.preimage ≠ offerHash t.preimage) :
    check callerHash offerHash t = Bool.false := by
  cases h : check callerHash offerHash t
  · rfl
  obtain ⟨f, _, shape, left, right⟩ := reconstruct h
  have inputs : t.preimage = privateFields f := congrArg Frame.preimage shape
  exact absurd (by rw [inputs, left, right]) different

/-- A constant test oracle admits two distinct, individually linked
requests with identical public observations. Swapping their headers still
passes both local checks and the digest comparison, yet fails the join. -/
theorem collision (route : List Nat) (ok : Address route) :
    let h : Hash := fun _ => one
    let a := emit route ⟨one, ⟨1, Bool.false⟩, 7⟩ one
    let b := emit route ⟨one, ⟨0, Bool.true⟩, 7⟩ one
    let crossed := {a with header := b.header}
    check h h a = Bool.true ∧ check h h b = Bool.true ∧
      publicView a = publicView b ∧ openedView a ≠ openedView b ∧
      legs h crossed = Bool.true ∧
      h crossed.callerTape.privateValues = h crossed.preimage ∧
      check h h crossed = Bool.false := by
  intro h a b crossed
  have first : check h h a = Bool.true := complete h h route ok _ one rfl rfl
  have second : check h h b = Bool.true := complete h h route ok _ one rfl rfl
  have different : a.header ≠ b.header := by
    change [one, zero] ≠ [zero, one]
    decide
  have localOk : legs h crossed = Bool.true :=
    (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp first).1 |>.1,
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp second).1 |>.2⟩
  refine ⟨first, second, rfl, fun same => different ((opened_iff first second).mp same).2,
    localOk, rfl, ?_⟩
  rw [check, localOk]
  have decoded : decodeInputs crossed.callerTape = some (route, ⟨one, ⟨1, Bool.false⟩, 7⟩) :=
    SDKPairCallerReconstruction.decode_encode route ok _
  rw [decoded]
  have differentInputs : crossed.callerTape.privateValues ≠ crossed.preimage := by
    change [one, one, zero, scalar 7] ≠ [one, zero, one, scalar 7]
    decide
  simp [differentInputs]

private theorem tapes (accepted : check callerHash offerHash t = Bool.true) :
    t.callerTape = ⟨[SDKPairCallerImpact.high t.target, SDKPairCallerImpact.low t.target],
      t.preimage⟩ ∧ t.calleeTape = ⟨[t.supplied], [t.supplied, one]⟩ ∧ t.proposed = t.supplied := by
  obtain ⟨_, _, shape, _, _⟩ := reconstruct accepted
  rw [shape]
  exact ⟨rfl, rfl, rfl⟩

/-- Adding the opening to the expanded observation identifies the entire
frame, including both private tapes. The prior ledger and the oracles are
parameters outside the frame. -/
theorem full_iff (left : check callerHash offerHash t = Bool.true)
    (right : check otherHash otherOffer u = Bool.true) :
    t = u ↔ openedView t = openedView u ∧ t.opening = u.opening := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨opened, nonce⟩
    obtain ⟨publicEq, header⟩ := (opened_iff left right).mp opened
    obtain ⟨target, digest, supplied⟩ := (public_iff left right).mp publicEq
    obtain ⟨callerA, calleeA, writtenA⟩ := tapes left
    obtain ⟨callerB, calleeB, writtenB⟩ := tapes right
    have returned : t.returns = u.returns := congrArg (fun v => v.2.2) opened
    apply Frame.ext
    · rw [callerA, callerB, target, Frame.preimage, Frame.preimage, nonce, header, returned]
    · exact congrArg Prod.fst publicEq
    · exact target
    · exact nonce
    · rw [calleeA, calleeB, supplied]
    · exact header
    · exact returned
    · exact supplied
    · rw [writtenA, writtenB, supplied]
    · exact digest

/-- Even the two opened call arguments and the return do not in general
determine the opening. This witness uses a constant test oracle. -/
theorem opened_limit (route : List Nat) (ok : Address route) :
    let h : Hash := fun _ => one
    let a := emit route ⟨one, ⟨1, Bool.false⟩, 7⟩ one
    let b := emit route ⟨scalar 2, ⟨1, Bool.false⟩, 7⟩ one
    check h h a = Bool.true ∧ check h h b = Bool.true ∧
      openedView a = openedView b ∧ a.opening ≠ b.opening := by
  intro h a b
  refine ⟨complete h h route ok _ one rfl rfl, complete h h route ok _ one rfl rfl, rfl, ?_⟩
  change one ≠ scalar 2
  decide

end Noctium.SDKPairNativeJoin
