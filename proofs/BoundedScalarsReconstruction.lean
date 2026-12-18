import proofs.BoundedScalarsOperation

/-! Recover a registered BoundedScalars.apply invocation from arbitrary native
field streams. The prior cell is the observed read. Authenticating the ledger
and parsing host bytes are separate obligations. -/
namespace Noctium.BoundedScalarsReconstruction

open Verification NativeRelation BoundedScalarsVerification
open BoundedScalarsOperation (certifiedBytes)
open BoundedScalarsRelation (program streams)

/-- The actual frontend declaration fixes the input names, order and widths.
The second public field comes from the read, outside the argument list. -/
theorem source_layout :
    policy.subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("expected", .uint 510, .«public»), ("left", .uint 255, .«private»),
       ("right", .uint 255, .«private»)] ∧
    policy.subject.entry.effects = applyEffects := ⟨rfl, apply_effects_shape⟩

def invocation (input : Inputs) (prior : Nat) : Invocation :=
  ⟨context, inputEnvironment input, state prior⟩

structure Encodes (raw : InputStreams) (input : Inputs) (prior : Nat) : Prop where
  fields : raw = streams input.expected input.left input.right prior
  expected : input.expected ≤ 510
  left : input.left ≤ 255
  right : input.right ≤ 255
  old : prior ≤ 510

/-- The two public Popeq observations and the ordered private tape must be
consumed exactly. The prior read is distinct from the source arguments. -/
def unpack (raw : InputStreams) : Option (Inputs × Nat) :=
  match raw.publicValues, raw.privateValues with
  | [x, old], [l, r] =>
    if x.val ≤ 510 ∧ l.val ≤ 255 ∧ r.val ≤ 255 ∧ old.val ≤ 510 then
      some (⟨x.val, l.val, r.val⟩, old.val)
    else none
  | _, _ => none

private theorem field_roundtrip (x : Scalar) : scalar x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem bounded_val {n : Nat} (h : n ≤ 510) : (scalar n).val = n :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide : 510 < Field.modulus))

theorem unpack_iff {raw : InputStreams} {input : Inputs} {prior : Nat} :
    unpack raw = some (input, prior) ↔ Encodes raw input prior := by
  constructor
  · intro parsed
    obtain ⟨xs, ys⟩ := raw
    simp only [unpack] at parsed
    split at parsed
    · split at parsed
      · rename_i bound
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj parsed).symm
        exact ⟨by simp [streams, field_roundtrip], bound.1, bound.2.1, bound.2.2.1, bound.2.2.2⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl, he, hl, hr, ht⟩
    simp [unpack, streams, bounded_val he, bounded_val ht,
      bounded_val (n := input.left) (by omega), bounded_val (n := input.right) (by omega), he, hl, hr, ht]

theorem unique {raw : InputStreams} {a b : Inputs} {s t : Nat}
    (first : Encodes raw a s) (second : Encodes raw b t) : a = b ∧ s = t :=
  Prod.mk.inj (Option.some.inj ((unpack_iff.mpr first).symm.trans (unpack_iff.mpr second)))

private theorem bounded_public {x out : Scalar} (width : x.val < 2 ^ 9)
    (lt : x.val < 2 ^ 9 → (scalar 511).val < 2 ^ 9 →
      out = bit (decide (x.val < (scalar 511).val)))
    (asserted : out ≠ zero) : x.val ≤ 510 := by
  have h := lt width (by decide)
  change out = bit (decide (x.val < 511)) at h
  by_cases good : x.val < 511
  · exact Nat.le_of_lt_succ good
  · simp [h, good, bit] at asserted

/-- Obtain both less-than premises from the circuit's own width checks and the
constant's width. Input lengths and field values come from the assignment. -/
theorem recover {hash : Hash} {raw : InputStreams} {w : Assignment} {groups : List (List Scalar)}
    (sat : CircuitSatisfies hash program raw w groups) :
    ∃ input prior, Encodes raw input prior := by
  have row (n : Nat) (h : n < program.instructions.length) :=
    sat.instructions _ (List.getElem_mem (l := program.instructions) (n := n) h)
  have he := bounded_public (x := w "%input_expected") (out := w "%v0")
    (row 1 (by decide)) (row 2 (by decide)) (row 3 (by decide))
  have ht := bounded_public (x := w "%input_old") (out := w "%v7")
    (row 21 (by decide)) (row 22 (by decide)) (row 23 (by decide))
  have hl : (w "%input_left").val < 256 := row 5 (by decide)
  have hr : (w "%input_right").val < 256 := row 7 (by decide)
  refine ⟨⟨_, _, _⟩, _, ?_, he, Nat.le_of_lt_succ hl, Nat.le_of_lt_succ hr, ht⟩
  have pub : [w "%input_expected", w "%input_old"] = raw.publicValues := sat.publicInputs
  have priv : [w "%input_left", w "%input_right"] = raw.privateValues := sat.privateInputs
  cases raw
  simp only at pub priv
  simp [streams, field_roundtrip, ← pub, ← priv]

variable {plan call : ArtifactBytes.Bytes} {hash : Hash} {raw : InputStreams}
  {decoded : NativeRelationJson.ScalarCall} {w : Assignment} {groups : List (List Scalar)}

/-- The byte certificate selects the production call. No source invocation,
input shape, numeric bound, or successful source execution is supplied. -/
theorem reconstruct (checked : certifiedBytes plan call)
    (parsed : BoundedScalarsOperation.decode call = .ok decoded)
    (sat : CircuitSatisfies hash decoded.body raw w groups) :
    ∃ input prior, Encodes raw input prior ∧
      (∀ other old, Encodes raw other old → other = input ∧ old = prior) ∧
      policy.subject.admissible (invocation input prior) ∧
      input.expected = input.left + input.right ∧ prior = 0 ∧
      policy.subject.execute (invocation input prior) =
        .ok ([("result", .uint 510 input.expected)], state input.expected) ∧
      decoded.arguments = [] ∧ decoded.body.returns w = [] ∧
      BoundedScalarsOperation.Execution plan input prior groups := by
  have target : decoded = ⟨[], program⟩ :=
    Except.ok.inj (parsed.symm.trans (BoundedScalarsIdentity.check_sound checked).decoded)
  have native : CircuitSatisfies hash program raw w groups := by
    rw [target] at sat
    exact sat
  obtain ⟨input, prior, encoded⟩ := recover native
  rw [encoded.fields] at sat
  obtain ⟨sum, zero, ran, _, args, returns, execution⟩ :=
    BoundedScalarsOperation.soundness plan call checked hash input prior
      encoded.expected encoded.left encoded.right encoded.old decoded parsed w groups sat
  exact ⟨input, prior, encoded, fun _ _ other => unique other encoded,
    ⟨⟨prior, encoded.old, rfl⟩, rfl, input, rfl, encoded.expected, encoded.left, encoded.right⟩,
    sum, zero, ran, args, returns, execution⟩

/-- Decide whether there exists any satisfying assignment for these field
streams. This does not verify a supplied proof or a ledger snapshot. -/
def checkInputs (raw : InputStreams) : _root_.Bool :=
  match unpack raw with
  | some (input, prior) => decide (input.expected = input.left + input.right ∧ prior = 0)
  | none => Bool.false

theorem checkInputs_iff (checked : certifiedBytes plan call) (hash : Hash) (raw : InputStreams) :
    checkInputs raw = Bool.true ↔
      ∃ target assignment transcript,
        BoundedScalarsOperation.decode call = .ok target ∧
        CircuitSatisfies hash target.body raw assignment transcript := by
  constructor
  · intro accepted
    unfold checkInputs at accepted
    split at accepted
    · rename_i input prior parsed
      have encoded := unpack_iff.mp parsed
      obtain ⟨sum, zero⟩ := of_decide_eq_true accepted
      obtain ⟨assignment, sat⟩ := BoundedScalarsRelation.completeness hash
        input.expected input.left input.right prior encoded.expected encoded.left
        encoded.right encoded.old sum zero
      rw [encoded.fields]
      exact ⟨⟨[], program⟩, assignment, _, (BoundedScalarsIdentity.check_sound checked).decoded, sat⟩
    · contradiction
  · rintro ⟨target, assignment, transcript, parsed, sat⟩
    obtain ⟨input, prior, encoded, _, _, sum, zero, _⟩ := reconstruct checked parsed sat
    simp [checkInputs, unpack_iff.mpr encoded, sum, zero]

end Noctium.BoundedScalarsReconstruction
