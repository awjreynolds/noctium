import proofs.SDKPairArgumentsElaboration
import proofs.SDKPairArgumentsReconstruction

/-! Reassemble a declared five-slot environment from the three independent
decoded input groups. A supplied frame is compared explicitly. Acceptance
does not establish who supplied the header or opened a commitment. -/
namespace Noctium.SDKPairArgumentsFrame

open Lean Verification NativeRelation SDKPairArgumentsImpact SDKPairArgumentsVerification
open SDKPairWitnessElaboration (frame)
open SDKPairArgumentsReconstruction (RawAccepted Encodes accepted_raw_iff free_arguments reconstruct)

/-- Exact lengths matter. The two arguments come from the header, never
from the provider reply, even when the two pairs have equal values. -/
def project (raw : InputStreams) (args : List Scalar) : Option EvalEnv :=
  match raw.publicValues, args, raw.privateValues with
  | [x], [a, b], [c, d] => some (frame (.uint 255 x.val) (.native a.val)
      (.native b.val) (.native c.val) (.native d.val))
  | _, _, _ => none

theorem project_encoded (r : Request) (raw : InputStreams) (args : List Scalar)
    (encoded : Encodes r raw args) : project raw args = some r.env := by
  obtain ⟨pub, header, priv⟩ := encoded
  unfold project
  rw [pub, (header_iff r args).mp header, priv]
  rcases r with ⟨x, ⟨y, f⟩, ⟨z, g⟩⟩
  cases f <;> cases g <;> with_unfolding_all rfl

/-- Compare the two actual entries at the same untyped inputs. The second
entry returns one additional amount and preserves the complete ledger. -/
theorem sibling_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (e a b c d : Value) (old : Fin 256) (after : LedgerState) (x : Fin 256) :
    SDKPairWitnessVerification.subject.entry.run ctx (frame e a b c d) (ledger old) =
      .ok (SDKPairWitnessVerification.result x, after) ↔
    subject.entry.run ctx (frame e a b c d) (ledger old) = .ok (result x, after) := by
  rw [SDKPairWitnessElaboration.run_iff ctx modulus,
    SDKPairArgumentsElaboration.run_iff ctx modulus]
  constructor
  · rintro ⟨r, same, valid, returned, written, unique⟩
    refine ⟨r, same, valid, same.symm ▸ argument_values r, ?_, written, unique⟩
    have equal : x = r.expected := by simpa [SDKPairWitnessVerification.result, Fin.ext_iff] using returned
    rw [equal]
  · rintro ⟨r, same, valid, _, returned, written, unique⟩
    refine ⟨r, same, valid, ?_, written, unique⟩
    have equal : x = r.expected := by
      simpa [result, SDKPairWitnessVerification.result, Fin.ext_iff] using returned
    rw [equal]

variable {plan call : Json} (matched : Matches plan)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true)

include matched checked

/-- Exact source preimage of the decoded call. No type or range premise on
the five values, and no header-alignment premise on an arbitrary caller. -/
theorem frame_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (hash : Hash) (old : Fin 256) (e a b c d : Value) (out : EvalEnv) (state : LedgerState) :
    subject.entry.run ctx (frame e a b c d) (ledger old) = .ok (out, state) ↔
      ∃ raw args returns, ∃ x : Fin 256,
        project raw args = some (frame e a b c d) ∧
        RawAccepted plan call hash (embed old) (embed x) (embed x) raw args returns
          (successor (embed x)) ∧
        out = result x ∧ state = ledger x ∧ ReturnMatches out returns := by
  constructor
  · intro ran
    obtain ⟨r, same, valid, _, rfl, rfl, _⟩ :=
      (SDKPairArgumentsElaboration.run_iff ctx modulus e a b c d old out state).mp ran
    let raw : InputStreams := ⟨[embed r.expected], privateFields r⟩
    refine ⟨raw, committedFields r, [embed r.expected], r.expected, ?_, ?_, rfl, rfl,
      (return_iff _ _).mpr rfl⟩
    · rw [same]
      exact project_encoded r raw _ ⟨rfl, (header_iff _ _).mpr rfl, rfl⟩
    · refine (accepted_raw_iff matched checked).mpr
        ⟨rfl, r.expected.isLt, ⟨_, _, r.request.amount.isLt, ?_, rfl⟩, ?_, rfl, rfl, rfl⟩
      · cases r.request.okay <;> decide
      · change privateFields r = _
        rw [privateFields, valid.1, valid.2]
        rfl
  · rintro ⟨raw, args, returns, x, projected, native, rfl, rfl, _⟩
    obtain ⟨r, encoded, _, ran, _, same, _⟩ := reconstruct matched checked ctx modulus old native
    have eq : x = r.expected := by simpa [embed, Fin.ext_iff] using same
    rw [project_encoded r raw args encoded] at projected
    rw [← Option.some.inj projected, eq]
    exact ran

/-- Changing just the request bit preserves native acceptance but changes
the projected source frame. The caller must authenticate its request. -/
theorem crossed_header (hash : Hash) (prior supplied proposed : Scalar)
    (raw : InputStreams) (args returns : List Scalar) (after : NativeState.Machine)
    (native : RawAccepted plan call hash prior supplied proposed raw args returns after)
    (amount : Fin 256) :
    RawAccepted plan call hash prior supplied proposed raw [embed amount, zero] returns after ∧
    RawAccepted plan call hash prior supplied proposed raw [embed amount, one] returns after ∧
    project raw [embed amount, zero] ≠ project raw [embed amount, one] := by
  refine ⟨free_arguments matched checked native amount Bool.false,
    free_arguments matched checked native amount Bool.true, ?_⟩
  obtain ⟨pub, _, _, priv, _⟩ := (accepted_raw_iff matched checked).mp native
  unfold project
  rw [pub, priv]
  intro same
  have h := congrArg (fun env => env.map (fun xs => xs.lookup "request.okay")) same
  change some (some (Value.native 0)) = some (some (Value.native 1)) at h
  contradiction

/-- The request bit, unlike the answer bit, need not be true. The changed
headers explain two distinct successful source inputs with identical outputs
and writes. This does not identify which request an external caller intended. -/
theorem crossed_source (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (hash : Hash) (old : Fin 256) (supplied proposed : Scalar)
    (raw : InputStreams) (args returns : List Scalar) (after : NativeState.Machine)
    (native : RawAccepted plan call hash (embed old) supplied proposed raw args returns after)
    (amount : Fin 256) :
    ∃ left right x, left ≠ right ∧ supplied = embed x ∧
      project raw [embed amount, zero] = some left ∧
      project raw [embed amount, one] = some right ∧
      subject.entry.run ctx left (ledger old) = .ok (result x, ledger x) ∧
      subject.entry.run ctx right (ledger old) = .ok (result x, ledger x) ∧
      ReturnMatches (result x) returns ∧ after = successor (embed x) := by
  obtain ⟨lo, hi, distinct⟩ := crossed_header matched checked hash _ _ _ _ _ _ _ native amount
  obtain ⟨l, le, _, lr, ret, lx, _, final, _⟩ := reconstruct matched checked ctx modulus old lo
  obtain ⟨r, re, _, rr, _, rx, _⟩ := reconstruct matched checked ctx modulus old hi
  have lp := project_encoded l _ _ le
  have rp := project_encoded r _ _ re
  have equal : r.expected = l.expected := by
    simpa [embed, Fin.ext_iff] using rx.symm.trans lx
  rw [equal] at rr
  refine ⟨l.env, r.env, l.expected, ?_, lx, lp, rp, lr, rr, ret, final⟩
  intro same
  exact distinct (lp.trans ((congrArg some same).trans rp.symm))

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``SDKPairWitnessElaboration.run_iff, ``SDKPairArgumentsElaboration.run_iff,
      ``SDKPairArgumentsElaboration.rejection_iff, ``project_encoded, ``sibling_iff,
      ``frame_iff, ``crossed_header, ``crossed_source] do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← Lean.collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    rows := rows.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress

end Noctium.SDKPairArgumentsFrame
