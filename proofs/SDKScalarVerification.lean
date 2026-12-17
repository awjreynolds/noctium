import proofs.SDKScalarPolicy
import proofs.SDKScalarSource

namespace Noctium.SDKScalarVerification

open Verification

theorem accepted (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    subject.entry.run ctx r.env (ledger old) = .ok (out, after) ↔
      r.valid ∧ out = [("result", .uint 255 r.expected.val)] ∧ after = ledger r.expected := by
  have byte (n : Fin 256) : n.val ≤ 255 := Nat.le_of_lt_succ n.isLt
  have h := SDKScalarSource.claim_run_iff ctx modulus r.expected.val r.seed.val old.val
    r.staged.val r.firstRead.val r.firstLookup.val r.secondRead.val r.secondLookup.val
    (byte r.expected) (byte r.seed) (byte old) (byte r.staged) (byte r.firstRead) (byte r.firstLookup)
    (byte r.secondRead) (byte r.secondLookup) out after
  simp only [Request.valid, Fin.ext_iff, Fin.val_one]
  exact h

private theorem publicInputs (r : Request) :
    subject.publicInputs r.env = [("expected", some (.uint 255 r.expected.val))] := by rfl

theorem functional : FunctionalObligation policy := by
  change Correctness subject
  constructor
  · intro before h
    exact ⟨0, h⟩
  · intro ctx env before out after inv pre success
    obtain ⟨old, rfl⟩ := (show invariant before from inv)
    obtain ⟨modulus, r, rfl⟩ := (show precondition ctx env (ledger old) from pre)
    obtain ⟨valid, returned, written⟩ := (accepted ctx modulus r old out after).mp success
    exact ⟨⟨r, rfl, valid, returned, written⟩, r.expected, written⟩
  · intro ctx env before inv pre active
    obtain ⟨old, rfl⟩ := (show invariant before from inv)
    obtain ⟨r, rfl, valid⟩ := (show enabled ctx env (ledger old) from active)
    exact ⟨_, _, (accepted ctx pre.1 r old _ _).mpr ⟨valid, rfl, rfl⟩⟩
  · let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
    let r : Request := ⟨14, 3, 1, 1, 14, 1, 14⟩
    exact ⟨ctx, r.env, ledger 0, rfl, ⟨rfl, r, rfl⟩, r, rfl, by unfold Request.valid; decide⟩

theorem privacy : PrivacyObligation policy := by
  intro left right admissibleL admissibleR equal _ covered
  rcases left with ⟨ctx, envL, before⟩
  rcases right with ⟨ctxR, envR, beforeR⟩
  change ctx = ctxR ∧ before = beforeR ∧
    subject.publicInputs envL = subject.publicInputs envR at equal
  obtain ⟨rfl, rfl, publicEq⟩ := equal
  change invariant before ∧ precondition ctx envL before at admissibleL
  change invariant before ∧ precondition ctx envR before at admissibleR
  obtain ⟨⟨old, rfl⟩, modulus, l, rfl⟩ := admissibleL
  obtain ⟨_, _, r, rfl⟩ := admissibleR
  have same : l.expected = r.expected := by
    simpa [publicInputs, Fin.ext_iff] using publicEq
  simp only [policy, ObservationScope.covers, Subject.execute] at covered
  obtain ⟨⟨outL, afterL, runL⟩, ⟨outR, afterR, runR⟩⟩ := covered
  obtain ⟨_, rfl, rfl⟩ := (accepted ctx modulus l old outL afterL).mp runL
  obtain ⟨_, rfl, rfl⟩ := (accepted ctx modulus r old outR afterR).mp runR
  change subject.entry.run ctx l.env (ledger old) = subject.entry.run ctx r.env (ledger old)
  rw [runL, runR, same]

#noctium_register_functional functional for policy
#noctium_register_privacy privacy for policy

end Noctium.SDKScalarVerification
