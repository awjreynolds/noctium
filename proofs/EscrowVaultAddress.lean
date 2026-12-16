import proofs.EscrowVaultOperation
import Noctium.Backend.NativeMeaning
import proofs.EligibilityEscrowAuthenticated

namespace Noctium.EscrowVaultAddress

open Verification NativeRelation NativeState
open Backend.Native (littleEndian)
open EscrowVaultSelector (unpack)
open EscrowVaultOperation (Accepted)

structure Address where
  bytes : List Nat
  size : bytes.length = 32
  bounded : ∀ b ∈ bytes, b < 256

def high (addr : Address) := scalar (addr.bytes[31]'(by rw [addr.size]; decide))
def low (addr : Address) := scalar (littleEndian (addr.bytes.take 31))

def decode (hi lo : Scalar) := unpack lo.val 31 ++ [hi.val]

private theorem pack_bound (bs : List Nat) (ok : ∀ b ∈ bs, b < 256) :
    littleEndian bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [List.forall_mem_cons] at ok
    have smaller := ih ok.2
    rw [littleEndian, List.length_cons, Nat.pow_succ]
    omega

private theorem unpack_pack (bs : List Nat) (ok : ∀ b ∈ bs, b < 256) :
    unpack (littleEndian bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.forall_mem_cons] at ok
    simp only [littleEndian, List.length_cons, unpack, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ok.1, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
      Nat.div_eq_of_lt ok.1, Nat.zero_add, ih ok.2]

theorem encoding (addr : Address) :
    (high addr).val < 2^8 ∧ (low addr).val < 2^248 ∧
    decode (high addr) (low addr) = addr.bytes := by
  have h : addr.bytes[31]'(by rw [addr.size]; decide) < 256 :=
    addr.bounded _ (List.getElem_mem _)
  have ok : ∀ b ∈ addr.bytes.take 31, b < 256 :=
    fun b hb => addr.bounded b (List.mem_of_mem_take hb)
  have len : (addr.bytes.take 31).length = 31 := by simp [addr.size]
  have l := pack_bound _ ok
  rw [len] at l
  have hi := scalar_no_wrap _ (Nat.lt_trans h (by decide : 256 < Field.modulus))
  have lo := scalar_no_wrap _ (Nat.lt_trans l (by decide : 256^31 < Field.modulus))
  unfold decode high low
  rw [hi, lo]
  refine ⟨h, l, ?_⟩
  have round := unpack_pack _ ok
  rw [len] at round
  rw [round, ← List.take_succ_eq_append_getElem]
  exact List.take_of_length_le (by rw [addr.size]; decide)

theorem unique (a b : Address) (hi : high a = high b) (lo : low a = low b) :
    a.bytes = b.bytes := by
  rw [← (encoding a).2.2, hi, lo, (encoding b).2.2]

open EligibilityEscrowCompositionProof EligibilityEscrowAuthenticated

theorem source_claim (ctx : EvalContext) (addr : Address)
    (opening beneficiary tag digest : Scalar)
    (modulus : ctx.modulus = Field.modulus)
    (hashed : ctx.transientHash [opening.val, beneficiary.val, tag.val] = .ok digest.val) :
    evaluateClaim ctx (vaultRequest addr.bytes opening.val beneficiary.val tag.val) =
      .ok ⟨addr.bytes, selector, digest.val⟩ := by
  have bytes : addr.bytes.all (· ≤ 255) = Bool.true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact fun b hb => Nat.le_of_lt_succ (addr.bounded b hb)
  simp! [evaluateClaim, claimEffect, vault, EscrowVault, vaultRequest,
    Expr.eval, canonical_eq, addr.size, bytes, modulus, hashed,
    Nat.not_le.mpr opening.isLt, Nat.not_le.mpr beneficiary.isLt,
    Nat.not_le.mpr tag.isLt, Nat.not_le.mpr digest.isLt,
    show ¬ Types.maxCryptoOperands < 3 by decide]
  simp [Bind.bind, Except.bind, Functor.map, Except.pure, Pure.pure,
    Nat.not_le.mpr digest.isLt]
  rfl

def observedClaim (addr : Address) (sel digest : Scalar) : Claim :=
  ⟨decode (high addr) (low addr), unpack sel.val 31 ++ [45], digest.val⟩

theorem changed_registry_rejected (ctx : EvalContext) (addr : Address)
    (opening beneficiary tag : Nat) (sel digest : Scalar) (child : Child)
    (different : child.target ≠ addr.bytes) :
    admitted ctx opening beneficiary tag (observedClaim addr sel digest) child = Bool.false := by
  cases accepted : admitted ctx opening beneficiary tag (observedClaim addr sel digest) child with
  | «false» => rfl
  | «true» =>
    have same := ((admitted_iff _ _ _ _ _ _).mp accepted).1
    exact (different (same.symm.trans (encoding addr).2.2)).elim

/-- Connect the entering source registry cell and evaluated claim to the
public claim of any accepted payout, for the same transient hash observation. -/
theorem claim_preserved {plan call : ArtifactBytes.Bytes}
    (cert : EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan plan call = Bool.true)
    (ctx : EvalContext) (h : Hash) (addr : Address) (opening beneficiary tag : Scalar)
    (frame : Slot) (locked credited payee sel digest funded previous recipient : Scalar)
    (after : Machine) (modulus : ctx.modulus = Field.modulus)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (hashed : ctx.transientHash [opening.val, beneficiary.val, tag.val] =
      .ok (h [opening, beneficiary, tag]).val)
    (accepted : Accepted plan h opening beneficiary tag frame (high addr) (low addr)
      locked credited payee sel digest funded previous recipient after) :
    runEffectsWithEnv ctx (vault.effects.take 1) (vaultInputsFor opening.val beneficiary.val tag.val)
      (vaultStateFor addr.bytes locked.val) =
      .ok (vaultRequest addr.bytes opening.val beneficiary.val tag.val,
        vaultStateFor addr.bytes locked.val) ∧
    evaluateClaim ctx (vaultRequest addr.bytes opening.val beneficiary.val tag.val) =
      .ok (observedClaim addr sel digest) ∧
    admitted ctx opening.val beneficiary.val tag.val (observedClaim addr sel digest)
      (childFromCall addr.bytes beneficiary.val tag.val digest.val) = Bool.true := by
  obtain ⟨_, selEq, digEq, _⟩ :=
    (EscrowVaultOperation.preservation cert h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp accepted
  subst sel digest
  have bytes : addr.bytes.all (· ≤ 255) = Bool.true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact fun b hb => Nat.le_of_lt_succ (addr.bounded b hb)
  refine ⟨?_, ?_, ?_⟩
  · have first : vault.effects.take 1 = [.readCell "registry" "target" (.bytes 32)] := by
      with_unfolding_all rfl
    rw [first, Verification.SourceEffects.runEffectsWithEnv_cons_unpaged ctx legacy v2]
    simp [runEffectWithEnv, vaultRequest, vaultInputsFor, vaultStateFor, Value.as,
      Value.pack, canonical_eq, List.lookup_cons, addr.size, bytes]
    rfl
  · rw [source_claim ctx addr opening beneficiary tag _ modulus hashed]
    unfold observedClaim
    rw [(encoding addr).2.2, EscrowVaultSelector.exact_selector, selector_exact]
  · rw [admitted_iff]
    simp only [matchesSource, observedClaim, childFromCall, (encoding addr).2.2,
      EscrowVaultSelector.exact_selector, hashed, and_self]

end Noctium.EscrowVaultAddress
