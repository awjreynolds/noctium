import proofs.ConfidentialTokenBurnDebit
import proofs.ConfidentialTokenBurnFromIdentity

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceGuards

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation TransferTrace

open ConfidentialTokenBurnFrom (bytes_read)
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open ConfidentialTokenMintInputCompleteness (packed chunks)

private def caller : Expr .bool :=
  .select
    (.eq (.bytesField (.ref "$helper0" : Expr (.bytes 32)) 0)
      (.bytesField (.ref "$helper17" : Expr (.bytes 32)) 0))
    (.eq (.bytesField (.ref "$helper0" : Expr (.bytes 32)) 1)
      (.bytesField (.ref "$helper17" : Expr (.bytes 32)) 1))
    (.bool Bool.false)

private def keyIdentity : Expr .bool :=
  .eq (.ref "$helper19" : Expr .jubjubPoint) (.ref "$helper16")

private def maskZero : Expr .bool :=
  .eq (.jubjubScalarToNative (.ref "$helper26")) (.native 0)

private def asserts (x : Expr .bool) := wrapTrace debitSteps (.eq x (.bool Bool.true))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem shape : burnEntry.circuit.constraints =
    .letE "$helper0" (.ref "accountId" : Expr (.bytes 32)) (asserts caller) ::
      asserts (.eq keyIdentity (.bool Bool.false)) ::
      asserts (.eq maskZero (.bool Bool.false)) :: burnEntry.circuit.constraints.drop 3 := by
  with_unfolding_all rfl

variable {ctx : EvalContext} {env values base : EvalEnv}

private theorem reject {test : Expr .bool}
    (checked : (asserts (.eq test (.bool Bool.false))).eval ctx env = .ok Bool.true)
    (steps : extend ctx debitSteps env = .ok base) :
    test.eval ctx base = .ok Bool.false := by
  unfold asserts at checked
  rw [eval_wrap, steps] at checked
  have eq := bool_eq_true (ctx := ctx) (env := base)
    (left := .eq test (.bool Bool.false)) checked
  rw [Expr.eval] at eq
  obtain ⟨b, run, eq⟩ := bind_ok eq
  obtain ⟨c, constant, eq⟩ := bind_ok eq
  rw [Expr.eval] at constant
  cases constant
  change (Except.ok (b == Bool.false) : Except String _root_.Bool) = .ok Bool.true at eq
  exact (beq_iff_eq.mp (Except.ok.inj eq)) ▸ run

theorem nonzero {identity key : Nat × Nat} {mask : Nat}
    (circuit : burnEntry.circuit.run ctx env = .ok values)
    (steps : extend ctx debitSteps env = .ok base)
    (identityAt : base.lookup "$helper16" = some (.jubjubPoint identity.1 identity.2))
    (keyAt : base.lookup "$helper19" = some (.jubjubPoint key.1 key.2))
    (maskAt : base.lookup "$helper26" = some (.jubjubScalar mask)) :
    key ≠ identity ∧ mask ≠ 0 := by
  have checks := constraints_run circuit
  rw [shape] at checks
  obtain ⟨keyCheck, rest⟩ := constraint_cons (constraint_cons checks).2
  have keyFalse := reject keyCheck steps
  have maskFalse := reject (constraint_cons rest).1 steps
  constructor
  · unfold keyIdentity at keyFalse
    rw [Expr.eval] at keyFalse
    obtain ⟨p, a, run⟩ := bind_ok keyFalse
    obtain ⟨q, b, run⟩ := bind_ok run
    change (Except.ok (p == q) : Except String _root_.Bool) = .ok Bool.false at run
    rw [refPoint (q := key) a keyAt, refPoint (q := identity) b identityAt] at run
    intro same
    simp [same] at run
  · unfold maskZero at maskFalse
    rw [Expr.eval] at maskFalse
    obtain ⟨n, readN, run⟩ := bind_ok maskFalse
    obtain ⟨z, readZ, run⟩ := bind_ok run
    rw [Expr.eval.eq_25] at readN
    rw [Expr.eval.eq_1] at readZ
    obtain ⟨scalar, raw, fit⟩ := bind_ok readN
    rw [refScalar raw maskAt] at fit
    intro same
    subst mask
    split at fit <;> cases fit
    split at readZ <;> cases readZ
    all_goals change (Except.ok Bool.true : Except String _root_.Bool) = .ok Bool.false at run
    all_goals cases run

private def field (name : String) (index : Nat) : Expr .native :=
  .bytesField (.ref name : Expr (.bytes 32)) index

private theorem field_read {name : String} {index x : Nat} {bs : List Nat}
    (found : base.lookup name = some (.bytes 32 bs))
    (run : (field name index).eval ctx base = .ok x) :
    x = (mint_semantics_helper% bytesFieldChunk) 32 index bs := by
  unfold field at run
  rw [Expr.eval] at run
  obtain ⟨v, fetched, run⟩ := bind_ok run
  have same := (Value.bytes.inj (Option.some.inj ((bytes_read fetched).1.symm.trans found))).2
  subst v
  dsimp only at run
  split at run <;> cases run
  rfl

private theorem equal_chunk {index : Nat} {left right : List Nat}
    (l : base.lookup "$helper0" = some (.bytes 32 left))
    (r : base.lookup "$helper17" = some (.bytes 32 right))
    (run : (Expr.eq (field "$helper0" index) (field "$helper17" index)).eval ctx base =
      .ok Bool.true) :
    (mint_semantics_helper% bytesFieldChunk) 32 index left =
      (mint_semantics_helper% bytesFieldChunk) 32 index right := by
  rw [Expr.eval] at run
  obtain ⟨a, ha, run⟩ := bind_ok run
  obtain ⟨b, hb, run⟩ := bind_ok run
  change (.ok (a == b) : Except String _root_.Bool) = .ok Bool.true at run
  rw [← field_read l ha, ← field_read r hb]
  exact beq_iff_eq.mp (Except.ok.inj run)

private theorem equal_bytes {left right : List Nat} (vl : ValidDigest left) (vr : ValidDigest right)
    (l : base.lookup "$helper0" = some (.bytes 32 left))
    (r : base.lookup "$helper17" = some (.bytes 32 right))
    (test : caller.eval ctx base = .ok Bool.true) : left = right := by
  unfold caller at test
  rw [Expr.eval] at test
  obtain ⟨hi, high, test⟩ := bind_ok test
  obtain ⟨lo, low, test⟩ := bind_ok test
  obtain ⟨no, disabled, test⟩ := bind_ok test
  rw [Expr.eval] at disabled
  cases disabled
  change (.ok (if hi then lo else Bool.false) : Except String _root_.Bool) =
    .ok Bool.true at test
  have both := Except.ok.inj test
  cases hi <;> cases lo <;> simp at both
  have first := equal_chunk (index := 0) l r high
  have second := equal_chunk (index := 1) l r low
  rw [(chunks vl).1, (chunks vr).1] at first
  rw [(chunks vl).2, (chunks vr).2] at second
  exact (packed vl).2.2.symm.trans (by rw [first, second]; exact (packed vr).2.2)

private theorem hash_result {secret digest : List Nat}
    (found : base.lookup "$helper7" = some (.bytes 32 secret))
    (run : (Expr.persistentHash32 (.ref "$helper7")).eval ctx base = .ok digest) :
    ctx.persistentHash32 secret = .ok digest ∧ ValidDigest digest := by
  rw [Expr.eval] at run
  obtain ⟨preimage, hp, oracle⟩ := bind_ok run
  have preimageEq := (Value.bytes.inj (Option.some.inj
    ((bytes_read hp).1.symm.trans found))).2
  subst preimage
  change (do
    let result ← ctx.persistentHash32 secret
    if result.length != 32 || !result.all (· ≤ 255) then
      throw "persistent-hash oracle returned a malformed Bytes32 digest"
    pure result) = (Except.ok digest : Except String _) at oracle
  obtain ⟨answer, hashed, accepted⟩ := bind_ok oracle
  dsimp only at accepted
  split at accepted <;> cases accepted
  next good =>
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at good
    exact ⟨hashed, good.1, fun b mem =>
      Nat.lt_succ_of_le (of_decide_eq_true (List.all_eq_true.mp good.2 b mem))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The first constraint binds the supplied account to the hash of the
wallet identity through both field chunks of the canonical 32-byte value. -/
theorem account {secret derived : List Nat}
    (circuit : burnEntry.circuit.run ctx env = .ok values)
    (identityInput : env.lookup "$helper6" = some (.bytes 32 secret))
    (hashed : ctx.persistentHash32 secret = .ok derived) :
    env.lookup "accountId" = some (.bytes 32 derived) := by
  have checks := constraints_run circuit
  rw [shape] at checks
  have first := (constraint_cons checks).1
  rw [Expr.eval.eq_73] at first
  obtain ⟨supplied, suppliedAt, first⟩ := bind_ok first
  obtain ⟨address, valid⟩ := bytes_read suppliedAt
  unfold asserts at first
  rw [eval_wrap] at first
  obtain ⟨result, steps, test⟩ := bind_ok first
  have callerOk := bool_eq_true test
  unfold debitSteps at steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨input, copied, steps⟩ := extendCons steps
  have inputAt : env.lookup "$helper6" = some (.bytes 32 input) := by
    simpa [List.lookup_cons, Value.pack] using (bytes_read copied).1
  have same := (Value.bytes.inj (Option.some.inj (inputAt.symm.trans identityInput))).2
  subst input
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨_, _, steps⟩ := extendCons steps
  obtain ⟨digest, h, steps⟩ := extendCons steps
  obtain ⟨raw, validOutput⟩ := hash_result (secret := secret) rfl h
  have eq := Except.ok.inj (raw.symm.trans hashed)
  subst digest
  repeat' obtain ⟨_, _, steps⟩ := extendCons steps
  rw [extend] at steps
  cases steps
  have sameAddress := equal_bytes valid validOutput rfl rfl callerOk
  exact sameAddress ▸ address

end OpenZeppelinPort.ConfidentialTokenBurn.SourceGuards
