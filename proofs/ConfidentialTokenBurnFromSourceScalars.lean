import proofs.ConfidentialTokenBurnFromSourceReturns

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceScalars

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append)
open ConfidentialTokenMintCreditCompleteness (low)
open ConfidentialTokenMintNativeMeaning (ValidPoint)
open CompleteWitness (prepare Result)
open Randomizers (Params)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {a : Params} {out : Result}
open ConfidentialTokenMintBalanceConstruction
open ConfidentialTokenMintNativeMeaning (ValidDigest littleEndian)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open NativeDerivation (domain)

def hashExpr (label : String) : Expr .jubjubScalar :=
  .jubjubScalarFromNative (.bytesField
    (.persistentHashVector32 [.ref "$helper22", .bytes32Literal (domain label),
      .ref "$helper0", .ref "$helper1", .ref "$helper26"]) 1)

def steps : List Step := [
  ⟨"$helper27", .jubjubScalar, hashExpr "spend_escrow_spender"⟩,
  ⟨"$helper28", .jubjubScalar, hashExpr "spend_escrow_owner"⟩,
  ⟨"$helper29", .jubjubScalar, hashExpr "spend_owner_memo"⟩]

set_option maxRecDepth 8192 in
theorem shape : limitSteps.take 24 = limitSteps.take 21 ++ steps := by
  with_unfolding_all rfl

def seedBytes (a : Params) := a.input.randomness.toList.map UInt8.toNat

structure Inputs (env : EvalEnv) (a : Params) : Prop where
  seed : env.lookup "$helper22" = some (.bytes 32 (seedBytes a))
  owner : env.lookup "$helper0" = some (.bytes 32 a.owner)
  spender : env.lookup "$helper1" = some (.bytes 32 a.digests.caller)
  epoch : env.lookup "$helper26" = some (.bytes 32 (littleEndian a.req.val 32))

theorem evaluate_hash {label : String} {bs : List Nat}
    (modulus : ctx.modulus = Field.modulus) (inputs : Inputs env a)
    (seed : ValidDigest (seedBytes a)) (owner : ValidDigest a.owner)
    (caller : ValidDigest a.digests.caller) (epoch : ValidDigest (littleEndian a.req.val 32))
    (tag : ValidDigest (domain label))
    (hashed : ctx.persistentHash32 (Randomizers.message a label) = .ok bs) (valid : ValidDigest bs) :
    (hashExpr label).eval ctx env = .ok (maskScalar bs).val := by
  have bytes : (Expr.persistentHashVector32 [.ref "$helper22", .bytes32Literal (domain label),
      .ref "$helper0", .ref "$helper1", .ref "$helper26"]).eval ctx env = .ok bs := by
    have domainEval : (Expr.bytes32Literal (domain label)).eval ctx env = .ok (domain label) := by
      rw [Expr.eval.eq_12, valid_digest tag, ite_eq_left rfl]
      rfl
    simp only [Expr.eval.eq_44, List.length_cons, List.length_nil, show
      (decide (5 < 1) || decide (5 > 32)) = Bool.false by decide,
      Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil,
      eval_bytes_ref inputs.seed seed, eval_bytes_ref inputs.owner owner, domainEval,
      eval_bytes_ref inputs.spender caller, eval_bytes_ref inputs.epoch epoch,
      Bind.bind, Except.bind, Pure.pure, Except.pure,List.nil_append,List.append_assoc]
    exact hash_ok hashed valid
  obtain ⟨small,_,packed⟩ := ConfidentialTokenMintInputCompleteness.packed valid
  have lowBytes : bs.take 31 = littleEndian (low bs) 31 := by
    conv => lhs; rw [← packed]
    exact List.take_left' (by rfl)
  have fits : low bs < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_trans small (by decide)
  rw [hashExpr, Expr.eval.eq_24, Expr.eval.eq_7, bytes]
  simp only [Bind.bind, Except.bind, source_low31 _ (low bs) small lowBytes, ite_eq_left fits,
    Pure.pure, Except.pure]
  rfl

private theorem validEpoch (n : Nat) : ValidDigest (littleEndian n 32) := by
  have fact (k n : Nat) : (littleEndian n k).length = k ∧ ∀ b ∈ littleEndian n k, b < 256 := by
    induction k generalizing n with
    | zero => simp [littleEndian]
    | succ k ih =>
      obtain ⟨len,small⟩ := ih (n / 256)
      simp only [littleEndian,List.length_cons,len,List.forall_mem_cons]
      exact ⟨trivial,Nat.mod_lt _ (by decide),small⟩
  exact fact 32 n

private theorem validSeed (a : Params) : ValidDigest (seedBytes a) := by
  constructor
  · simp [seedBytes]
  · intro b mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact x.toFin.isLt

structure Scalars (e : EvalEnv) (h : Randomizers.Hashes) : Prop where
  spender : e.lookup "$helper27" = some (.jubjubScalar (maskScalar h.spender).val)
  owner : e.lookup "$helper28" = some (.jubjubScalar (maskScalar h.owner).val)
  memo : e.lookup "$helper29" = some (.jubjubScalar (maskScalar h.memo).val)

theorem derived {final : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    (owner : ValidDigest a.owner) (caller : ValidDigest a.digests.caller)
    (ok : prepare ctx a = some out) (inputs : Inputs env a)
    (run : extend ctx steps env = .ok final) : Scalars final out.hashes := by
  obtain ⟨resolved,valid,_⟩ := CompleteWitness.prepared ok
  obtain ⟨sp,ow,me⟩ := Randomizers.resolved resolved
  have derive {e : EvalEnv} {label : String} {bs : List Nat}
      (i : Inputs e a) (hash : ctx.persistentHash32 (Randomizers.message a label) = .ok bs)
      (v : ValidDigest bs) (tag : ValidDigest (domain label)) :=
    evaluate_hash modulus i (validSeed a) owner caller (validEpoch _) tag hash v
  unfold steps at run
  obtain ⟨s,hs,run⟩ := extendCons run
  rw [derive inputs sp valid.spender (CompleteWitness.digest_iff.mp (by decide))] at hs
  cases hs
  let e := ("$helper27", Value.jubjubScalar (maskScalar out.hashes.spender).val) :: env
  obtain ⟨o,ho,run⟩ := extendCons run
  change (hashExpr "spend_escrow_owner").eval ctx e = .ok o at ho
  rw [derive (e := e) ⟨inputs.seed,inputs.owner,inputs.spender,inputs.epoch⟩
    ow valid.owner (CompleteWitness.digest_iff.mp (by decide))] at ho
  cases ho
  let f := ("$helper28", Value.jubjubScalar (maskScalar out.hashes.owner).val) :: e
  obtain ⟨m,hm,run⟩ := extendCons run
  change (hashExpr "spend_owner_memo").eval ctx f = .ok m at hm
  rw [derive (e := f) ⟨inputs.seed,inputs.owner,inputs.spender,inputs.epoch⟩
    me valid.memo (CompleteWitness.digest_iff.mp (by decide))] at hm
  cases hm
  cases run
  exact ⟨rfl,rfl,rfl⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceScalars
