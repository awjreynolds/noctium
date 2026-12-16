import proofs.ConfidentialTokenBurnSourceHashes
import proofs.ConfidentialTokenBurnSourcePoints
import proofs.ConfidentialTokenBurnSourceGuards
import proofs.ConfidentialTokenBurnSourceCalls
import proofs.ConfidentialTokenBurnPrepare

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceTrace

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintNativeMeaning (ValidPoint)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open PrivateTape (Inputs)
open CurveWitness (Curve Point)
open ConfidentialTokenBurnFrom (bytes_read)

structure Bound (env : EvalEnv) (i : Inputs) : Prop where
  value : env.lookup "value" = some (.uint uint128Max i.amount.val)
  owner : env.lookup "$helper6" = some (.bytes 32 (i.identity.toList.map UInt8.toNat))
  opening : env.lookup "$helper8" = some (.bytes 32 (i.opening.toList.map UInt8.toNat))
  seed : env.lookup "$helper10" = some (.bytes 32 (i.randomness.toList.map UInt8.toNat))
  balance : env.lookup "$helper14" = some (.uint (2^248-1) i.balance.val)

/-- The key and both entering points come from successful source evaluation.
The two opening equations use the exact points returned by the curve oracle. -/
structure Evidence (ctx : EvalContext) (env base : EvalEnv) (i : Inputs)
    (v : Reads.Values) (res : Prepare.Result) : Prop where
  account : env.lookup "accountId" = some (.bytes 32 res.address)
  x1 : env.lookup "balanceC1X" = some (.native v.a.val)
  y1 : env.lookup "balanceC1Y" = some (.native v.b.val)
  x2 : env.lookup "balanceC2X" = some (.native v.c.val)
  y2 : env.lookup "balanceC2Y" = some (.native v.d.val)
  keyAt : base.lookup "$helper19" = some (.jubjubPoint v.kx.val v.ky.val)
  firstAt : base.lookup "$helper27" = some (.jubjubPoint res.curve.first.1 res.curve.first.2)
  secondAt : base.lookup "$helper28" = some (.jubjubPoint res.curve.second.1 res.curve.second.2)
  funds : i.amount.val ≤ i.balance.val
  caller : CallerWitness.Ready ctx i res.address
  hashes : DigestWitness.Ready ctx i res.hashes
  guards : GuardWitness.Ready ctx (maskScalar res.hashes.secret) (maskScalar res.hashes.seed)
    (CurveWitness.key v)
  curve : CurveWitness.Ready ctx i v (maskScalar res.hashes.secret) (maskScalar res.hashes.seed)
    res.curve

variable {ctx : EvalContext} {env values base : EvalEnv} {i : Inputs}
  {v : Reads.Values} {res : Prepare.Result}

theorem resolved (h : Evidence ctx env base i v res) :
    Prepare.prepare ctx i v = some res := by
  have caller := Prepare.digest_iff.mpr ⟨h.caller.identityHash, h.caller.validAddress⟩
  have secret := Prepare.digest_iff.mpr ⟨h.hashes.secretHash, h.hashes.validSecret⟩
  have seed := Prepare.digest_iff.mpr ⟨h.hashes.seedHash, h.hashes.validSeed⟩
  have curve := PrepareCurve.prepare_iff.mpr ⟨h.guards, h.curve⟩
  simp only [Prepare.prepare, caller, secret, seed, curve, bind, Option.bind, pure]

private theorem literal {n x : Nat} (h : (Expr.native n).eval ctx env = .ok x) : x = n := by
  rw [Expr.eval] at h
  split at h <;> cases h
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem extract (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (bound : Bound env i)
    (circuit : burnEntry.circuit.run ctx env = .ok values) :
    ∃ base v res, extend ctx debitSteps env = .ok base ∧ Evidence ctx env base i v res := by
  have both := constraints_drop _ 3 (constraints_run circuit)
  rw [debit_constraints] at both
  obtain ⟨before, rest⟩ := constraint_cons both
  have after := (constraint_cons rest).1
  rw [eval_wrap] at before after
  obtain ⟨base, steps, before⟩ := bind_ok before
  rw [steps] at after
  obtain ⟨prior, _, beforeRead, beforeExpected, rfl⟩ := point_eq_true (bool_eq_true before)
  obtain ⟨post, _, afterRead, afterExpected, rfl⟩ := point_eq_true (bool_eq_true after)
  have h := steps
  unfold debitSteps at h
  obtain ⟨value, valRead, h⟩ := extendCons h
  obtain ⟨x1, x1Read, h⟩ := extendCons h
  obtain ⟨y1, y1Read, h⟩ := extendCons h
  obtain ⟨x2, x2Read, h⟩ := extendCons h
  obtain ⟨y2, y2Read, h⟩ := extendCons h
  obtain ⟨accountSecret, accountSecretRun, h⟩ := extendCons h
  obtain ⟨encryptionSecret, encryptionSecretRun, h⟩ := extendCons h
  obtain ⟨seed, seedRun, h⟩ := extendCons h
  obtain ⟨amount, amountRun, h⟩ := extendCons h
  obtain ⟨identity, identityRun, h⟩ := extendCons h
  obtain ⟨derivedAccount, derivedAccountRun, h⟩ := extendCons h
  obtain ⟨secret, secretRun, h⟩ := extendCons h
  obtain ⟨key, keyRun, h⟩ := extendCons h
  obtain ⟨old1, oneRun, h⟩ := extendCons h
  obtain ⟨old2, twoRun, h⟩ := extendCons h
  obtain ⟨left, diffRun, h⟩ := extendCons h
  obtain ⟨field, fieldRun, h⟩ := extendCons h
  obtain ⟨encoded, encodedRun, h⟩ := extendCons h
  obtain ⟨digest, digestRun, h⟩ := extendCons h
  obtain ⟨mask, maskRun, h⟩ := extendCons h
  obtain ⟨next1, next1Run, h⟩ := extendCons h
  obtain ⟨next2, next2Run, h⟩ := extendCons h
  obtain ⟨recovered, recoveredRun, h⟩ := extendCons h
  obtain ⟨expected, expectedRun, h⟩ := extendCons h
  rw [extend] at h
  cases h
  rw [Expr.eval.eq_73] at amountRun
  obtain ⟨_, _, amountRun⟩ := bind_ok amountRun
  rw [Expr.eval.eq_73] at amountRun
  obtain ⟨_, _, amountRun⟩ := bind_ok amountRun
  have valueEq := (Value.uint.inj (Option.some.inj ((ref_ok valRead).symm.trans bound.value))).2
  have balAt : env.lookup "$helper14" = some (.uint (2^248-1) amount) := by
    simpa [List.lookup_cons] using ref_wide_ok amountRun
  have balanceEq := (Value.uint.inj (Option.some.inj (balAt.symm.trans bound.balance))).2
  have ownerAt : env.lookup "$helper6" = some (.bytes 32 accountSecret) := by
    simpa [List.lookup_cons] using (bytes_read accountSecretRun).1
  have openingAt : env.lookup "$helper8" = some (.bytes 32 encryptionSecret) := by
    simpa [List.lookup_cons] using (bytes_read encryptionSecretRun).1
  have seedAt : env.lookup "$helper10" = some (.bytes 32 seed) := by
    simpa [List.lookup_cons] using (bytes_read seedRun).1
  have ownerEq := (Value.bytes.inj (Option.some.inj (ownerAt.symm.trans bound.owner))).2
  have openingEq := (Value.bytes.inj (Option.some.inj (openingAt.symm.trans bound.opening))).2
  have seedEq := (Value.bytes.inj (Option.some.inj (seedAt.symm.trans bound.seed))).2
  subst accountSecret encryptionSecret seed value amount
  obtain ⟨hashed, validAddr⟩ := SourceHashes.caller
    (bs := i.identity.toList.map UInt8.toNat) rfl derivedAccountRun
  obtain ⟨sk, skHash, skValid, skEq⟩ := SourceHashes.secret
    (bs := i.opening.toList.map UInt8.toNat) rfl secretRun
  obtain ⟨seedHash, seedValid⟩ := SourceHashes.seed
    (bs := i.randomness.toList.map UInt8.toNat) rfl digestRun
  have randEq := SourceHashes.random (bs := digest) rfl maskRun
  obtain ⟨ix,iy,ixRun,iyRun,idCall,idValid⟩ := SourcePoints.fromChecked modulus identityRun
  rw [literal ixRun, literal iyRun] at idCall
  have idEq := coordinates idCall
  subst identity
  obtain ⟨k, kRead, kGen, keyValid⟩ := SourcePoints.genChecked modulus keyRun
  rw [refScalar (y := secret) kRead rfl] at kGen
  obtain ⟨a,b,ar,br,oldCall1,valid1⟩ := SourcePoints.fromChecked modulus oneRun
  obtain ⟨c,d,cr,dr,oldCall2,valid2⟩ := SourcePoints.fromChecked modulus twoRun
  rw [refNative (y := x1) ar rfl, refNative (y := y1) br rfl] at oldCall1
  rw [refNative (y := x2) cr rfl, refNative (y := y2) dr rfl] at oldCall2
  have o1 := coordinates oldCall1
  have o2 := coordinates oldCall2
  subst old1 old2
  obtain ⟨safe, diff⟩ := sub_amount (available := "$helper15") (requested := "$helper1")
    (amount := i.balance.val) (value := i.amount.val) rfl rfl diffRun
  have fieldEq := valueCast fieldRun (y := i.amount.val) rfl
  subst field left
  obtain ⟨amt, validAmt⟩ := SourcePoints.amount modulus i.amount.val rfl encodedRun
  obtain ⟨r,inv,gen,neg,add,vr,vi,vf⟩ := SourcePoints.first modulus (x1,y1) mask rfl rfl next1Run
  obtain ⟨shared,masked,inverse,mul,sum,minus,plus,vs,vm,vn,vt⟩ :=
    SourcePoints.second modulus (x2,y2) key encoded mask rfl rfl rfl rfl next2Run
  obtain ⟨u,t,um,tn,pa,vu,vt',vp⟩ :=
    SourcePoints.decrypt modulus "$helper20" "$helper21" (x1,y1) (x2,y2) secret rfl rfl rfl beforeRead
  obtain ⟨oldEncoded,vo⟩ := SourcePoints.encode modulus "$helper15" i.balance.val rfl beforeExpected
  obtain ⟨e,f,em,fn,qa,ve,vf',vq⟩ :=
    SourcePoints.decrypt modulus "$helper27" "$helper28" next1 next2 secret rfl rfl rfl recoveredRun
  obtain ⟨nextEncoded,vnext⟩ := SourcePoints.encode modulus "$helper22"
    (i.balance.val - i.amount.val) rfl expectedRun
  have recoveredEq := refPoint (q := recovered) afterRead rfl
  have expectedEq := refPoint (q := expected) afterExpected rfl
  obtain ⟨distinct,nz⟩ := SourceGuards.nonzero (identity := (0,1)) (key := key) (mask := mask)
    circuit steps rfl rfl rfl
  let v : Reads.Values := ⟨⟨key.1,keyValid.1⟩,⟨key.2,keyValid.2.1⟩,
    ⟨x1,valid1.1⟩,⟨y1,valid1.2.1⟩,⟨x2,valid2.1⟩,⟨y2,valid2.2.1⟩⟩
  let curve : Curve := ⟨encoded,r,inv,next1,shared,masked,inverse,next2,u,t,prior,prior,
    e,f,recovered,expected⟩
  subst secret mask
  have calls : CurveWitness.Calls ctx i v (maskScalar sk) (maskScalar digest) curve :=
    ⟨amt,gen,neg,add,mul,sum,minus,plus,um,tn,pa,oldEncoded,em,fn,qa,nextEncoded⟩
  refine ⟨_,v,⟨derivedAccount,⟨sk,digest⟩,curve⟩,steps,?_,?_,?_,?_,?_,rfl,rfl,rfl,safe,
    ⟨hashed,validAddr⟩,⟨skHash,skValid,seedHash,seedValid⟩,
    ⟨idCall,idValid,kGen,keyValid,distinct,nz⟩,⟨oldCall1,oldCall2,keyValid,calls.computed,?_⟩⟩
  · exact SourceGuards.account circuit bound.owner hashed
  · simpa [v, List.lookup_cons, Value.pack] using ref_ok x1Read
  · simpa [v, List.lookup_cons, Value.pack] using ref_ok y1Read
  · simpa [v, List.lookup_cons, Value.pack] using ref_ok x2Read
  · simpa [v, List.lookup_cons, Value.pack] using ref_ok y2Read
  · exact CurveWitness.validate_of_points (v := v) (c := curve) valid1 valid2 validAmt
      vr vi vf vs vm vn vt vu vt' vp vo ve vf' vq vnext rfl (recoveredEq.symm.trans expectedEq)

end OpenZeppelinPort.ConfidentialTokenBurn.SourceTrace
