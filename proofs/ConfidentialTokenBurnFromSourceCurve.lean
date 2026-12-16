import proofs.ConfidentialTokenBurnFromSourceKeys

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceCurve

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
open SourceReturns (pointAt)
open RecordInputs (point)
open ConfidentialTokenTransferConservation
open ConfidentialTokenMintCreditCompleteness (maskScalar)

private def first (old r : String) : Expr .jubjubPoint :=
  .jubjubAdd (.ref old) (.jubjubNeg (.jubjubMulGenerator (.ref r)))

private def second (old key r : String) : Expr .jubjubPoint :=
  .jubjubAdd (.ref old)
    (.jubjubNeg (.jubjubAdd (.ref "$helper25") (.jubjubMul (.ref key) (.ref r))))

def steps : List Step := [
  ⟨"$helper30", .jubjubPoint, first "$helper4" "$helper27"⟩,
  ⟨"$helper31", .jubjubPoint, second "$helper5" "$helper15" "$helper27"⟩,
  ⟨"$helper32", .jubjubPoint, first "$helper6" "$helper28"⟩,
  ⟨"$helper33", .jubjubPoint, second "$helper7" "$helper3" "$helper28"⟩]

def memo := ConfidentialTokenEscrowMemo.memoSteps
  "$helper3" "$helper29" "$helper34" "$helper35" "$helper36" "$helper37"

theorem shape : limitSteps.take 32 = limitSteps.take 24 ++ (steps ++ memo) := by
  with_unfolding_all rfl

private theorem first_eq {old r : String} {p mask inverse actual expected : Nat × Nat} {n : Nat}
    (input : pointAt env old p) (random : env.lookup r = some (.jubjubScalar n))
    (gen : ctx.jubjub.mulGenerator n = .ok mask)
    (inv : ctx.jubjub.neg mask = .ok inverse) (add : ctx.jubjub.add p inverse = .ok expected)
    (run : (first old r).eval ctx env = .ok actual) : actual = expected := by
  obtain ⟨_,_,base,neg,added⟩ := add_ok run
  obtain ⟨_,mul,inverted⟩ := neg_ok neg
  obtain ⟨_,readAt,generated⟩ := mulGen_ok mul
  rw [refScalar readAt random,gen] at generated
  cases generated
  rw [inv] at inverted
  cases inverted
  rw [refPoint (q := p) base input,add] at added
  exact (Except.ok.inj added).symm

private theorem second_eq {old key r : String} {p pk amt shared masked inverse actual expected : Nat × Nat}
    {n : Nat} (input : pointAt env old p) (keyAt : pointAt env key pk)
    (amount : pointAt env "$helper25" amt) (random : env.lookup r = some (.jubjubScalar n))
    (mul : ctx.jubjub.mul pk n = .ok shared) (sum : ctx.jubjub.add amt shared = .ok masked)
    (inv : ctx.jubjub.neg masked = .ok inverse) (add : ctx.jubjub.add p inverse = .ok expected)
    (run : (second old key r).eval ctx env = .ok actual) : actual = expected := by
  obtain ⟨_,_,base,neg,added⟩ := add_ok run
  obtain ⟨_,delta,inverted⟩ := neg_ok neg
  obtain ⟨_,_,cost,secret,summed⟩ := add_ok delta
  obtain ⟨_,_,k,s,computed⟩ := mul_ok secret
  rw [refPoint (q := pk) k keyAt, refScalar s random,mul] at computed
  cases computed
  rw [refPoint (q := amt) cost amount,sum] at summed
  cases summed
  rw [inv] at inverted
  cases inverted
  rw [refPoint (q := p) base input,add] at added
  exact (Except.ok.inj added).symm

private theorem memo_eq {final : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    (ok : prepare ctx a = some out)
    (pk : pointAt env "$helper3" (point a.record.ownerKey))
    (random : env.lookup "$helper29" = some (.jubjubScalar (maskScalar out.hashes.memo).val))
    (run : extend ctx memo env = .ok final) :
    pointAt final "$helper34" out.curve.ephemeral ∧
    final.lookup "$helper37" = some (.native (low out.memo.mask)) := by
  have ready := (CompleteWitness.prepared ok).2.2
  have c := CurveWitness.calls ready.computed
  unfold memo ConfidentialTokenEscrowMemo.memoSteps at run
  obtain ⟨p,gen,run⟩ := extendCons run
  obtain ⟨q,shared,run⟩ := extendCons run
  obtain ⟨bs,digest,run⟩ := extendCons run
  obtain ⟨pad,mask,run⟩ := extendCons run
  cases run
  obtain ⟨_,s,generated⟩ := mulGen_ok gen
  rw [refScalar s random,c.ephemeral] at generated
  cases generated
  obtain ⟨_,_,keyAt,rAt,mul⟩ := mul_ok shared
  rw [refPoint (q := point a.record.ownerKey) keyAt pk,
    refScalar (y := (maskScalar out.hashes.memo).val) rAt random,c.shared] at mul
  cases mul
  have valid := (CurveWitness.validated ready.validated).1
    ("%v248",out.curve.shared) (by simp [CurveWitness.points])
  obtain ⟨hash,good⟩ := ConfidentialTokenEscrowMemo.shared_digest modulus valid List.lookup_cons_self digest
  obtain ⟨ds,hashed,_,h⟩ := ConfidentialTokenEscrowMemo.mask_digest good List.lookup_cons_self mask
  have actual := ready.hashed
  unfold CurveWitness.memo at actual
  rw [hash] at actual
  change (do
    let v ← ctx.persistentHash32 (bs ++ ConfidentialTokenEscrowMemo.domain)
    pure (CurveWitness.Memo.mk bs v) : Except String CurveWitness.Memo) = .ok out.memo at actual
  rw [hashed] at actual
  have same : (⟨bs,ds⟩ : CurveWitness.Memo) = out.memo := Except.ok.inj actual
  rw [← same, h]
  exact ⟨rfl,rfl⟩

theorem computed {final : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    (ok : prepare ctx a = some out) (points : SourceKeys.Points env a out)
    (r : SourceScalars.Scalars env out.hashes)
    (run : extend ctx (steps ++ memo) env = .ok final) :
    SourceReturns.Computed final out := by
  have c := CurveWitness.calls (CompleteWitness.prepared ok).2.2.computed
  unfold steps at run
  simp only [List.cons_append,List.nil_append] at run
  obtain ⟨u,one,run⟩ := extendCons run
  obtain ⟨v,two,run⟩ := extendCons run
  obtain ⟨w,three,run⟩ := extendCons run
  obtain ⟨z,four,run⟩ := extendCons run
  let e := ("$helper30",Value.pack .jubjubPoint u) :: env
  let f := ("$helper31",Value.pack .jubjubPoint v) :: e
  let g := ("$helper32",Value.pack .jubjubPoint w) :: f
  let last := ("$helper33",Value.pack .jubjubPoint z) :: g
  have s1 := first_eq points.s1 r.spender c.spenderMask c.spenderInverse c.spenderFirst one
  have s2 := second_eq (env := e) (old := "$helper5") (key := "$helper15")
    (r := "$helper27") (run := two) points.s2 points.sk points.amount r.spender
    c.spenderShared c.spenderMasked c.spenderNegative c.spenderSecond
  have o1 := first_eq (env := f) (old := "$helper6") (r := "$helper28")
    (run := three) points.o1 r.owner c.ownerMask c.ownerInverse c.ownerFirst
  have o2 := second_eq (env := g) (old := "$helper7") (key := "$helper3")
    (r := "$helper28") (run := four) points.o2 points.pk points.amount r.owner
    c.ownerShared c.ownerMasked c.ownerNegative c.ownerSecond
  obtain ⟨ephemeral,mask⟩ := memo_eq (env := last) (run := run) modulus ok points.pk r.memo
  subst u v w z
  exact ⟨(unshadowed "$helper30" (by decide) run).trans rfl,
    (unshadowed "$helper31" (by decide) run).trans rfl,
    (unshadowed "$helper32" (by decide) run).trans rfl,
    (unshadowed "$helper33" (by decide) run).trans rfl,ephemeral,mask⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceCurve
