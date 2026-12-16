import proofs.ConfidentialTokenBurnFromSourceSeed

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceKeys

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

structure Points (e : EvalEnv) (a : Params) (out : Result) : Prop where
  pk : pointAt e "$helper3" (point a.record.ownerKey)
  s1 : pointAt e "$helper4" (point a.record.s1)
  s2 : pointAt e "$helper5" (point a.record.s2)
  o1 : pointAt e "$helper6" (point a.record.o1)
  o2 : pointAt e "$helper7" (point a.record.o2)
  sk : pointAt e "$helper15" (point a.record.spenderKey)
  amount : pointAt e "$helper25" out.curve.amount

variable {final : EvalEnv}

private theorem key (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (x : outputs.lookup "result.spenderKeyX" = some (.native a.record.spenderKey.1.val))
    (y : outputs.lookup "result.spenderKeyY" = some (.native a.record.spenderKey.2.val))
    (run : extend ctx (limitSteps.take 21) env = .ok final) :
    pointAt final "$helper15" (point a.record.spenderKey) := by
  have shape : limitSteps.take 21 = limitSteps.take 10 ++
      (deriveKey ++ (limitSteps.drop 14).take 7) := by with_unfolding_all rfl
  rw [shape,extend_append] at run
  obtain ⟨base,head,tail⟩ := bind_ok run
  rw [extend_append] at tail
  obtain ⟨middle,gen,rest⟩ := bind_ok tail
  obtain ⟨r,p,scalarAt,keyAt,stored⟩ :=
    key_value (unshadowed "$helper11" (by with_unfolding_all rfl) head) gen
  obtain ⟨values,returned,_,circuit,rfl,_⟩ :=
    read_checks_from_run 25 (by with_unfolding_all rfl) ctx env outputs state next source
  obtain ⟨r',p',rAt,pAt,hx,hy⟩ := burnFrom_encryption_key ctx env values circuit
  cases Except.ok.inj (scalarAt.symm.trans rAt)
  cases Except.ok.inj (keyAt.symm.trans pAt)
  simp only [List.lookup_append,hx,hy,Option.some_or,Option.some.injEq,Value.native.injEq] at x y
  unfold pointAt
  rw [unshadowed "$helper15" (by with_unfolding_all rfl) rest,stored,x,y]
  rfl

private def amountSteps : List Step := [
  ⟨"$helper24", .native, .cast .native (.ref "$helper2" : Expr (.uint uint128Max))⟩,
  ⟨"$helper25", .jubjubPoint, .jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper24"))⟩]

private theorem amount (ok : prepare ctx a = some out)
    (cost : env.lookup "value" = some (.uint uint128Max a.input.amount.val))
    (run : extend ctx (limitSteps.take 21) env = .ok final) :
    pointAt final "$helper25" out.curve.amount := by
  have shape : limitSteps.take 21 = limitSteps.take 18 ++
      (amountSteps ++ (limitSteps.drop 20).take 1) := by with_unfolding_all rfl
  have stored := SourceSeed.copy (n := "$helper2") (src := "value") (ty := .uint uint128Max)
    2 (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (fun _ _ h => ref_ok h) run
  rw [shape,extend_append] at run
  obtain ⟨base,_,tail⟩ := bind_ok run
  have copied := (unshadowed "$helper2" (by with_unfolding_all rfl) tail).symm.trans (stored.trans cost)
  unfold amountSteps at tail
  rw [List.cons_append,List.cons_append,List.nil_append] at tail
  obtain ⟨field,castRun,tail⟩ := extendCons tail
  obtain ⟨p,genRun,rest⟩ := extendCons tail
  have eq := valueCast castRun copied
  subst field
  obtain ⟨s,sRead,gen⟩ := mulGen_ok genRun
  obtain ⟨n,nRead,reduced⟩ := scalar_ok sRead
  have nEq := refNative (y := a.input.amount.val) nRead rfl
  subst n s
  have calls := CurveWitness.calls (CompleteWitness.prepared ok).2.2.computed
  have same := Except.ok.inj (gen.symm.trans calls.amount)
  subst p
  exact (unshadowed "$helper25" (by with_unfolding_all rfl) rest).trans rfl

theorem points (ok : prepare ctx a = some out)
    (call : SourceArguments.check env a = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (x : outputs.lookup "result.spenderKeyX" = some (.native a.record.spenderKey.1.val))
    (y : outputs.lookup "result.spenderKeyY" = some (.native a.record.spenderKey.2.val))
    (run : extend ctx (limitSteps.take 24) env = .ok final) : Points final a out := by
  rw [SourceScalars.shape,extend_append] at run
  obtain ⟨base,head,tail⟩ := bind_ok run
  have args := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at args
  obtain ⟨_,_,pk,s1,s2,o1,o2,_,cost,_⟩ := args
  have copied (i : Nat) (n src : String)
      (shape : limitSteps.take 21 = SourceSeed.copies i n src .jubjubPoint)
      (before : (limitSteps.take i).all (fun step => step.name != src) = Bool.true)
      (afterwards : ((limitSteps.take 21).drop (i+1)).all (fun step => step.name != n) = Bool.true)
      (fresh : SourceScalars.steps.all (fun step => step.name != n) = Bool.true) :=
    (unshadowed n fresh tail).trans (SourceSeed.copy i shape before afterwards
      (fun _ _ h => ref_ok h) head)
  refine ⟨(copied 3 "$helper3" "ownerPk" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)).trans pk,
    (copied 4 "$helper4" "spenderC1" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)).trans s1,
    (copied 5 "$helper5" "spenderC2" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)).trans s2,
    (copied 6 "$helper6" "ownerC1" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)).trans o1,
    (copied 7 "$helper7" "ownerC2" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)).trans o2,
    (unshadowed "$helper15" (by decide) tail).trans (key (a := a) source x y head),
    (unshadowed "$helper25" (by decide) tail).trans (amount ok cost head)⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceKeys
