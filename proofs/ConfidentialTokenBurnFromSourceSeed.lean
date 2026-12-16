import proofs.ConfidentialTokenBurnFromSourceScalars

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceSeed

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
open ConfidentialTokenMintNativeMeaning (littleEndian ValidDigest)
open SourceScalars (Inputs Scalars)

def copies (i : Nat) (n src : String) (ty : Ty) :=
  (limitSteps.take i) ++ (⟨n,ty,.ref src⟩ :: ((limitSteps.take 21).drop (i+1)))

theorem copy {final : EvalEnv} {n src : String} {ty : Ty} (i : Nat)
    (shape : limitSteps.take 21 = copies i n src ty)
    (before : (limitSteps.take i).all (fun step => step.name != src) = Bool.true)
    (afterwards : ((limitSteps.take 21).drop (i+1)).all (fun step => step.name != n) = Bool.true)
    (refRead : ∀ e v, (Expr.ref src : Expr ty).eval ctx e = .ok v →
      e.lookup src = some (Value.pack ty v))
    (run : extend ctx (limitSteps.take 21) env = .ok final) :
    final.lookup n = env.lookup src := by
  rw [shape,copies,extend_append] at run
  obtain ⟨base,head,tail⟩ := bind_ok run
  obtain ⟨v,readAt,rest⟩ := extendCons tail
  rw [unshadowed n afterwards rest,← unshadowed src before head,List.lookup_cons_self]
  exact (refRead base v readAt).symm

private theorem uint_read {src : String} {n : Nat} (e : EvalEnv) (v : Nat)
    (ok : (Expr.ref src : Expr (.uint n)).eval ctx e = .ok v) :
    e.lookup src = some (.uint n v) := by
  rw [Expr.eval.eq_65] at ok
  cases h : e.lookup src with
  | none => rw [h] at ok; contradiction
  | some x =>
    rw [h] at ok
    cases x <;> simp only [Value.as] at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i eq
    split at eq <;> try contradiction
    rename_i same
    cases beq_iff_eq.mp same
    cases eq
    split at ok <;> cases ok
    rfl

def epochExpr : Expr (.bytes 32) :=
  .toBytes32 (.cast .native (.ref "$helper8" : Expr (.uint (2^64-1))) : Expr .native)

theorem epoch_shape : limitSteps.take 21 = limitSteps.take 20 ++
    [⟨"$helper26", .bytes 32, epochExpr⟩] := by
  with_unfolding_all rfl

private theorem epoch_eval {n : Nat} {v : List Nat}
    (atEpoch : env.lookup "$helper8" = some (.uint (2^64-1) n))
    (ok : epochExpr.eval ctx env = .ok v) : v = littleEndian n 32 := by
  unfold epochExpr at ok
  rw [Expr.eval] at ok
  obtain ⟨field,value,result⟩ := bind_ok ok
  rw [Expr.eval.eq_72] at value
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at value
  obtain ⟨raw,h,converted⟩ := bind_ok value
  have same := (Value.uint.inj (Option.some.inj ((uint_read _ _ h).symm.trans atEpoch))).2
  change (if raw < ctx.modulus then Except.ok raw else .error "noncanonical scalar conversion") =
    (.ok field : Except String Nat) at converted
  split at converted <;> cases converted
  cases result
  rw [same]
  rfl

set_option maxRecDepth 8192 in
theorem inputs {final : EvalEnv} (call : SourceArguments.check env a = Bool.true)
    (run : extend ctx (limitSteps.take 21) env = .ok final) : Inputs final a := by
  have args := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at args
  obtain ⟨owner,caller,_,_,_,_,_,epoch,_,_,_,_,seed,_⟩ := args
  have bytes (i : Nat) (n src : String)
      (shape : limitSteps.take 21 = copies i n src (.bytes 32))
      (before : (limitSteps.take i).all (fun step => step.name != src) = Bool.true)
      (afterwards : ((limitSteps.take 21).drop (i+1)).all (fun step => step.name != n) = Bool.true) :=
    copy i shape before afterwards (fun _ _ h => (bytes_read h).1) run
  refine ⟨(bytes 16 "$helper22" "$helper21" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl)).trans seed,
    (bytes 0 "$helper0" "fromAddress" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl)).trans owner,
    (bytes 1 "$helper1" "spenderId" (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl)).trans caller,?_⟩
  have copied := copy (n := "$helper8") (src := "spendEpoch") (ty := .uint (2^64-1))
    8 (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    uint_read run
  rw [epoch_shape,extend_append] at run
  obtain ⟨base,_,step⟩ := bind_ok run
  obtain ⟨v,ok,doneRun⟩ := extendCons step
  cases doneRun
  have prior : base.lookup "$helper8" = some (.uint (2^64-1) a.req.val) := copied.trans epoch
  rw [epoch_eval prior ok]
  rfl

theorem scalars {final : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    (owner : ValidDigest a.owner) (caller : ValidDigest a.digests.caller)
    (ok : prepare ctx a = some out) (call : SourceArguments.check env a = Bool.true)
    (run : extend ctx (limitSteps.take 24) env = .ok final) : Scalars final out.hashes := by
  rw [SourceScalars.shape,extend_append] at run
  obtain ⟨base,prefixRun,steps⟩ := bind_ok run
  exact SourceScalars.derived modulus owner caller ok (inputs call prefixRun) steps

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceSeed
