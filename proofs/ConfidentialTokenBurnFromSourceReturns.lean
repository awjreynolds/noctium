import proofs.ConfidentialTokenBurnFromEscrowFrame

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceReturns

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

def pointAt (e : EvalEnv) (name : String) (p : Nat × Nat) : Prop :=
  e.lookup name = some (.jubjubPoint p.1 p.2)

structure Computed (base : EvalEnv) (out : Result) : Prop where
  s1 : pointAt base "$helper30" out.curve.spenderFirst
  s2 : pointAt base "$helper31" out.curve.spenderSecond
  o1 : pointAt base "$helper32" out.curve.ownerFirst
  o2 : pointAt base "$helper33" out.curve.ownerSecond
  ephemeral : pointAt base "$helper34" out.curve.ephemeral
  mask : base.lookup "$helper37" = some (.native (low out.memo.mask))

private theorem carry {final base : EvalEnv} {name : String} {p : Nat × Nat}
    (tail : extend ctx (limitSteps.drop 32) base = .ok final)
    (fresh : (limitSteps.drop 32).all (fun step => step.name != name) = Bool.true)
    (atBase : pointAt base name p) : pointAt final name p :=
  (unshadowed name fresh tail).trans atBase

theorem matches_results (modulus : ctx.modulus = Field.modulus)
    (ok : prepare ctx a = some out)
    (call : SourceArguments.check env a = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (computed : ∀ base, extend ctx (limitSteps.take 32) env = .ok base → Computed base out) :
    ImpactOperands.matchesResults outputs a out = Bool.true := by
  obtain ⟨values,returned,_,circuit,rfl,_⟩ :=
    read_checks_from_run 25 (by with_unfolding_all rfl) ctx env outputs state next source
  obtain ⟨amount,value,final,wide,requested,_,_,trace,stored,_⟩ :=
    burnFrom_witness_limit ctx env values circuit
  have split := trace
  rw [← List.take_append_drop 32 limitSteps,extend_append] at split
  obtain ⟨base,common,tail⟩ := bind_ok split
  have fields := computed base common
  obtain ⟨sx,sy,tx,ty⟩ := burnFrom_spender_outputs ctx env values final
    out.curve.spenderFirst out.curve.spenderSecond circuit trace
    (carry tail (by with_unfolding_all rfl) fields.s1)
    (carry tail (by with_unfolding_all rfl) fields.s2)
  obtain ⟨ox,oy,px,py⟩ := burnFrom_owner_outputs ctx env values final
    out.curve.ownerFirst out.curve.ownerSecond circuit trace
    (carry tail (by with_unfolding_all rfl) fields.o1)
    (carry tail (by with_unfolding_all rfl) fields.o2)
  rw [unshadowed "$helper23" (by with_unfolding_all rfl) tail] at stored
  obtain ⟨mx,my,mz⟩ := memo_from_prefix (p := out.curve.ephemeral) circuit common stored
    fields.ephemeral fields.mask
  have args := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at args
  obtain ⟨_,_,_,_,_,_,_,_,cost,_,_,balance,_⟩ := args
  have h1 : amount = a.input.balance.val := (Value.uint.inj (Option.some.inj
    (wide.symm.trans balance))).2
  have h2 : value = a.input.amount.val := (Value.uint.inj (Option.some.inj
    (requested.symm.trans cost))).2
  rw [h1,h2,modulus] at mz
  have valid := (CurveWitness.validated (CompleteWitness.prepared ok).2.2.validated).1
  have bounds (tag : String) (p : Nat × Nat) (mem : (tag,p) ∈ CurveWitness.points out.curve) :
      (scalar p.1).val = p.1 ∧ (scalar p.2).val = p.2 := by
    have v := valid _ mem
    exact ⟨Nat.mod_eq_of_lt v.1,Nat.mod_eq_of_lt v.2.1⟩
  obtain ⟨s1x,s1y⟩ := bounds "%v235" out.curve.spenderFirst (by simp [CurveWitness.points])
  obtain ⟨s2x,s2y⟩ := bounds "%v239" out.curve.spenderSecond (by simp [CurveWitness.points])
  obtain ⟨o1x,o1y⟩ := bounds "%v242" out.curve.ownerFirst (by simp [CurveWitness.points])
  obtain ⟨o2x,o2y⟩ := bounds "%v246" out.curve.ownerSecond (by simp [CurveWitness.points])
  obtain ⟨ex,ey⟩ := bounds "%v247" out.curve.ephemeral (by simp [CurveWitness.points])
  apply ImpactOperands.matches_iff.mpr
  simp only [ImpactOperands.nativeBindings,ImpactOperands.outputNames,ImpactOperands.result,
    List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,List.forall_mem_cons,
    List.not_mem_nil,false_implies,List.lookup_append,sx,sy,tx,ty,ox,oy,px,py,mx,my,mz,
    s1x,s1y,s2x,s2y,o1x,o1y,o2x,o2y,ex,ey,Option.some_or]
  all_goals first | rfl | simp [scalar,CurveWitness.remaining]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceReturns
