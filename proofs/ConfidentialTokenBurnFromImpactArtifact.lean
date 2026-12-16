import proofs.ConfidentialTokenBurnFromImpactGuards

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactArtifact

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Term RecordKind)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintSupply (uint128Max)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState)
open NativeEscrow (KeyAgreement)
open Randomizers (Params)
open ImpactOperands (environment matchesResults)
open SourceImpact (Executes)
open NativeEscrow (start)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

def run (ctx : EvalContext) (e : EvalEnv) (d : ImpactBytes.Decoded) (xs : Ledger)
    (prior : List Cell) : Option Machine := do
  guard (ctx.modulus == Field.modulus)
  guard (d.conditions.all fun g => decide (evaluate ctx e g = some (.bool Bool.true)))
  let head ← evaluateOperations ctx e d.body
  let tail ← ImpactPlanAgreement.evaluatePlan 3 ctx e d.suffix
  (head ++ tail.map Concrete.scalar).foldlM applyOp (start xs prior)

private theorem applied {e : EvalEnv} {d : ImpactBytes.Decoded} {w : Assignment}
    {prior : List Cell} {final : Ledger}
    (modulus : ctx.modulus = Field.modulus) (body : d.body = ImpactBytes.operations)
    (guards : ∀ g ∈ d.conditions, evaluate ctx e g = some (.bool Bool.true))
    (exec : Executes ctx e d.suffix r s owner w prior final) :
    run ctx e d r.ledger prior = some (start final (SourceImpact.trace s owner w prior)) := by
  obtain ⟨supply,args,reg,reads,ownerOps,setup,steps,writes,ys,parents,children,allowances,
    evalA,evalR,evalRead,evalOwner,evalSetup,evalSteps,evalWrites,_,_,_,_,_,_,_,_,_,_,_,_,applied⟩ := exec
  have valid : (d.conditions.all fun g => decide (evaluate ctx e g = some (.bool Bool.true))) =
      Bool.true := List.all_eq_true.mpr fun g h => decide_eq_true (guards g h)
  unfold run
  simp only [modulus,beq_self_eq_true,valid,guard,ite_true,body,ImpactBytes.operations,
    evaluateOperations_append,evalA,evalR,evalRead,evalOwner,evalSetup,evalSteps,evalWrites,supply,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.append_assoc]
  exact applied

theorem checked_execution {impact : ArtifactBytes.Bytes}
    (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (results : matchesResults outputs (params i owner req s) out = Bool.true)
    (plan : ImpactBytes.check impact = Bool.true)
    (base : Witness) (hash : Hash) (prior : List Cell) :
    let a := params i owner req s
    let w := build a out base
    let e := environment a s outputs
    FullCircuit.Satisfies ctx hash NativeProgram.expected w (streams a out base) ∧
    ∃ raw d final, ArtifactBytes.parse impact = .ok raw ∧ ImpactBytes.decode raw = .ok d ∧
      d.inputs = ImpactBytes.declarations ∧
      Executes ctx e d.suffix r s owner w.native prior final ∧
      run ctx e d r.ledger prior = some (start final (SourceImpact.trace s owner w.native prior)) ∧
      Successor.Agrees r next owner s.d.caller final ∧
      e.lookup "spenderId" = some (.bytes 32 s.d.caller) ∧
      outputs.lookup "caller" = some (.bytes 32 s.d.caller) := by
  intro a w e
  obtain ⟨raw,d,parsed,decoded,inputs,conditions,body,matched⟩ := ImpactBytes.sound plan
  obtain ⟨sat,final,exec,agrees⟩ := Successor.source_agreement checked modulus encoded loaded ok
    call source results matched base hash prior
  obtain ⟨_,_,_,caller⟩ := SourceRun.source_bounds modulus encoded loaded call source
  refine ⟨sat,raw,d,final,parsed,decoded,inputs,exec,applied modulus body ?_ exec,agrees,rfl,caller⟩
  rw [conditions]
  exact ImpactGuards.passed checked modulus encoded loaded call source out base

end OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactArtifact
