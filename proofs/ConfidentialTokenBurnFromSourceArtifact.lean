import proofs.ConfidentialTokenBurnFromSourceCurve

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceArtifact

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

theorem source_results (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (base : Witness) :
    matchesResults outputs (params i owner req s) out = Bool.true := by
  apply SourceReturns.matches_results modulus ok call source
  intro final trace
  rw [SourceCurve.shape,ConfidentialTokenMintBalanceConstruction.extend_append] at trace
  obtain ⟨mid,inputs,steps⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok trace
  have src := CompleteWitness.read_sound loaded
  have scalars := SourceSeed.scalars modulus src.valid src.identity.validCaller ok call inputs
  obtain ⟨_,x,y⟩ := SourceRun.input_record checked encoded loaded call source out base
  have bound := (SourceArguments.assigned checked (params i owner req s) out base).record
  have keys := (RecordCircuit.stored_values bound).2.2
  simp only [List.cons.injEq] at keys
  rw [keys.1] at x
  rw [keys.2.1] at y
  exact SourceCurve.computed modulus ok (SourceKeys.points ok call source x y inputs) scalars steps

theorem checked_execution {impact : ArtifactBytes.Bytes}
    (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (plan : ImpactBytes.check impact = Bool.true)
    (base : Witness) (hash : Hash) (prior : List Cell) :
    let a := params i owner req s
    let w := build a out base
    let e := environment a s outputs
    FullCircuit.Satisfies ctx hash NativeProgram.expected w (streams a out base) ∧
    ∃ raw d final, ArtifactBytes.parse impact = .ok raw ∧ ImpactBytes.decode raw = .ok d ∧
      d.inputs = ImpactBytes.declarations ∧
      Executes ctx e d.suffix r s owner w.native prior final ∧
      ImpactArtifact.run ctx e d r.ledger prior = some (start final (SourceImpact.trace s owner w.native prior)) ∧
      Successor.Agrees r next owner s.d.caller final ∧
      e.lookup "spenderId" = some (.bytes 32 s.d.caller) ∧
      outputs.lookup "caller" = some (.bytes 32 s.d.caller) := by
  have results := source_results checked modulus encoded loaded ok call source base
  exact ImpactArtifact.checked_execution checked modulus encoded loaded ok call source results plan
    base hash prior

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceArtifact
