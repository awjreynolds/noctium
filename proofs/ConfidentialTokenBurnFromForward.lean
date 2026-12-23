import proofs.ConfidentialTokenBurnFromFullSuccessor
import proofs.ConfidentialTokenBurnFromSourcePrepare

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Forward

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState)
open ImpactOperands (environment)
open SourceImpact (Executes)
open NativeEscrow (start)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {bytes : ArtifactBytes.Bytes}

/-- A successful source call prepares its own native witness. -/
theorem prepared (modulus : ctx.modulus = Field.modulus)
    (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    ∃ out, prepare ctx (params i owner req s) = some out := by
  have src := CompleteWitness.read_sound loaded
  obtain ⟨_, circuit⟩ := circuit_success source
  exact SourcePrepare.of_circuit modulus ⟨src.identity, src.valid, src.points⟩ call circuit

/-- Every accepted source call has a satisfying circuit witness that drives the
decoded Impact plan to the encoded source successor. Preparation is a result. -/
theorem checked_execution {impact : ArtifactBytes.Bytes}
    (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (plan : ImpactBytes.check impact = Bool.true)
    (base : Witness) (hash : Hash) (prior : List Cell) :
    ∃ out, prepare ctx (params i owner req s) = some out ∧
    let a := params i owner req s
    let w := build a out base
    let e := environment a s outputs
    FullCircuit.Satisfies ctx hash NativeProgram.expected w (streams a out base) ∧
    ∃ raw d successor, encodeState next = some successor ∧
      ArtifactBytes.parse impact = .ok raw ∧ ImpactBytes.decode raw = .ok d ∧
      d.inputs = ImpactBytes.declarations ∧
      Executes ctx e d.suffix r s owner w.native prior successor.ledger ∧
      ImpactArtifact.run ctx e d r.ledger prior =
        some (start successor.ledger (SourceImpact.trace s owner w.native prior)) ∧
      Successor.Agrees r next owner s.d.caller successor.ledger ∧
      e.lookup "spenderId" = some (.bytes 32 s.d.caller) ∧
      outputs.lookup "caller" = some (.bytes 32 s.d.caller) := by
  obtain ⟨out, ok⟩ := prepared modulus loaded call source
  exact ⟨out, ok, FullSuccessor.checked_execution checked modulus encoded loaded ok call source
    plan base hash prior⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Forward
