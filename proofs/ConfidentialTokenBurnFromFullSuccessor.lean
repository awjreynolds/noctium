import proofs.ConfidentialTokenBurnFromEncodedCounter
import proofs.ConfidentialTokenBurnFromSourceFrame

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.FullSuccessor

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Term RecordKind)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintSupply (uint128Max)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState getMap getSupply epoch escrow encodeTree key)
open NativeEscrow (KeyAgreement)
open Randomizers (Params)
open ImpactOperands (environment)
open SourceImpact (Executes)
open NativeEscrow (start)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

private theorem old_keys (encoded : encodeState state = some r) :
    getMap state "encryptionKeys" key = some r.keys := by
  unfold encodeState at encoded
  obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_,keys,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  iterate 10
    obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  cases encoded
  exact keys

private theorem reencode {accounts counters : NativeEscrow.Entries} {n : DebitWitness.Amount}
    (encoded : encodeState state = some r) (frame : SourceFrame.Holds state next)
    (supply : next.cells.lookup "totalSupply" = some (.uint uint128Max n.val))
    (accountAt : getMap next "escrow" (encodeTree escrow) = some accounts)
    (counterAt : getMap next "escrowSpendEpochs" (encodeTree epoch) = some counters) :
    encodeState next = some { r with supply := n, accounts := accounts, epochs := counters } := by
  have old := SourceEncoding.sound encoded
  have keys : getMap next "encryptionKeys" key = some r.keys := by
    rw [← old_keys encoded]
    unfold getMap
    rw [frame.encryptionKeys]
  have amount : getSupply (next.cells.lookup "totalSupply") = some n := by
    rw [supply]
    simp [getSupply,n.isLt]
  unfold encodeState
  rw [frame.initialized,old.initialized,keys,amount,accountAt,counterAt,
    frame.balances,old.balances,frame.pending,old.pending,frame.memos,old.memos,
    frame.creditEpochs,old.credits,frame.name,old.name,frame.symbol,old.symbol,
    frame.decimals,old.decimals]
  rfl

private theorem vector {accounts counters : NativeEscrow.Entries} {n : DebitWitness.Amount}
    {final : Ledger} (frame : Successor.Frame r.ledger final)
    (supply : final[6]? = some (.cell (uint128Cell n.val)))
    (accountAt : final[7]? = some (.map accounts))
    (counterAt : final[8]? = some (.map counters)) :
    final = ({ r with supply := n, accounts := accounts, epochs := counters } : Roots).ledger := by
  apply List.ext_getElem?
  intro j
  by_cases h6 : j = 6
  · subst j; exact supply
  by_cases h7 : j = 7
  · subst j; exact accountAt
  by_cases h8 : j = 8
  · subst j; exact counterAt
  rw [frame.2 j h6 h7 h8]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 9 | 10 | 11 => rfl
  | 6 | 7 | 8 => contradiction
  | _ + 12 => rfl

/-- The same constructed witness satisfies the circuit and drives the
decoded Impact plan to the entire encoded source successor. -/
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
    ∃ raw d successor, encodeState next = some successor ∧
      ArtifactBytes.parse impact = .ok raw ∧ ImpactBytes.decode raw = .ok d ∧
      d.inputs = ImpactBytes.declarations ∧
      Executes ctx e d.suffix r s owner w.native prior successor.ledger ∧
      ImpactArtifact.run ctx e d r.ledger prior =
        some (start successor.ledger (SourceImpact.trace s owner w.native prior)) ∧
      Successor.Agrees r next owner s.d.caller successor.ledger ∧
      e.lookup "spenderId" = some (.bytes 32 s.d.caller) ∧
      outputs.lookup "caller" = some (.bytes 32 s.d.caller) := by
  intro a w e
  obtain ⟨sat,raw,d,final,parsed,decoded,inputs,exec,action,agrees,spender,caller⟩ :=
    SourceArtifact.checked_execution checked modulus encoded loaded ok call source plan base hash prior
  obtain ⟨accounts,accountSource,accountSlot⟩ :=
    EncodedEscrow.full_map checked modulus encoded loaded ok call source base exec
  obtain ⟨counters,counterSource,counterSlot⟩ :=
    EncodedCounter.full_map encoded loaded call source exec
  obtain ⟨_,_,supply,_⟩ := SourceRun.source_bounds modulus encoded loaded call source
  obtain ⟨n,atSource,atSlot⟩ := agrees.supply
  have same := (Value.uint.inj (Option.some.inj (atSource.symm.trans supply))).2
  subst n
  let amount : DebitWitness.Amount :=
    ⟨s.supply.val - i.amount.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.supply.isLt⟩
  have encodedNext := reencode (n := amount) encoded (SourceFrame.preserved source)
    supply accountSource counterSource
  have eq := vector (n := amount) agrees.frame atSlot accountSlot counterSlot
  subst final
  exact ⟨sat,raw,d,_,encodedNext,parsed,decoded,inputs,exec,action,agrees,spender,caller⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.FullSuccessor
