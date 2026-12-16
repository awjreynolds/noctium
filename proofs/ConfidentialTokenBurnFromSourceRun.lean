import proofs.ConfidentialTokenBurnFromSourceEncoding

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceRun

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintSupply (uint128Max)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState)

variable {state next : LedgerState} {r : Roots} {env outputs : EvalEnv} {ctx : EvalContext}
  {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

theorem source_bounds (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.supply.val ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (s.supply.val - i.amount.val)) ∧
    outputs.lookup "caller" = some (.bytes 32 s.d.caller) := by
  have roots := SourceEncoding.sound encoded
  have src := CompleteWitness.read_sound loaded
  have supply := roots.supply
  rw [Option.some.inj (roots.nativeSupply.symm.trans src.supply)] at supply
  have inputs := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings, List.forall_mem_cons] at inputs
  obtain ⟨_,spender,_,_,_,_,_,_,cost,_,_,balance,_⟩ := inputs
  obtain ⟨who,n,v,_,binding,amountAt,valueAt,affords,_,fits,_,_,written,_⟩ :=
    burnFrom_checked_decrease ctx env outputs state next s.supply.val modulus supply
      (Nat.le_sub_one_of_lt s.supply.isLt) run
  have identity : env.lookup "spenderId" = some (.bytes 32 s.d.caller) := spender
  have costAt : env.lookup "value" = some (.uint uint128Max i.amount.val) := cost
  have balanceAt : env.lookup "$helper18" = some (.uint (2^248-1) i.balance.val) := balance
  cases Option.some.inj (amountAt.symm.trans balanceAt)
  cases Option.some.inj (valueAt.symm.trans costAt)
  exact ⟨affords, fits, written, burnFrom_returns_spender ctx env outputs state next
    s.d.caller identity run⟩

/-- A successful source operation discharges both affordability conditions.
Only the requested counter equality remains in the satisfaction criterion
after the call, encoding and oracle checks. -/
theorem circuit_iff (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) (base : Witness) (hash : Hash) :
    let a := params i owner req s
    let w := build a out base
    (FullCircuit.Satisfies ctx hash NativeProgram.expected w (streams a out base) ↔
      req.val = s.epochData.prior.getD 0 + 1) ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (w.native NativeSupply.result).val) ∧
    outputs.lookup "caller" = some (.bytes 32 s.d.caller) := by
  obtain ⟨balance, supply, written, caller⟩ := source_bounds modulus encoded loaded call run
  have b : DebitWitness.Bound i s.supply (build (params i owner req s) out base) :=
    (SourceArguments.assigned checked (params i owner req s) out base).debit
  have small : s.supply.val - i.amount.val < Field.modulus :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.supply.isLt) (by decide)
  dsimp only
  rw [b.supplyResult, scalar_no_wrap _ small]
  refine ⟨(CompleteWitness.ledger_iff checked modulus loaded ok base hash).trans ?_, written, caller⟩
  exact ⟨fun h => h.2.2, fun h => ⟨balance,supply,h⟩⟩

private theorem exact_fields {ns : List Nat} (small : ∀ n ∈ ns, n < Field.modulus) :
    (ns.map scalar).map Fin.val = ns := by
  rw [List.map_map]
  exact List.map_congr_left (l := ns) (g := id) (fun n hn => scalar_no_wrap _ (small n hn)) |>.trans
    (List.map_id _)

theorem input_record (checked : CurveCircuit.check bytes = Bool.true)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next))
    (out : CompleteWitness.Result) (base : Witness) :
    let w := build (params i owner req s) out base
    StoredRecord state owner s.d.caller ((EscrowRead.oldFields w.native).map Fin.val) ∧
    outputs.lookup "result.spenderKeyX" = some (.native (w.native Registration.sx).val) ∧
    outputs.lookup "result.spenderKeyY" = some (.native (w.native Registration.sy).val) := by
  intro w
  have b : RecordInputs.Bound s.record.data w :=
    (SourceArguments.assigned checked (params i owner req s) out base).record
  have roots := SourceEncoding.sound encoded
  have inputs := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings, List.forall_mem_cons] at inputs
  obtain ⟨fromAt,spenderAt,pk,_⟩ := inputs
  have fromKey : env.lookup "fromAddress" = some (.bytes 32 owner) := fromAt
  have spenderKey : env.lookup "spenderId" = some (.bytes 32 s.d.caller) := spenderAt
  obtain ⟨coords, stored⟩ := burnFrom_stored_record fromKey spenderKey run
  obtain ⟨small, children, parent, leaf⟩ := roots.escrow _ _ coords stored
  obtain ⟨sk, x, y, _, keyAt, _, sx, sy, _⟩ :=
    Registration.source_keys (ownerKey := RecordInputs.point s.record.data.ownerKey)
      fromKey spenderKey pk run roots.registration
  obtain ⟨keyRoot, _, _, registered, accountRoot, outer, inner⟩ :=
    LedgerRecord.wires (CompleteWitness.read_sound loaded).record b
  have keyEq : r.keys = s.record.keys := Node.map.inj (Option.some.inj keyRoot)
  have accountEq : r.accounts = s.record.accounts := Node.map.inj (Option.some.inj accountRoot)
  rw [keyEq] at keyAt
  rw [accountEq] at parent
  have childEq := Node.map.inj (Option.some.inj (parent.symm.trans outer))
  rw [childEq] at leaf
  have fieldsEq := (Cell.record.inj (Node.cell.inj (Option.some.inj (inner.symm.trans leaf)))).2
  have keysEq := (Cell.record.inj (Node.cell.inj (Option.some.inj (registered.symm.trans keyAt)))).2
  simp only [Registration.encodedKey, List.cons.injEq] at keysEq
  rw [fieldsEq, exact_fields small, keysEq.1, keysEq.2.1, scalar_no_wrap _ sx, scalar_no_wrap _ sy]
  exact ⟨stored,x,y⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceRun
