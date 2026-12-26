import proofs.ConfidentialTokenBurnFromStoredWrite

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Successor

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
open SourceImpact (Executes writtenLedger)
open ImpactOperands (environment matchesResults)
open NativeEscrow (Entries)
variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

def AtPath (xs : Ledger) (slot : Nat) (owner spender : List Nat) (v : Node) : Prop :=
  ∃ parents children, xs[slot]? = some (.map parents) ∧
    parents.lookup owner = some (.map children) ∧ children.lookup spender = some v

def Frame (xs ys : Ledger) : Prop :=
  ys.length = xs.length ∧ ∀ j, j ≠ 6 → j ≠ 7 → j ≠ 8 → ys[j]? = xs[j]?

structure Changed (r : Roots) (s : CompleteWitness.State) (owner : List Nat)
    (w : Assignment) (final : Ledger) : Prop where
  frame : Frame r.ledger final
  supply : final[6]? = some (.cell (uint128Cell ((w NativeSupply.current).val -
    (w NativeSupply.debit).val)))
  escrow : AtPath final 7 owner s.d.caller (.cell (.record .escrow (NativeEscrow.resultFields w)))
  epoch : AtPath final 8 owner s.d.caller (EpochInit.epochCell s.epochData.next.val)

private theorem at_head (items : Entries) (k : List Nat) (v : Node) :
    (updateAssoc k v items).lookup k = some v := by
  rw [updateAssoc,List.lookup_cons_self]

theorem changed {raw : Lean.Json} {w : Assignment} {prior : List Cell} {final : Ledger}
    (execution : Executes ctx env raw r s owner w prior final) :
    Changed r s owner w final := by
  obtain ⟨_,_,_,_,_,_,_,_,ys,parents,children,allowances,
    _,_,_,_,_,_,_,_,frame,_,_,_,_,_,_,_,_,_,rfl,_⟩ := execution
  have bound : 11 < ys.length := by
    have hit : ys[11]? = some (.frozenCell r.decimals) := frame.slots 11 (by decide)
    exact (List.getElem?_eq_some_iff.mp hit).choose
  have limit : ys.length ≤ 12 := by
    apply List.getElem?_eq_none_iff.mp
    rw [frame.slots 12 (by decide)]
    rfl
  have length : ys.length = 12 := by omega
  unfold writtenLedger SpendEpoch.advance
  refine ⟨⟨by simp only [List.length_set,length]; rfl,?_⟩,?_,?_,?_⟩
  · intro j h6 h7 h8
    rw [List.getElem?_set_ne (Ne.symm h6), List.getElem?_set_ne (Ne.symm h7),
      List.getElem?_set_ne (Ne.symm h8), frame.slots j h8]
  · exact List.getElem?_set_self (by simp [length])
  · unfold AtPath
    rw [List.getElem?_set_ne (by decide : 6 ≠ 7)]
    exact ⟨_,_,List.getElem?_set_self (by simp [length]),at_head _ _ _,at_head _ _ _⟩
  · unfold AtPath
    rw [List.getElem?_set_ne (by decide : 6 ≠ 8), List.getElem?_set_ne (by decide : 7 ≠ 8)]
    exact ⟨_,_,List.getElem?_set_self (by simp [length]),at_head _ _ _,at_head _ _ _⟩

/-- Agreement at the two selected map paths and the public cell.
The frame concerns the other nine modeled slots, not siblings within
the two updated maps. -/
structure Agrees (r : Roots) (next : LedgerState) (owner spender : List Nat)
    (final : Ledger) : Prop where
  frame : Frame r.ledger final
  supply : ∃ n, next.cells.lookup "totalSupply" = some (.uint uint128Max n) ∧
    final[6]? = some (.cell (uint128Cell n))
  escrow : ∃ fields : List Scalar, StoredRecord next owner spender (fields.map Fin.val) ∧
    AtPath final 7 owner spender (.cell (.record .escrow fields))
  epoch : ∃ n, EpochInitialization.Stored next owner spender (some n) ∧
    AtPath final 8 owner spender (EpochInit.epochCell n)

theorem source_agreement {raw : Lean.Json} (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next))
    (results : matchesResults outputs (params i owner req s) out = Bool.true)
    (matched : ImpactScheduleComparison.«matches» 5 raw NativeSupply.referencePlan = Bool.true)
    (base : Witness) (hash : Hash) (prior : List Cell) :
    let a := params i owner req s
    let w := build a out base
    FullCircuit.Satisfies ctx hash NativeProgram.expected w (streams a out base) ∧
    ∃ final, Executes ctx (environment a s outputs) raw r s owner w.native prior final ∧
      Agrees r next owner s.d.caller final := by
  intro a w
  obtain ⟨sat,_,_,_⟩ := EpochSuccess.source_complete checked modulus encoded loaded ok call run base hash
  obtain ⟨final,exec⟩ := SourceImpact.execute checked modulus encoded loaded ok call run results
    matched base hash prior
  have effect := changed exec
  obtain ⟨_,_,supply,_⟩ := SourceRun.source_bounds modulus encoded loaded call run
  obtain ⟨requested,epoch⟩ := EpochSuccess.source_counter encoded loaded call run
  have src := CompleteWitness.read_sound loaded
  have counterEq := (LedgerCounter.resolve_iff.mp src.epochData).next
  have b : DebitWitness.Bound i s.supply w := (SourceArguments.assigned checked a out base).debit
  refine ⟨sat, final, exec, effect.frame, ⟨_,supply,?_⟩,
    ⟨_,StoredWrite.source_write call run results,?_⟩, ⟨_,epoch,?_⟩⟩
  · have hit : final[6]? = some (.cell (uint128Cell ((w.native NativeSupply.current).val -
        (w.native NativeSupply.debit).val))) := effect.supply
    rw [b.supplyAt,b.amountAt] at hit
    exact hit
  · have hit := effect.escrow
    rw [ImpactOperands.result_wires checked] at hit
    exact hit
  · rw [requested,← counterEq]
    exact effect.epoch

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Successor
