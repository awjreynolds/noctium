import proofs.ConfidentialTokenBurnFromEncodedEscrow

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EncodedCounter

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open SourceEncoding (encodeTree entries epoch Roots encodeState getMap Tree)
open NativeEscrow (Entries)
open CompleteWitness (params readState)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {owner spender : List Nat} {r : Roots} {i : PrivateInputs.Inputs}
  {req : EpochWitness.Epoch} {s : CompleteWitness.State}

private theorem children {src : Tree} {dst : Entries}
    (ok : entries (encodeTree epoch) src = some dst) (owner : List Nat) :
    entries epoch (match src.lookup (.bytes 32 owner) with
        | some (.map xs) => xs
        | _ => []) =
      some (match dst.lookup owner with
        | some (.map xs) => xs
        | _ => []) := by
  have same := SourceEncoding.lookup ok owner
  cases h : src.lookup (.bytes 32 owner) with
  | none =>
    rw [h] at same
    have missing : none = dst.lookup owner := Option.some.inj same
    rw [← missing]
    rfl
  | some child =>
    obtain ⟨node,encoded,hit⟩ := SourceEncoding.present ok h
    cases child <;> try contradiction
    rename_i ts
    simp only [encodeTree] at encoded
    cases found : entries epoch ts with
    | none => rw [found] at encoded; contradiction
    | some xs =>
      rw [found] at encoded
      cases encoded
      rw [hit]

theorem put_eq {src : Tree} {dst : Entries} {n : Nat}
    (ok : entries (encodeTree epoch) src = some dst)
    (ow : byteKey owner = Bool.true) (sp : byteKey spender = Bool.true)
    (bound : n < 2^64) :
    entries (encodeTree epoch) (EpochInitialization.put src owner spender n) =
      some (PairFrame.put dst owner spender (EpochInit.epochCell n)) := by
  exact MapUpdate.update ok ow (SourceEncoding.tree_iff.mpr
    (MapUpdate.update (children ok owner) sp (MapUpdate.counter_value bound)))

theorem source (encoded : encodeState state = some r)
    (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    getMap next "escrowSpendEpochs" (encodeTree epoch) =
      PairFrame.overwrite r.ledger owner s.d.caller (EpochInit.epochCell s.epochData.next.val) := by
  have src := CompleteWitness.read_sound loaded
  obtain ⟨initial,nextEq⟩ := SourceEncoding.counter_source encoded src.epochData
  have given := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at given
  obtain ⟨ownerAt,spenderAt,_,_,_,_,_,epochAt,_⟩ := given
  have input : EpochTrace.Inputs env owner s.d.caller req.val := ⟨ownerAt,spenderAt,epochAt⟩
  obtain ⟨eq,_,_,ordered⟩ := EpochSuccess.ordered_advance input initial run
  obtain ⟨parents,root,mapped⟩ := (SourceEncoding.sound encoded).counters
  unfold EpochTrace.name at ordered
  rw [root,eq,← nextEq] at ordered
  unfold getMap
  rw [ordered]
  exact put_eq mapped (CompleteWitness.digest_iff.mpr src.valid)
    (CompleteWitness.digest_iff.mpr src.identity.validCaller) s.epochData.next.isLt

theorem full_map {e : EvalEnv} {raw : Lean.Json} {w : Assignment}
    {prior : List Cell} {final : Ledger}
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next))
    (execution : SourceImpact.Executes ctx e raw r s owner w prior final) :
    ∃ counters, getMap next "escrowSpendEpochs" (encodeTree epoch) = some counters ∧
      final[8]? = some (.map counters) := by
  obtain ⟨_,_,_,_,_,_,_,_,ys,parents,children,allowances,
    _,_,_,_,_,_,_,_,frame,root,outer,_,_,_,_,_,_,_,rfl,_⟩ := execution
  rw [source encoded loaded call run,← frame.ordered]
  unfold PairFrame.overwrite
  rw [root]
  refine ⟨PairFrame.put parents owner s.d.caller (EpochInit.epochCell s.epochData.next.val),rfl,?_⟩
  unfold SourceImpact.writtenLedger SpendEpoch.advance PairFrame.put
  rw [List.getElem?_set_ne (by decide : 6 ≠ 8), List.getElem?_set_ne (by decide : 7 ≠ 8),
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp root).choose, outer]
  rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EncodedCounter
