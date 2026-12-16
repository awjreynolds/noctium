import proofs.ConfidentialTokenBurnFromMapUpdate
import proofs.ConfidentialTokenBurnFromSourceArtifact

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EncodedEscrow

open Noctium Verification NativeRelation ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenOutputFrame
open ConfidentialTokenMintImpactMachine
open SourceEncoding (encodeTree entries escrow Roots encodeState)
open NativeEscrow (Entries)
open EpochTrace (Frame)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {owner spender : List Nat} {fields : List Scalar} {r : Roots}

private def before := burnFromEntry.effects.zipIdx.take 32
private def after := burnFromEntry.effects.zipIdx.drop 33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem locate
    (ow : env.lookup "fromAddress" = some (.bytes 32 owner))
    (sp : env.lookup "spenderId" = some (.bytes 32 spender))
    (source : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    ∃ (e : EvalEnv) (input : LedgerState) (e' : EvalEnv) (updated : LedgerState),
      e.lookup "fromAddress" = some (.bytes 32 owner) ∧
      e.lookup "spenderId" = some (.bytes 32 spender) ∧
      input.trees.lookup "escrow" = state.trees.lookup "escrow" ∧
      runEffectWithEnv (mintEffectContext ctx) burnFromWrite e input = .ok (e',updated) ∧
      next.trees.lookup "escrow" = updated.trees.lookup "escrow" := by
  obtain ⟨values,circuit⟩ := circuit_success source
  obtain ⟨finalEnv,effects⟩ := burnFrom_effects ctx env values outputs state next circuit source
  obtain ⟨_,_,_,aligned,guarded,_⟩ := burnFrom_operations
  have full := entry_loop _ _ _ _ _ _ aligned guarded effects
  have shape : burnFromEntry.effects.zipIdx = before ++ (burnFromWrite,32) :: after := by
    with_unfolding_all rfl
  rw [shape] at full
  obtain ⟨⟨e,input⟩,first,tail⟩ := cut_loop _ _ _ _ _ _ full
  obtain ⟨⟨e',updated⟩,step,last⟩ := EpochTrace.cons tail
  have keep (n : String) {v : Value} (given : env.lookup n = some v)
      (safe : before.all (fun j => keepsBinding n j.1 && supportedGuard j.1
        (callerGuard burnFromEntry j.2)) = Bool.true) : e.lookup n = some v :=
    loop_keeps _ _ n v _ _ _ safe
      ((input_unshadowed ctx _ _ _ n circuit (by simp [given])).trans given) first
  refine ⟨e,input,e',updated,keep _ ow (by with_unfolding_all rfl),
    keep _ sp (by with_unfolding_all rfl),
    loop_keeps_tree _ _ "escrow" _ _ _ (by with_unfolding_all rfl) first,?_,
    loop_keeps_tree _ _ "escrow" _ _ _ (by with_unfolding_all rfl) last⟩
  rw [← write_action]
  exact step

private theorem written {src : SourceEncoding.Tree}
    (ow : env.lookup "fromAddress" = some (.bytes 32 owner))
    (sp : env.lookup "spenderId" = some (.bytes 32 spender))
    (atRoot : state.trees.lookup "escrow" = some (.map src))
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (stored : StoredRecord next owner spender (fields.map Fin.val)) :
    ∃ changed, next.trees.lookup "escrow" = some changed ∧
      (mint_semantics_helper% treeSet) (.map src) [.bytes 32 owner,.bytes 32 spender]
        (.composite (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
          ((fields.map Fin.val).map Value.native)) = some changed := by
  obtain ⟨e,input,e',updated,o,s,root,act,kept⟩ := locate ow sp source
  dsimp only [burnFromWrite,runEffectWithEnv] at act
  mint_peel_success act
  rename_i path evaluated
  have eq := escrow_path_eval o s evaluated
  subst path
  mint_peel_success act
  rw [root,atRoot] at act
  simp only at act
  split at act <;> try contradiction
  rename_i changed setAt
  cases act
  obtain ⟨parents,children,rfl,parent,child⟩ := written_escrow setAt
  have finalRoot : next.trees.lookup "escrow" = some (.map parents) :=
    kept.trans List.lookup_cons_self
  obtain ⟨ps,cs,atPs,atCs,old,_⟩ := stored
  cases LedgerValue.map.inj (Option.some.inj (finalRoot.symm.trans atPs))
  cases LedgerValue.map.inj (Option.some.inj (parent.symm.trans atCs))
  rw [← Option.some.inj (child.symm.trans old)]
  exact ⟨_,finalRoot,setAt⟩

private theorem original (encoded : encodeState state = some r) :
    ∃ src, state.trees.lookup "escrow" = some (.map src) ∧
      entries (encodeTree escrow) src = some r.accounts := by
  unfold encodeState at encoded
  obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨accounts,ok,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  iterate 8
    obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  cases encoded
  unfold SourceEncoding.getMap at ok
  obtain ⟨tr,root,tail⟩ := Option.bind_eq_some_iff.mp ok
  cases tr <;> try contradiction
  exact ⟨_,root,tail⟩

theorem encoded_write {children : Entries}
    (ow : env.lookup "fromAddress" = some (.bytes 32 owner))
    (sp : env.lookup "spenderId" = some (.bytes 32 spender))
    (ownerKey : byteKey owner = Bool.true) (spenderKey : byteKey spender = Bool.true)
    (encoded : encodeState state = some r) (found : r.accounts.lookup owner = some (.map children))
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (stored : StoredRecord next owner spender (fields.map Fin.val)) :
    SourceEncoding.getMap next "escrow" (encodeTree escrow) =
      some (updateAssoc owner (.map (updateAssoc spender (.cell (.record .escrow fields))
        children)) r.accounts) := by
  obtain ⟨src,root,initial⟩ := original encoded
  obtain ⟨changed,finalRoot,action⟩ := written ow sp root source stored
  have size : fields.length = 11 := by
    obtain ⟨_,_,_,_,_,count⟩ := stored
    simpa using count
  have result := MapUpdate.tree_write initial found ownerKey spenderKey
    (MapUpdate.escrow_value size) action
  unfold SourceEncoding.getMap
  rw [finalRoot]
  cases changed <;> try contradiction
  exact SourceEncoding.tree_iff.mp result

open CompleteWitness (params readState prepare build)
open ConfidentialTokenMintNativeMeaning (Witness)

theorem full_map {i : PrivateInputs.Inputs} {req : EpochWitness.Epoch}
    {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}
    {e : EvalEnv} {raw : Lean.Json} {prior : List Cell} {final : Ledger}
    (checked : CurveCircuit.check bytes = Bool.true) (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (source : burnFromEntry.run ctx env state = .ok (outputs,next))
    (base : Witness)
    (execution : SourceImpact.Executes ctx e raw r s owner
      (build (params i owner req s) out base).native prior final) :
    ∃ accounts, SourceEncoding.getMap next "escrow" (encodeTree escrow) = some accounts ∧
      final[7]? = some (.map accounts) := by
  have results := SourceArtifact.source_results checked modulus encoded loaded ok call source base
  have stored := StoredWrite.source_write call source results
  have inputs := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at inputs
  obtain ⟨ow,sp,_⟩ := inputs
  have src := CompleteWitness.read_sound loaded
  obtain ⟨_,_,_,_,_,_,_,_,ys,parents,children,allowances,
    _,_,_,_,_,_,_,found,frame,_,_,_,_,_,_,_,_,_,rfl,_⟩ := execution
  have result := encoded_write (owner := owner) (spender := s.d.caller) ow sp
    (CompleteWitness.digest_iff.mpr src.valid)
    (CompleteWitness.digest_iff.mpr src.identity.validCaller) encoded found source stored
  refine ⟨_,result,?_⟩
  have atSlot : ys[7]? = some (.map r.accounts) := frame.slots 7 (by decide)
  unfold SourceImpact.writtenLedger NativeEscrow.updated SpendEpoch.advance
  rw [List.getElem?_set_ne (by decide : 6 ≠ 7),ImpactOperands.result_wires checked]
  exact List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp atSlot).choose)

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EncodedEscrow
