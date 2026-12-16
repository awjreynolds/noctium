import proofs.ConfidentialTokenBurnFromSourceImpact

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.StoredWrite

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Term RecordKind)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintSupply (mint_native_cons)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState)
open NativeEscrow (KeyAgreement)
open Randomizers (Params)
open ConfidentialTokenOutputFrame
open ConfidentialTokenMintSupply.MintTrace
open ImpactOperands (matchesResults outputNames nativeBindings)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

def leaf (n : String) := LedgerFieldExpr.mk .native (.ref n)

private theorem leaves {names : List String} {vs : List Scalar} {values : List Value}
    (size : names.length = vs.length)
    (given : ∀ pair ∈ nativeBindings names vs, env.lookup pair.1 = some pair.2)
    (ok : (names.map leaf).mapM ((mint_semantics_helper% evalLedgerField) ctx env) = .ok values) :
    values = (vs.map Fin.val).map Value.native := by
  induction names generalizing vs values with
  | nil => cases vs <;> cases size; cases ok; rfl
  | cons n ns ih =>
    cases vs with
    | nil => simp at size
    | cons v vs =>
      have named : env.lookup n = some (.native v.val) := given _ (List.mem_cons_self ..)
      obtain ⟨tail,rfl,rest⟩ := mint_native_cons ctx env n v.val (ns.map leaf) values named ok
      have tailOk := ih (vs := vs) (Nat.succ.inj size)
        (fun item mem => given item (List.mem_cons_of_mem _ mem)) rest
      rw [tailOk]; rfl

theorem at_write {updated : LedgerState} {after : EvalEnv} {vs : List Scalar} {spender : List Nat}
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (size : vs.length = 11)
    (given : ∀ pair ∈ nativeBindings outputNames vs, env.lookup pair.1 = some pair.2)
    (ok : runEffectWithEnv ctx burnFromWrite env state = .ok (after,updated)) :
    StoredRecord updated owner spender (vs.map Fin.val) := by
  dsimp only [burnFromWrite,runEffectWithEnv] at ok
  mint_peel_success ok
  rename_i path evaluated
  have eq := escrow_path_eval ownerAt spenderAt evaluated
  subst path
  mint_peel_success ok
  rename_i vs' fieldsAt
  have writtenFields := leaves (names := outputNames) (vs := vs)
    (show outputNames.length = vs.length from size.symm) given (values := vs') (ctx := ctx) fieldsAt
  subst vs'
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i changed written
  obtain ⟨parents,children,rfl,outer,inner⟩ := written_escrow written
  cases ok
  exact ⟨parents,children,List.lookup_cons_self,outer,inner,by simpa using size⟩

private theorem from_circuit {values returned : EvalEnv} {n : String} {v : Value}
    (circuit : burnFromEntry.circuit.run ctx env = .ok values)
    (declared : n ∈ outputNames)
    (seen : (values ++ returned).lookup n = some v) : values.lookup n = some v := by
  have names := output_names ctx env values _ (outputs_ok circuit)
  have schema : burnFromEntry.circuit.outputs.map Output.name =
      "result.spenderKeyX" :: "result.spenderKeyY" :: outputNames := by with_unfolding_all rfl
  have present : n ∈ values.map Prod.fst := by
    rw [names,schema]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ declared)
  rw [List.lookup_append] at seen
  cases h : values.lookup n with
  | none =>
    obtain ⟨item,mem,eq⟩ := List.mem_map.mp present
    exact False.elim ((bne_iff_ne.mp (List.lookup_eq_none_iff.mp h item mem)) eq.symm)
  | some value => rw [h] at seen; exact seen

theorem source_write {a : Params}
    (call : SourceArguments.check env a = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next))
    (results : matchesResults outputs a out = Bool.true) :
    StoredRecord next a.owner a.digests.caller ((ImpactOperands.result a out).map Fin.val) := by
  obtain ⟨values,returned,_,circuit,rfl,_⟩ :=
    read_checks_from_run 25 (by with_unfolding_all rfl) ctx env outputs state next run
  obtain ⟨_,effects⟩ := burnFrom_effects _ _ _ _ _ _ circuit run
  obtain ⟨before,input,after,updated,kept,act,trees⟩ :=
    burnFrom_write_frame _ _ _ _ _ _ burnFrom_write_shape effects
  rw [write_action] at act
  have args := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at args
  obtain ⟨fromAt,spenderAt,_⟩ := args
  have ow : env.lookup "fromAddress" = some (.bytes 32 a.owner) := fromAt
  have sp : env.lookup "spenderId" = some (.bytes 32 a.digests.caller) := spenderAt
  have found : ∀ pair ∈ nativeBindings outputNames (ImpactOperands.result a out),
      before.lookup pair.1 = some pair.2 := by
    intro pair mem
    have listed : pair.1 ∈ outputNames := (List.of_mem_zip mem).1
    have readAt := from_circuit circuit listed (ImpactOperands.matches_iff.mp results pair mem)
    apply kept _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed)) _
    simp [List.lookup_append,readAt]
  have written := at_write
    (kept _ (by decide) _ ((input_unshadowed ctx _ _ _ "fromAddress" circuit (by simp [ow])).trans ow))
    (kept _ (by decide) _ ((input_unshadowed ctx _ _ _ "spenderId" circuit (by simp [sp])).trans sp))
    rfl found act
  unfold StoredRecord at *
  rw [trees]
  exact written

end OpenZeppelinPort.ConfidentialTokenBurnFrom.StoredWrite
