import proofs.ConfidentialTokenBurnFromEpochTrace

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochInitialization

open Noctium ConfidentialTokenMintSupply MintTrace EpochTrace

variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
  {owner spender : List Nat} {request : Nat} {owners spenders : Tree}
  {prior : Option Nat} {mid finish : Frame}

def counterValue (n : Nat) := LedgerValue.scalar (.uint maximum n)

def Stored (state : LedgerState) (owner spender : List Nat) (prior : Option Nat) : Prop :=
  ∃ owners spenders : Tree, state.trees.lookup name = some (.map owners) ∧
    owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
    spenders.lookup (.bytes 32 spender) = prior.map counterValue

private theorem owner_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line column : Nat} {account : List Nat} {path : List Value}
    (input : env.lookup "fromAddress" = some (.bytes 32 account))
    (success : (mint_semantics_helper% evaluatePath) ctx env (parentPath line column) =
      .ok path) :
    path = [.bytes 32 account] := by
  change ([_] : List PathKey).mapM (m := Except String) _ = Except.ok path at success
  rw [List.mapM_cons] at success
  obtain ⟨head, step, complete⟩ := bind_ok success
  simp only [Expr.eval, input, Value.as] at step
  change Except.ok [head] = Except.ok path at complete
  cases complete
  split at step <;> try contradiction
  rename_i value h
  split at h <;> try contradiction
  cases h
  repeat' first | contradiction | split at step | simp only [pure_bind] at step
  cases step
  rfl

theorem inserted (k : List Nat) (v : LedgerValue) (items : Tree) :
    (updateAssoc (.bytes 32 k) v items).lookup (.bytes 32 k) = some v := by
  have same : (Value.bytes 32 k == Value.bytes 32 k) = Bool.true := by
    change (32 == 32 && k == k) = Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

theorem parent (input : Inputs env owner spender request)
    (root : state.trees.lookup name = some (.map owners))
    (initial : (owners.lookup (.bytes 32 owner) = none ∧ prior = none) ∨
      ∃ children, owners.lookup (.bytes 32 owner) = some (.map children) ∧
        children.lookup (.bytes 32 spender) = prior.map counterValue)
    (tested : step ctx (env,state) (ownerTest,25) = .ok mid)
    (created : step ctx mid (create,26) = .ok finish) :
    Inputs finish.1 owner spender request ∧ Stored finish.2 owner spender prior := by
  rw [ownerTest_step] at tested
  simp only [ownerTest,runEffectWithEnv,root] at tested
  obtain ⟨path, evaluated, rest⟩ := bind_ok tested
  rw [owner_path_eval input.fromAt evaluated] at rest
  have membership : (mint_semantics_helper% treeMember) (.map owners) [.bytes 32 owner] =
      .ok (owners.lookup (.bytes 32 owner)).isSome := by rfl
  simp only [membership, Bind.bind, Except.bind, Pure.pure, Except.pure] at rest
  cases rest
  rw [create_step] at created
  rcases initial with ⟨missing,rfl⟩ | ⟨children,found,stored⟩
  · rw [missing] at created
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, create, runEffectWithEnv] at created
    obtain ⟨path,evaluated,rest⟩ := bind_ok created
    have h : (("spendEpochOwnerPresent",Value.bool Bool.false) :: env).lookup "fromAddress" =
        some (.bytes 32 owner) := input.fromAt
    rw [owner_path_eval h evaluated] at rest
    obtain ⟨s,changed,doneRun⟩ := bind_ok rest
    cases doneRun
    mint_unfold_semantics resetMapAt
    simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, root] at changed
    cases changed
    exact ⟨⟨input.fromAt,input.spenderAt,input.requested⟩,
      _,[],List.lookup_cons_self,inserted _ _ _,rfl⟩
  · rw [found] at created
    cases created
    exact ⟨⟨input.fromAt,input.spenderAt,input.requested⟩,owners,children,root,found,stored⟩

theorem child (input : Inputs env owner spender request)
    (initial : Stored state owner spender prior)
    (tested : step ctx (env,state) (spenderTest,27) = .ok mid)
    (created : step ctx mid (resetEpoch,28) = .ok finish) :
    Inputs finish.1 owner spender request ∧ Stored finish.2 owner spender (some (prior.getD 0)) := by
  obtain ⟨parents, children, root, parentAt, stored⟩ := initial
  rw [spenderTest_step] at tested
  simp only [spenderTest,runEffectWithEnv,root] at tested
  obtain ⟨path, evaluated, rest⟩ := bind_ok tested
  rw [escrow_path_eval input.fromAt input.spenderAt evaluated] at rest
  have membership : (mint_semantics_helper% treeMember) (.map parents)
      [.bytes 32 owner,.bytes 32 spender] = .ok (prior.map counterValue).isSome := by
    mint_unfold_semantics treeMember
    have oneKey : (mint_semantics_helper% treeLookup) (.map parents) [.bytes 32 owner] =
        some (.map children) := by
      change (parents.lookup (.bytes 32 owner)).bind some = _
      rw [parentAt]; rfl
    simp only [List.length_cons, List.length_nil, List.take, oneKey]
    rw [← stored]
    rfl
  simp only [membership, Bind.bind, Except.bind, Pure.pure, Except.pure] at rest
  cases rest
  rw [resetEpoch_step] at created
  cases prior with
  | some n =>
    cases created
    exact ⟨⟨input.fromAt,input.spenderAt,input.requested⟩,parents,children,root,parentAt,stored⟩
  | none =>
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false, resetEpoch,
      runEffectWithEnv,root] at created
    obtain ⟨path,evaluated,rest⟩ := bind_ok created
    let e := ("spendEpochPresent",Value.bool Bool.false) :: env
    have h : e.lookup "fromAddress" = some (.bytes 32 owner) := input.fromAt
    have k : e.lookup "spenderId" = some (.bytes 32 spender) := input.spenderAt
    rw [escrow_path_eval h k evaluated] at rest
    split at rest <;> try contradiction
    rename_i changed written
    cases rest
    obtain ⟨xs,ys,rfl,outer,inner⟩ := written_escrow written
    exact ⟨⟨input.fromAt,input.spenderAt,input.requested⟩,
      xs,ys,List.lookup_cons_self,outer,inner⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochInitialization
