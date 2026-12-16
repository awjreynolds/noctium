import proofs.ConfidentialTokenApproveBase
import proofs.ConfidentialTokenBurnFromEscrow

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace

/-- Absence requires a real escrow root. Either the owner has no entry or
the owner's map has no entry for this spender. -/
def NoAllowance (state : LedgerState) (owner spender : List Nat) : Prop :=
  ∃ owners, state.trees.lookup "escrow" = some (.map owners) ∧
    (owners.lookup (.bytes 32 owner) = none ∨
      ∃ spenders, owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
        spenders.lookup (.bytes 32 spender) = none)

namespace Previous

def ownerPath (line col : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, col⟩
    (.ref "accountId"))]

def allowancePath (line : Nat) : List PathKey :=
  ownerPath line 19 ++ [.mk (.bytes 32)
    (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, 40⟩ (.ref "spender"))]

def ownerMember : Effect := .memberPath "escrow" "ownerEscrowPresent" (ownerPath 829 19)
def createMap : Effect := .emptyMapPath "escrow" (ownerPath 831 21)
def spenderMember : Effect := .memberPath "escrow" "storedAllowancePresent" (allowancePath 834)

def creationGuard : Expr .bool :=
  .letE "_noctium_activity_guard_xxxxxxxxxxxxxxxxxxx" (.bool Bool.true)
    (.select (.ref "_noctium_activity_guard_xxxxxxxxxxxxxxxxxxx")
      (.eq (.ref "ownerEscrowPresent") (.bool Bool.false)) (.bool Bool.false))

def ownerEnv (present : _root_.Bool) (env : EvalEnv) : EvalEnv :=
  ("ownerEscrowPresent", .bool present) :: env

def allowanceEnv (present : _root_.Bool) (env : EvalEnv) : EvalEnv :=
  ("storedAllowancePresent", .bool present) :: env

private theorem approval_key {ctx : EvalContext} {env : EvalEnv} {span : SourceSpan}
    {name : String} {key : List Nat} {selected : Value}
    (input : env.lookup name = some (.bytes 32 key))
    (step : (do
      let value ← (Expr.disclose span (.ref name) : Expr (.bytes 32)).eval ctx env
      if !(mint_semantics_helper% canonical) ctx (.bytes 32) value then
        throw "noncanonical nested map key"
      pure (Value.pack (.bytes 32) value)) = (Except.ok selected : Except String Value)) :
    selected = .bytes 32 key := by
  simp only [Expr.eval, input, Value.as] at step
  split at step <;> try contradiction
  rename_i value h
  split at h <;> try contradiction
  cases h
  repeat' first | contradiction | split at step | simp only [pure_bind] at step
  cases step
  rfl

theorem allowance_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line : Nat} {owner spender : List Nat} {path : List Value}
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (success : (mint_semantics_helper% evaluatePath) ctx env (allowancePath line) = .ok path) :
    path = [.bytes 32 owner, .bytes 32 spender] := by
  change ([_, _] : List PathKey).mapM (m := Except String) _ = Except.ok path at success
  rw [List.mapM_cons] at success
  obtain ⟨head, step, rest⟩ := bind_ok success
  obtain ⟨tail, next, complete⟩ := bind_ok rest
  cases complete
  rw [List.mapM_cons] at next
  obtain ⟨second, secondStep, complete⟩ := bind_ok next
  change Except.ok [second] = Except.ok tail at complete
  cases complete
  rw [approval_key (ctx := ctx) ownerAt step, approval_key (ctx := ctx) spenderAt secondStep]

private theorem owner_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line col : Nat} {owner : List Nat} {path : List Value}
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (success : (mint_semantics_helper% evaluatePath) ctx env (ownerPath line col) = .ok path) :
    path = [.bytes 32 owner] := by
  change ([_] : List PathKey).mapM (m := Except String) _ = Except.ok path at success
  rw [List.mapM_cons] at success
  obtain ⟨head, step, complete⟩ := bind_ok success
  change Except.ok [head] = Except.ok path at complete
  cases complete
  rw [approval_key (ctx := ctx) ownerAt step]

private theorem owner_membership {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {owner : List Nat} (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (run : runEffectWithEnv ctx ownerMember env state = .ok (e,s)) :
    ∃ owners, state.trees.lookup "escrow" = some (.map owners) ∧
      e = ownerEnv (owners.lookup (.bytes 32 owner)).isSome env ∧ s = state := by
  simp only [ownerMember, runEffectWithEnv, bind_pure_comp] at run
  obtain ⟨path, hp, run⟩ := bind_ok run
  rw [owner_path_eval ownerAt hp] at run
  split at run <;> try contradiction
  rename_i root lookup
  obtain ⟨flag, membership, doneRun⟩ := bind_ok run
  cases doneRun
  cases root <;> cases membership
  exact ⟨_, lookup, rfl, rfl⟩

private theorem spender_membership {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {owner spender : List Nat} (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (run : runEffectWithEnv ctx spenderMember env state = .ok (e,s)) :
    ∃ owners spenders, state.trees.lookup "escrow" = some (.map owners) ∧
      owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
      e = allowanceEnv (spenders.lookup (.bytes 32 spender)).isSome env ∧ s = state := by
  simp only [spenderMember, runEffectWithEnv, bind_pure_comp] at run
  obtain ⟨path, hp, run⟩ := bind_ok run
  rw [allowance_path_eval ownerAt spenderAt hp] at run
  split at run <;> try contradiction
  rename_i root lookup
  obtain ⟨flag, membership, doneRun⟩ := bind_ok run
  cases doneRun
  cases root <;> try (cases membership; done)
  rename_i owners
  mint_unfold_semantics treeMember
  have oneKey : (mint_semantics_helper% treeLookup) (.map owners) [.bytes 32 owner] =
      owners.lookup (.bytes 32 owner) := by
    change (owners.lookup (.bytes 32 owner)).bind some = _
    simp
  simp only [List.length_cons, List.length_nil, List.take, oneKey] at membership
  cases childAt : owners.lookup (.bytes 32 owner) with
  | none => rw [childAt] at membership; contradiction
  | some child =>
    rw [childAt] at membership
    cases child <;> cases membership
    exact ⟨owners, _, lookup, childAt, rfl, rfl⟩

private theorem creation_guard (ctx : EvalContext) (env : EvalEnv) (present : _root_.Bool) :
    creationGuard.eval ctx (ownerEnv present env) = .ok (!present) := by
  cases present <;> simp [creationGuard, ownerEnv, Expr.eval, Value.as, List.lookup, Value.pack,
    Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

private theorem ensure_map {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {owner : List Nat} (present : _root_.Bool)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (run : (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
      (ownerEnv present env) state createMap (some creationGuard) = .ok (e,s)) :
    e = ownerEnv present env ∧
      (present = Bool.true → s = state) ∧
      (present = Bool.false → ∃ owners, s.trees.lookup "escrow" = some (.map owners) ∧
        owners.lookup (.bytes 32 owner) = some (.map [])) := by
  mint_unfold_semantics runGuardedEffectStep
  simp only [createMap, Option.isSome_some, ↓reduceIte, creation_guard] at run
  cases present
  case «true» =>
    cases run
    exact ⟨rfl, fun _ => rfl, by simp⟩
  case «false» =>
    change (((mint_semantics_helper% runGuardedActiveEffect) (mintEffectContext ctx)
      (ownerEnv Bool.false env) state createMap) >>= fun frame =>
        (pure (frame.1, frame.2) : Except String (EvalEnv × LedgerState))) = .ok (e,s) at run
    obtain ⟨⟨_, _⟩, active, finish⟩ := bind_ok run
    cases finish
    unfold createMap at active
    mint_unfold_semantics runGuardedActiveEffect
    obtain ⟨_, _, active⟩ := bind_ok active
    obtain ⟨path, pathRun, active⟩ := bind_ok active
    have account : (ownerEnv Bool.false env).lookup "accountId" = some (.bytes 32 owner) := by
      simpa [ownerEnv, List.lookup] using ownerAt
    rw [owner_path_eval account pathRun] at active
    obtain ⟨updated, changed, doneRun⟩ := bind_ok active
    cases doneRun
    mint_unfold_semantics resetMapAt
    simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at changed
    split at changed <;> try contradiction
    rename_i root lookup
    split at changed <;> try contradiction
    rename_i newRoot written
    cases root <;> cases written
    cases changed
    refine ⟨rfl, by simp, fun _ => ⟨_, List.lookup_cons_self, ?_⟩⟩
    have same : (Value.bytes 32 owner == Value.bytes 32 owner) = Bool.true := by
      change (32 == 32 && owner == owner) = Bool.true
      simp
    rw [updateAssoc, List.lookup_cons, same]

/-- Creating the parent before the second membership test never invents an
old allowance. A hit implies the lookup still uses the entering ledger. -/
theorem membership_result {ctx : EvalContext} {env a b c : EvalEnv}
    {state sa sb sc : LedgerState} {owner spender : List Nat}
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (ownerTest : runEffectWithEnv (mintEffectContext ctx) ownerMember env state = .ok (a,sa))
    (create : (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
      a sa createMap (some creationGuard) = .ok (b,sb))
    (allowanceTest : runEffectWithEnv (mintEffectContext ctx) spenderMember b sb = .ok (c,sc)) :
    ∃ hasOwner hasAllowance, c = allowanceEnv hasAllowance (ownerEnv hasOwner env) ∧
      (hasAllowance = Bool.true → sc = state) ∧
      (hasAllowance = Bool.false → NoAllowance state owner spender) := by
  obtain ⟨owners, root, rfl, rfl⟩ := owner_membership ownerAt ownerTest
  obtain ⟨rfl, same, created⟩ := ensure_map _ ownerAt create
  obtain ⟨after, spenders, afterRoot, ownerLookup, rfl, rfl⟩ :=
    spender_membership (owner := owner) (spender := spender)
      (by simpa [ownerEnv, List.lookup] using ownerAt)
      (by simpa [ownerEnv, List.lookup] using spenderAt) allowanceTest
  refine ⟨_, _, rfl, ?_⟩
  cases old : owners.lookup (.bytes 32 owner) with
  | none =>
    obtain ⟨emptyOwners, emptyAt, empty⟩ := created (by rw [old]; rfl)
    cases Option.some.inj (emptyAt.symm.trans afterRoot)
    cases Option.some.inj (ownerLookup.symm.trans empty)
    exact ⟨by simp [List.lookup], fun _ => ⟨_, root, .inl old⟩⟩
  | some child =>
    have eq := same (by rw [old]; rfl)
    rw [eq] at afterRoot
    exact ⟨fun _ => eq, fun h => ⟨_, afterRoot, .inr ⟨_, ownerLookup, by simpa using h⟩⟩⟩

end Previous
end OpenZeppelinPort.ConfidentialTokenApprove
