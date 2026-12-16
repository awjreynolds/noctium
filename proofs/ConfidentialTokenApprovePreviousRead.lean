import proofs.ConfidentialTokenApprovePreviousPath

namespace OpenZeppelinPort.ConfidentialTokenApprove.Previous

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenBurnFrom

def ownerFields := ["previousEscrow_ownerCtC1X", "previousEscrow_ownerCtC1Y",
  "previousEscrow_ownerCtC2X", "previousEscrow_ownerCtC2Y"]

private def escrowNames := ["previousEscrow_spenderCtC1X", "previousEscrow_spenderCtC1Y",
  "previousEscrow_spenderCtC2X", "previousEscrow_spenderCtC2Y"] ++ ownerFields ++
  ["previousEscrow_ownerMemoEphemeralX", "previousEscrow_ownerMemoEphemeralY",
   "previousEscrow_ownerMemoAmount"]

def escrowRead : Effect :=
  .readCompositePath "escrow" "previousEscrow" (allowancePath 836)
    (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
    (escrowNames.map fun name => (name, Ty.native))

def readGuard : Expr .bool := .eq (.ref "storedAllowancePresent") (.bool Bool.true)

def checkCoord (point field : String) (i : Nat) : Expr .bool :=
  .eq (.jubjubCoordinate (.ref point) i)
    (.select (.ref "storedAllowancePresent") (.ref field) (.native i))

def coordinateChecks : List Effect := [
  .require (checkCoord "previousOwnerC1" "previousEscrow_ownerCtC1X" 0),
  .require (checkCoord "previousOwnerC1" "previousEscrow_ownerCtC1Y" 1),
  .require (checkCoord "previousOwnerC2" "previousEscrow_ownerCtC2X" 0),
  .require (checkCoord "previousOwnerC2" "previousEscrow_ownerCtC2Y" 1)]

theorem active_read (ctx : EvalContext) (effect : Effect) (env : EvalEnv)
    (state : LedgerState) (kind : readCheck effect = Bool.true) :
    (mint_semantics_helper% runGuardedActiveEffect) ctx env state effect =
      runEffectWithEnv ctx effect env state := by
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  cases effect <;> simp only [readCheck, Bool.false_eq_true] at kind
  all_goals
    simp [Effect.writeTarget, runEffectWithEnv, Bind.bind, Except.bind]
    rfl

private theorem read_escrow {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {owner spender : List Nat}
    (ownerInput : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spender" = some (.bytes 32 spender))
    (success : runEffectWithEnv ctx escrowRead env state = .ok (e, s)) :
    ∃ owners spenders, ∃ coords : List Nat,
      state.trees.lookup "escrow" = some (.map owners) ∧
      owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
      spenders.lookup (.bytes 32 spender) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
        (coords.map Value.native)) ∧
      coords.length = 11 ∧ e = env ++ escrowNames.zip (coords.map Value.native) := by
  simp only [escrowRead, runEffectWithEnv, bind_pure_comp] at success
  obtain ⟨path, hp, success⟩ := bind_ok success
  rw [allowance_path_eval ownerInput spenderInput hp] at success
  split at success <;> try contradiction
  rename_i root rootLookup
  cases root <;> try contradiction
  rename_i owners
  have twoKeys : (mint_semantics_helper% treeLookup) (.map owners)
      [.bytes 32 owner, .bytes 32 spender] =
      (owners.lookup (.bytes 32 owner)).bind (fun child =>
        (mint_semantics_helper% treeLookup) child [.bytes 32 spender]) := rfl
  rw [twoKeys] at success
  cases ownerLookup : owners.lookup (.bytes 32 owner) with
  | none => rw [ownerLookup] at success; contradiction
  | some child =>
    rw [ownerLookup] at success
    cases child <;> try contradiction
    rename_i spenders
    have lastKey : (mint_semantics_helper% treeLookup) (.map spenders) [.bytes 32 spender] =
        spenders.lookup (.bytes 32 spender) := by
      change (spenders.lookup (.bytes 32 spender)).bind some = _
      simp
    simp only [Option.bind_some, lastKey] at success
    split at success <;> try contradiction
    rename_i found fields selected
    split at success <;> try contradiction
    rename_i matchesType
    have h := eq_of_beq matchesType
    subst found
    obtain ⟨added, bindings, doneRun⟩ := bind_ok success
    cases doneRun
    obtain ⟨coords, count, rfl, rfl⟩ := native_fields (names := escrowNames) bindings
    exact ⟨owners, spenders, coords, rootLookup, ownerLookup, selected, count, rfl⟩

private theorem guard_value (ctx : EvalContext) (env : EvalEnv) (flag : _root_.Bool) :
    readGuard.eval ctx (allowanceEnv flag env) = .ok flag := by
  cases flag <;> simp [readGuard, allowanceEnv, Expr.eval, Value.as, List.lookup,
    Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

private theorem guarded_read {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {flag : _root_.Bool}
    (run : (mint_semantics_helper% runGuardedEffectStep) ctx
      (allowanceEnv flag env) state escrowRead (some readGuard) = .ok (e,s)) :
    (∃ added, e = allowanceEnv flag env ++ added) ∧
      (flag = Bool.true → runEffectWithEnv ctx escrowRead (allowanceEnv flag env) state =
        .ok (e,s)) := by
  mint_unfold_semantics runGuardedEffectStep
  simp only [escrowRead, Option.isSome_some, ↓reduceIte, guard_value] at run
  cases flag
  case «false» =>
    cases run
    exact ⟨⟨_, rfl⟩, by simp⟩
  case «true» =>
    change (((mint_semantics_helper% runGuardedActiveEffect) ctx
      (allowanceEnv Bool.true env) state escrowRead) >>= fun frame =>
        (pure (frame.1, frame.2) : Except String (EvalEnv × LedgerState))) = .ok (e,s) at run
    obtain ⟨⟨_, _⟩, active, finish⟩ := bind_ok run
    cases finish
    rw [active_read _ _ _ _ rfl] at active
    refine ⟨?_, fun _ => active⟩
    simp only [escrowRead, runEffectWithEnv, bind_pure_comp] at active
    repeat' first | contradiction | mint_peel_success active | split at active
    exact ⟨_, rfl⟩

private theorem coordinate {ctx : EvalContext} {env : EvalEnv}
    {point field : String} {p : Nat × Nat} {i : Nat} {flag : _root_.Bool}
    (pointAt : env.lookup point = some (.jubjubPoint p.1 p.2))
    (flagAt : env.lookup "storedAllowancePresent" = some (.bool flag))
    (checked : (checkCoord point field i).eval ctx env = .ok Bool.true) :
    ∃ n, env.lookup field = some (.native n) ∧
      (if i = 0 then p.1 else p.2) = (if flag then n else i) := by
  unfold checkCoord at checked
  rw [Expr.eval] at checked
  obtain ⟨coord, left, checked⟩ := bind_ok checked
  obtain ⟨selected, right, checked⟩ := bind_ok checked
  rw [Expr.eval] at left
  obtain ⟨q, input, left⟩ := bind_ok left
  have eq := refPoint input pointAt
  subst q
  rw [Expr.eval] at right
  obtain ⟨b, flagRead, right⟩ := bind_ok right
  obtain ⟨n, fieldRead, right⟩ := bind_ok right
  obtain ⟨fallback, literal, right⟩ := bind_ok right
  have bEq : b = flag := by
    simp only [Expr.eval, flagAt, Value.as] at flagRead
    cases flagRead
    rfl
  subst b
  rw [Expr.eval] at literal
  split at literal <;> try contradiction
  cases literal
  cases right
  simp only [sameValue_native_eq, Pure.pure, Except.pure, Except.ok.injEq, beq_iff_eq] at checked
  refine ⟨n, ref_ok fieldRead, ?_⟩
  rcases i with _ | _ | i <;> cases left <;> exact checked

private theorem stored_points {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {owner spender : List Nat} {a b c d : Nat}
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (fresh : ∀ name ∈ ownerFields, env.lookup name = none)
    (aAt : e.lookup "previousEscrow_ownerCtC1X" = some (.native a))
    (bAt : e.lookup "previousEscrow_ownerCtC1Y" = some (.native b))
    (cAt : e.lookup "previousEscrow_ownerCtC2X" = some (.native c))
    (dAt : e.lookup "previousEscrow_ownerCtC2Y" = some (.native d))
    (run : runEffectWithEnv ctx escrowRead env state = .ok (e,s)) :
    OwnerEscrow state owner spender (a,b) (c,d) := by
  obtain ⟨owners, spenders, coords, root, account, selected, count, rfl⟩ :=
    read_escrow ownerAt spenderAt run
  rcases coords with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨x, rest⟩⟩⟩⟩ <;> simp at count
  rcases rest with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, memo⟩⟩⟩⟩ <;> simp at count
  have copied (name : String) (listed : name ∈ ownerFields) (value : Nat)
      (found : (env ++ escrowNames.zip
        ((u :: v :: w :: x :: i :: j :: k :: l :: memo).map Value.native)).lookup name =
          some (.native value)) :
      (escrowNames.zip ((u :: v :: w :: x :: i :: j :: k :: l :: memo).map Value.native)).lookup
        name = some (.native value) := by
    simpa [List.lookup_append, fresh name listed] using found
  have x1 : i = a := Value.native.inj (Option.some.inj (copied _ (by decide) _ aAt))
  have y1 : j = b := Value.native.inj (Option.some.inj (copied _ (by decide) _ bAt))
  have x2 : k = c := Value.native.inj (Option.some.inj (copied _ (by decide) _ cAt))
  have y2 : l = d := Value.native.inj (Option.some.inj (copied _ (by decide) _ dAt))
  subst i j k l
  exact ⟨owners, spenders, [.native u, .native v, .native w, .native x], memo.map Value.native,
    root, account, selected, rfl, by simp [count]⟩

theorem previous_result {ctx : EvalContext} {env e : EvalEnv} {state current s : LedgerState}
    {owner spender : List Nat} {one two : Nat × Nat} {flag : _root_.Bool}
    {after : EvalEnv × LedgerState}
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (oneAt : env.lookup "previousOwnerC1" = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup "previousOwnerC2" = some (.jubjubPoint two.1 two.2))
    (fresh : ∀ name ∈ ownerFields, env.lookup name = none)
    (existing : flag = Bool.true → current = state)
    (missing : flag = Bool.false → NoAllowance state owner spender)
    (record : (mint_semantics_helper% runGuardedEffectStep) ctx
      (allowanceEnv flag env) current escrowRead (some readGuard) = .ok (e,s))
    (checks : runEffectsWithEnv ctx coordinateChecks e s = .ok after) :
    OwnerEscrow state owner spender one two ∨
      NoAllowance state owner spender ∧ one = (0,1) ∧ two = (0,1) := by
  obtain ⟨⟨added, rfl⟩, readWhen⟩ := guarded_read record
  unfold coordinateChecks at checks
  obtain ⟨g1, checks⟩ := require_input checks
  obtain ⟨g2, checks⟩ := require_input checks
  obtain ⟨g3, checks⟩ := require_input checks
  obtain ⟨g4, _⟩ := require_input checks
  have flagAt : (allowanceEnv flag env ++ added).lookup "storedAllowancePresent" =
      some (.bool flag) := rfl
  have p1 : (allowanceEnv flag env ++ added).lookup "previousOwnerC1" =
      some (.jubjubPoint one.1 one.2) := by simp [List.lookup_append, allowanceEnv, List.lookup, oneAt]
  have p2 : (allowanceEnv flag env ++ added).lookup "previousOwnerC2" =
      some (.jubjubPoint two.1 two.2) := by simp [List.lookup_append, allowanceEnv, List.lookup, twoAt]
  obtain ⟨a, aAt, ax⟩ := coordinate p1 flagAt g1
  obtain ⟨b, bAt, by'⟩ := coordinate p1 flagAt g2
  obtain ⟨c, cAt, cx⟩ := coordinate p2 flagAt g3
  obtain ⟨d, dAt, dy⟩ := coordinate p2 flagAt g4
  cases flag
  case «false» =>
    exact .inr ⟨missing rfl, Prod.ext ax by', Prod.ext cx dy⟩
  case «true» =>
    left
    have first : one = (a,b) := Prod.ext ax by'
    have second : two = (c,d) := Prod.ext cx dy
    rw [first, second, ← existing rfl]
    refine stored_points (by simpa [allowanceEnv, List.lookup] using ownerAt)
      (by simpa [allowanceEnv, List.lookup] using spenderAt) ?_ aAt bAt cAt dAt (readWhen rfl)
    intro name listed
    have original := fresh name listed
    simp only [ownerFields, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> exact original

end OpenZeppelinPort.ConfidentialTokenApprove.Previous
