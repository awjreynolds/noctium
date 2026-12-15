import proofs.ConfidentialTokenMintFrame

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

/-- Interpret an account in one of the contract's address-indexed maps. -/
def mintAccountLookup (state : LedgerState) (name : String) (account : List Nat) :
    Option LedgerValue := do
  let .map entries ← state.trees.lookup name | none
  entries.lookup (.bytes 32 account)

/-- A mint prefix may reorder tree entries. Outside the three named trees
the whole root is unchanged. Inside them every other account is unchanged. -/
structure MintAccountFrame (recipient : List Nat) (before after : LedgerState) : Prop where
  outsideTrees : {after with trees := before.trees} = before
  otherTrees : ∀ name, name ≠ "pending" → name ≠ "memos" → name ≠ "creditEpochs" →
    after.trees.lookup name = before.trees.lookup name
  otherAccounts : ∀ name account, account ≠ recipient →
    mintAccountLookup after name account = mintAccountLookup before name account

private theorem unchanged (recipient : List Nat) (state : LedgerState) :
    MintAccountFrame recipient state state :=
  ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem compose {recipient : List Nat} {a b c : LedgerState}
    (first : MintAccountFrame recipient a b) (second : MintAccountFrame recipient b c) :
    MintAccountFrame recipient a c := by
  refine ⟨?_, fun n p m e => (second.otherTrees n p m e).trans (first.otherTrees n p m e),
    fun n k h => (second.otherAccounts n k h).trans (first.otherAccounts n k h)⟩
  exact (congrArg (fun s : LedgerState => {s with trees := a.trees}) second.outsideTrees).trans
    first.outsideTrees

private theorem lookup_other {α β : Type} [BEq α] (key query : α) (value : β)
    (entries : List (α × β))
    (equal : ∀ item, (item == key) = _root_.Bool.true → item = key)
    (different : (query == key) = _root_.Bool.false) :
    (updateAssoc key value entries).lookup query = entries.lookup query := by
  simp only [updateAssoc, List.lookup_cons, different]
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨item, x⟩ := head
    rw [List.filter_cons]
    cases test : item == key with
    | «true» =>
      have same := equal _ test
      subst item
      simpa only [different, test, List.lookup_cons, _root_.Bool.not_true,
        _root_.Bool.false_eq_true, ite_false] using ih
    | «false» =>
      simp only [_root_.Bool.not_false, ite_true, List.lookup_cons, ih]

private theorem account_write (recipient : List Nat) (before : LedgerState)
    (name : String) (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (entries : List (Value × LedgerValue)) (payload : LedgerValue)
    (found : before.trees.lookup name = some (.map entries)) :
    MintAccountFrame recipient before
      {before with trees :=
        updateAssoc name (.map (updateAssoc (.bytes 32 recipient) payload entries)) before.trees} := by
  have other (n : String) (h : n ≠ name) :=
    lookup_other name n (LedgerValue.map (updateAssoc (.bytes 32 recipient) payload entries))
      before.trees (fun _ => eq_of_beq) (beq_false_of_ne h)
  refine ⟨rfl, ?_, ?_⟩
  · intro n p m e
    apply other
    rintro rfl
    exact allowed.elim p (fun h => h.elim m e)
  · intro n k h
    unfold mintAccountLookup
    by_cases same : n = name
    · subst n
      rw [found]
      simp only [updateAssoc, List.lookup_cons, beq_self_eq_true, Option.bind, Bind.bind]
      apply lookup_other
      · intro item eq
        cases item <;> try (cases eq; done)
        rename_i length bytes
        change ((length == 32) && (bytes == recipient)) = _root_.Bool.true at eq
        simp only [_root_.Bool.and_eq_true, beq_iff_eq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        rfl
      · change (k == recipient) = _root_.Bool.false
        exact beq_false_of_ne h
    · dsimp only
      rw [other n same]

private def recipientKey : List PathKey → _root_.Bool
  | [.mk (.bytes 32) (.disclose _ (.ref arg))] => arg == "recipient"
  | _ => _root_.Bool.false

private theorem evaluated_recipient (ctx : EvalContext) (env : EvalEnv) (recipient : List Nat)
    (keys : List PathKey) (evaluated : List Value)
    (binding : env.lookup "recipient" = some (.bytes 32 recipient))
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% evaluatePath) ctx env keys = .ok evaluated) :
    evaluated = [.bytes 32 recipient] := by
  unfold recipientKey at key
  split at key
  · rename_i span arg
    have argName := eq_of_beq key
    subst arg
    change List.mapM (fun (k : PathKey) => match k with
      | .mk ty expression => do
        let value ← expression.eval ctx env
        if !(mint_semantics_helper% canonical) ctx ty value then throw "noncanonical nested map key"
        pure (Value.pack ty value))
      [.mk (.bytes 32) (.disclose span (.ref "recipient"))] =
        (Except.ok evaluated : Except String (List Value)) at success
    rw [List.mapM_cons, List.mapM_nil] at success
    dsimp only at success
    simp only [Expr.eval, binding, Value.as, Value.pack, pure_bind] at success
    by_cases valid : (32 == 32 && recipient.length == 32 &&
        recipient.all (fun x => decide (x ≤ 255))) = _root_.Bool.true
    · simp only [valid, ite_true] at success
      cases canonical : (mint_semantics_helper% canonical) ctx (.bytes 32) recipient <;>
        simp only [canonical, _root_.Bool.not_false, _root_.Bool.not_true,
          _root_.Bool.false_eq_true, ite_false, ite_true, pure_bind] at success <;>
        cases success
      rfl
    · simp only [valid] at success
      cases success
  · contradiction

private def admissible : Effect → _root_.Bool
  | .readCell _ dest _ | .counterRead _ dest _ | .memberPath _ dest _ => dest != "recipient"
  | .require .. => _root_.Bool.true
  | .readCompositePath _ _ _ _ destinations =>
      destinations.all (fun destination => destination.1 != "recipient")
  | .listReset name keys | .listPushFront name keys .. =>
      name == "memos" && recipientKey keys
  | .counterReset name keys | .counterAdjust name keys .. =>
      name == "creditEpochs" && recipientKey keys
  | .writeCompositePath name keys .. => name == "pending" && recipientKey keys
  | _ => _root_.Bool.false

private theorem prefix_admissible : mintPrefixEffects.all admissible = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem tree_write (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (recipient : List Nat) (name : String) (keys : List PathKey) (evaluated : List Value)
    (root payload updated : LedgerValue)
    (binding : env.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (path : (mint_semantics_helper% evaluatePath) ctx env keys = .ok evaluated)
    (found : state.trees.lookup name = some root)
    (wrote : (mint_semantics_helper% treeSet) root evaluated payload = some updated) :
    MintAccountFrame recipient state
      {state with trees := updateAssoc name updated state.trees} := by
  rw [evaluated_recipient ctx env recipient keys evaluated binding key path] at wrote
  cases root <;> try (cases wrote; done)
  rename_i entries
  change some (LedgerValue.map (updateAssoc (.bytes 32 recipient) payload entries)) =
    some updated at wrote
  cases wrote
  exact account_write recipient state name allowed entries payload found

private theorem account_lookup_cons_fresh (recipient destination : String) (value : Value)
    (env : EvalEnv) (fresh : destination ≠ recipient) :
    ((destination, value) :: env).lookup recipient = env.lookup recipient := by
  rw [List.lookup_cons, beq_false_of_ne fresh.symm]

private theorem account_except_bind_ok {α β : Type} (first : Except String α)
    (rest : α → Except String β) (final : β)
    (success : (first >>= rest) = .ok final) :
    ∃ value, first = .ok value ∧ rest value = .ok final := by
  cases first <;> simp_all [Bind.bind, Except.bind]

private theorem account_mapM_lookup_none {α : Type} (recipient : String) (items : List α)
    (evaluate : α → Except String (String × Value)) (bindings : EvalEnv)
    (fresh : ∀ item, item ∈ items → ∀ binding, evaluate item = .ok binding →
      binding.1 ≠ recipient)
    (success : items.mapM evaluate = .ok bindings) :
    bindings.lookup recipient = none := by
  induction items generalizing bindings with
  | nil => cases success; rfl
  | cons head tail ih =>
    rw [List.mapM_cons] at success
    obtain ⟨binding, bindingEval, rest⟩ := account_except_bind_ok _ _ _ success
    obtain ⟨restBindings, restEval, doneEval⟩ := account_except_bind_ok _ _ _ rest
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at doneEval
    rw [← doneEval]
    rw [account_lookup_cons_fresh recipient binding.1 binding.2 _
      (fresh head List.mem_cons_self binding bindingEval)]
    exact ih restBindings (fun item membership =>
      fresh item (List.mem_cons_of_mem head membership)) restEval

private theorem account_record_bindings_fresh (recipient : String) (ctx : EvalContext)
    (destinations : List (String × Ty)) (values : List Value)
    (typeError canonicalError : String) (bindings : EvalEnv)
    (fresh : destinations.all (fun destination => destination.1 != recipient) = _root_.Bool.true)
    (result : (mint_semantics_helper% checkedRecordBindings) ctx destinations values
      typeError canonicalError = .ok bindings) :
    bindings.lookup recipient = none := by
  change (if (values.length == destinations.length) = _root_.Bool.true then
      (destinations.zip values).mapM _ else Except.error typeError) = .ok bindings at result
  split at result
  · refine account_mapM_lookup_none recipient _ _ _ ?_ result
    intro ⟨⟨destination, ty⟩, raw⟩ membership binding bindingEval
    have destinationMember : (destination, ty) ∈ destinations :=
      (List.of_mem_zip membership).1
    dsimp only at bindingEval
    split at bindingEval
    · split at bindingEval
      · cases bindingEval
        exact bne_iff_ne.mp (List.all_eq_true.mp fresh _ destinationMember)
      · contradiction
    · contradiction
  · contradiction

private theorem account_default_bindings_fresh (recipient : String)
    (destinations : List (String × Ty)) (bindings : EvalEnv)
    (fresh : destinations.all (fun destination => destination.1 != recipient) = _root_.Bool.true)
    (result : (mint_semantics_helper% defaultBindings) destinations = .ok bindings) :
    bindings.lookup recipient = none := by
  change destinations.mapM (fun (destination, ty) => do
    pure (destination, ← defaultValue ty)) = .ok bindings at result
  apply account_mapM_lookup_none recipient _ _ _ ?_ result
  intro ⟨destination, ty⟩ membership binding bindingEval
  obtain ⟨value, _, doneEval⟩ := account_except_bind_ok _ _ _ bindingEval
  change Except.ok (destination, value) = Except.ok binding at doneEval
  cases doneEval
  exact bne_iff_ne.mp (List.all_eq_true.mp fresh _ membership)

private theorem account_lookup_append_fresh (env added : EvalEnv) (recipient : String)
    (fresh : added.lookup recipient = none) :
    (env ++ added).lookup recipient = env.lookup recipient := by
  rw [List.lookup_append, fresh]
  cases env.lookup recipient <;> rfl

private abbrev AccountState := EvalEnv × LedgerState

private def steppedState : ForInStep AccountState → AccountState
  | .done frame | .yield frame => frame

private theorem account_map_success {α β : Type} (mapper : α → β)
    {action : Except String α} {final : β}
    (success : (mapper <$> action) = .ok final) :
    ∃ value, action = .ok value ∧ mapper value = final := by
  cases action with
  | error message => cases success
  | ok value => exact ⟨value, rfl, Except.ok.inj success⟩

private theorem account_readCell_success_shape (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name destination : String) (ty : Ty)
    (result : EvalEnv × LedgerState)
    (success : runEffectWithEnv ctx (.readCell name destination ty) env state = .ok result) :
    ∃ value, result = ((destination, Value.pack ty value) :: env, state) := by
  dsimp [runEffectWithEnv] at success
  repeat' first
    | (simp_all [Except.bind, Bind.bind, Pure.pure, Except.pure]; done)
    | (cases success; exact ⟨_, rfl⟩)
    | split at success

private theorem account_readCell_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name destination : String)
    (ty : Ty) (guard : Option (Expr .bool))
    (fresh : destination ≠ "recipient")
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.readCell name destination ty) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases guard with
  | none =>
    rw [runGuardedEffectStep_unguarded_readCell] at success
    rw [runEffectsWithEnv_singleton_no_writeTarget ctx
      (.readCell name destination ty) frame.1 frame.2 rfl] at success
    obtain ⟨value, rfl⟩ := account_readCell_success_shape ctx frame.1 frame.2
      name destination ty after success
    constructor
    · simp only [List.lookup_cons, beq_false_of_ne fresh.symm, binding]
    · exact unchanged _ _
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Except.bind, Bind.bind] at success
    | ok activeValue =>
      cases activeValue with
      | «true» =>
        rw [(mint_semantics_helper% runGuardedEffectStep_active_readCell)
          _ _ _ _ _ _ condition active] at success
        rw [(mint_semantics_helper% runGuardedActiveEffect_readCell)] at success
        obtain ⟨value, rfl⟩ := account_readCell_success_shape ctx frame.1 frame.2
          name destination ty after success
        constructor
        · simp only [List.lookup_cons, beq_false_of_ne fresh.symm, binding]
        · exact unchanged _ _
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp only [active, Bool.false_eq_true, ite_false, Except.bind, Bind.bind] at success
        cases defaultResult : defaultValue ty with
        | error message => simp [defaultResult] at success
        | ok value =>
          simp [defaultResult, Pure.pure, Except.pure] at success
          cases success
          constructor
          · simp only [List.lookup_cons, beq_false_of_ne fresh.symm, binding]
          · exact unchanged _ _

private theorem account_require_success_same (ctx : EvalContext) (frame after : AccountState)
    (condition : Expr .bool)
    (success : runEffectWithEnv ctx (.require condition) frame.1 frame.2 = .ok after) :
    after = frame := by
  dsimp [runEffectWithEnv] at success
  cases evaluated : condition.eval ctx frame.1 with
  | error message => simp [evaluated, Bind.bind, Except.bind] at success
  | ok active =>
    cases active <;>
      simp [evaluated, Bind.bind, Except.bind, Pure.pure, Except.pure] at success <;>
      cases success <;> rfl

private theorem account_memberPath_active_shape (ctx : EvalContext) (frame after : AccountState)
    (name destination : String) (keys : List PathKey)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.memberPath name destination keys) = .ok after) :
    ∃ value, after = ((destination, .bool value) :: frame.1, frame.2) := by
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
  | error message => simp [path, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
  | ok evaluated =>
    cases rootLookup : frame.2.trees.lookup name with
    | none => simp [path, rootLookup, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
    | some root =>
      cases memberResult : (mint_semantics_helper% treeMember) root evaluated with
      | error message =>
        simp [path, rootLookup, memberResult, Except.bind, Bind.bind,
          Pure.pure, Except.pure] at success
      | ok value =>
        refine ⟨value, ?_⟩
        simp [path, rootLookup, memberResult, Except.bind, Bind.bind,
          Pure.pure, Except.pure] at success
        cases success
        rfl

private theorem account_memberPath_step_shape (ctx : EvalContext) (frame after : AccountState)
    (name destination : String) (keys : List PathKey) (guard : Option (Expr .bool))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.memberPath name destination keys) guard = .ok after) :
    ∃ value, after = ((destination, .bool value) :: frame.1, frame.2) := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact account_memberPath_active_shape ctx frame after name destination keys success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Effect.writeTarget, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2 (.memberPath name destination keys) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          obtain ⟨memberValue, shape⟩ := account_memberPath_active_shape ctx frame result
            name destination keys activeResult
          refine ⟨memberValue, ?_⟩
          cases result with
          | mk resultEnv resultState =>
            injection shape with envEq stateEq
            cases envEq
            cases stateEq
            rfl
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Effect.writeTarget, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases success
        exact ⟨_root_.Bool.false, rfl⟩

private theorem account_counterRead_active_shape (ctx : EvalContext) (frame after : AccountState)
    (name destination : String) (keys : List PathKey)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.counterRead name destination keys) = .ok after) :
    ∃ value, after = ((destination, .uint (2 ^ 64 - 1) value) :: frame.1, frame.2) := by
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
  | error message => simp [path, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
  | ok evaluated =>
    cases rootLookup : frame.2.trees.lookup name with
    | none => simp [path, rootLookup, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
    | some root =>
      cases counterResult : (mint_semantics_helper% counterValueAt) ctx root evaluated with
      | error message =>
        simp [path, rootLookup, counterResult, Except.bind, Bind.bind,
          Pure.pure, Except.pure] at success
      | ok value =>
        refine ⟨value, ?_⟩
        simp [path, rootLookup, counterResult, Except.bind, Bind.bind,
          Pure.pure, Except.pure] at success
        cases success
        rfl

private theorem account_counterRead_step_shape (ctx : EvalContext) (frame after : AccountState)
    (name destination : String) (keys : List PathKey) (guard : Option (Expr .bool))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.counterRead name destination keys) guard = .ok after) :
    ∃ value, after = ((destination, .uint (2 ^ 64 - 1) value) :: frame.1, frame.2) := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact account_counterRead_active_shape ctx frame after name destination keys success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2 (.counterRead name destination keys) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          obtain ⟨counterValue, shape⟩ := account_counterRead_active_shape ctx frame result
            name destination keys activeResult
          refine ⟨counterValue, ?_⟩
          cases result with
          | mk resultEnv resultState =>
            injection shape with envEq stateEq
            cases envEq
            cases stateEq
            rfl
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases success
        exact ⟨0, rfl⟩

private theorem account_counterAdjust_active_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (subtract : _root_.Bool)
    (amount : Expr (.uint (2 ^ 32 - 1)))
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.counterAdjust name keys subtract amount) = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  mint_unfold_semantics runGuardedActiveEffect
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx frame.2
      (.counterAdjust name keys subtract amount) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases rootLookup : frame.2.trees.lookup name with
      | none => simp [preflight, path, rootLookup, Except.bind, Bind.bind] at success
      | some root =>
        cases counterResult : (mint_semantics_helper% counterValueAt) ctx root evaluated with
        | error message => simp [preflight, path, rootLookup, counterResult,
            Except.bind, Bind.bind] at success
        | ok current =>
          cases amountResult : amount.eval ctx frame.1 with
          | error message => simp [preflight, path, rootLookup, counterResult,
              amountResult, Except.bind, Bind.bind] at success
          | ok amountValue =>
            cases adjusted : (mint_semantics_helper% adjustCounter) current amountValue subtract with
            | error message => simp [preflight, path, rootLookup, counterResult,
                amountResult, adjusted, Except.bind, Bind.bind] at success
            | ok nextValue =>
              cases updated : (mint_semantics_helper% treeSet) root evaluated
                  (.scalar (.uint (2 ^ 64 - 1) nextValue)) with
              | none => simp [preflight, path, rootLookup, counterResult,
                  amountResult, adjusted, updated, Except.bind, Bind.bind] at success
              | some nextTree =>
                simp [preflight, path, rootLookup, counterResult,
                  amountResult, adjusted, updated, Except.bind, Bind.bind] at success
                cases success
                constructor
                · exact binding
                · exact tree_write ctx frame.1 frame.2 recipient name keys evaluated root
                    (.scalar (.uint (2 ^ 64 - 1) nextValue)) nextTree binding allowed key
                    path rootLookup updated

private theorem account_counterAdjust_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (subtract : _root_.Bool)
    (amount : Expr (.uint (2 ^ 32 - 1))) (guard : Option (Expr .bool))
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.counterAdjust name keys subtract amount) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact account_counterAdjust_active_preserves ctx recipient frame after name keys subtract
      amount binding allowed key success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2 (.counterAdjust name keys subtract amount) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          exact account_counterAdjust_active_preserves ctx recipient frame result name keys
            subtract amount binding allowed key activeResult
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases success
        exact ⟨binding, unchanged _ _⟩

private theorem account_counterReset_active_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey)
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.counterReset name keys) = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  mint_unfold_semantics runGuardedActiveEffect
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx frame.2
      (.counterReset name keys) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases rootLookup : frame.2.trees.lookup name with
      | none => simp [preflight, path, rootLookup, Except.bind, Bind.bind] at success
      | some root =>
        cases updated : (mint_semantics_helper% treeSet) root evaluated
            (.scalar (.uint (2 ^ 64 - 1) 0)) with
        | none => simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
        | some nextTree =>
          simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
          cases success
          constructor
          · exact binding
          · exact tree_write ctx frame.1 frame.2 recipient name keys evaluated root
              (.scalar (.uint (2 ^ 64 - 1) 0)) nextTree binding allowed key path rootLookup updated

private theorem account_counterReset_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (guard : Option (Expr .bool))
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.counterReset name keys) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact account_counterReset_active_preserves ctx recipient frame after name keys
      binding allowed key success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2 (.counterReset name keys) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          exact account_counterReset_active_preserves ctx recipient frame result name keys
            binding allowed key activeResult
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases success
        exact ⟨binding, unchanged _ _⟩

private theorem account_readCompositePath_active_shape (ctx : EvalContext)
    (frame after : AccountState) (name : String) (keys : List PathKey)
    (destination : String) (type : Types.CompositeType)
    (destinations : List (String × Ty))
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.readCompositePath name destination keys type destinations) = .ok after) :
    ∃ bindings leaves, after = (frame.1 ++ bindings, frame.2) ∧
      (mint_semantics_helper% checkedRecordBindings) ctx destinations leaves
        (toString "nested composite state type mismatch '" ++ toString name ++ toString "'")
        (toString "noncanonical nested composite value '" ++ toString name ++ toString "'") =
        .ok bindings := by
  mint_unfold_semantics runGuardedActiveEffect
  dsimp [Effect.writeTarget] at success
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx frame.2
      (.readCompositePath name destination keys type destinations) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases rootLookup : frame.2.trees.lookup name with
      | none => simp [preflight, path, rootLookup, Except.bind, Bind.bind] at success
      | some root =>
        cases selected : (mint_semantics_helper% treeLookup) root evaluated with
        | none => simp [preflight, path, rootLookup, selected, Except.bind, Bind.bind] at success
        | some selectedValue =>
          cases selectedValue <;>
            try simp [preflight, path, rootLookup, selected, Bind.bind, Except.bind] at success
          case composite found leaves =>
            cases typeEq : (found == type) with
            | «false» =>
              by_cases foundEq : found = type
              · have hbeq : (found == type) = _root_.Bool.true := beq_iff_eq.mpr foundEq
                rw [hbeq] at typeEq
                contradiction
              · simp [preflight, path, rootLookup, selected, typeEq, foundEq,
                  Bind.bind, Except.bind] at success
            | «true» =>
              have foundEq := eq_of_beq typeEq
              subst found
              cases recordResult : (mint_semantics_helper% checkedRecordBindings) ctx
                  destinations leaves
                  (toString "nested composite state type mismatch '" ++ toString name ++ toString "'")
                  (toString "noncanonical nested composite value '" ++ toString name ++ toString "'") with
              | error message =>
                simp [preflight, path, rootLookup, selected, typeEq, recordResult,
                  Bind.bind, Except.bind, Functor.map, Except.map, beq_iff_eq] at success
              | ok bindings =>
                simp [preflight, path, rootLookup, selected, typeEq, recordResult,
                  Bind.bind, Except.bind, Functor.map, Except.map, beq_iff_eq] at success
                cases success
                exact ⟨bindings, leaves, rfl, recordResult⟩

private theorem account_readCompositePath_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name destination : String)
    (keys : List PathKey) (type : Types.CompositeType)
    (destinations : List (String × Ty)) (guard : Option (Expr .bool))
    (fresh : destinations.all (fun destination => destination.1 != "recipient") = _root_.Bool.true)
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.readCompositePath name destination keys type destinations) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  have activePreserves (result : AccountState)
      (activeSuccess : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
        (.readCompositePath name destination keys type destinations) = .ok result) :
      result.1.lookup "recipient" = some (.bytes 32 recipient) ∧
        MintAccountFrame recipient frame.2 result.2 := by
    obtain ⟨added, leaves, shape, checked⟩ := account_readCompositePath_active_shape ctx frame result
      name keys destination type destinations activeSuccess
    cases shape
    constructor
    · rw [account_lookup_append_fresh frame.1 added "recipient"
        (account_record_bindings_fresh "recipient" ctx destinations leaves _ _ added fresh checked)]
      exact binding
    · exact unchanged _ _
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact activePreserves after success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2
            (.readCompositePath name destination keys type destinations) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          exact activePreserves result activeResult
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases defaultResult : (mint_semantics_helper% defaultBindings) destinations with
        | error message => simp [defaultResult] at success
        | ok defaults =>
          simp [defaultResult, Pure.pure, Except.pure] at success
          cases success
          constructor
          · rw [account_lookup_append_fresh frame.1 defaults "recipient"
              (account_default_bindings_fresh "recipient" destinations defaults fresh defaultResult)]
            exact binding
          · exact unchanged _ _

private theorem account_writeCompositePath_active_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (type : Types.CompositeType) (values : List LedgerFieldExpr)
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.writeCompositePath name keys type values) = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  mint_unfold_semantics runGuardedActiveEffect
  dsimp [Effect.writeTarget] at success
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx frame.2
      (.writeCompositePath name keys type values) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases leaves : values.mapM
          (fun field => (mint_semantics_helper% evalLedgerField) ctx frame.1 field) with
      | error message => simp [preflight, path, leaves, Except.bind, Bind.bind] at success
      | ok fields =>
        cases rootLookup : frame.2.trees.lookup name with
        | none => simp [preflight, path, leaves, rootLookup, Except.bind, Bind.bind] at success
        | some root =>
          cases updated : (mint_semantics_helper% treeSet) root evaluated
              (.composite type fields) with
          | none => simp [preflight, path, leaves, rootLookup, updated,
              Except.bind, Bind.bind] at success
          | some nextTree =>
            simp [preflight, path, leaves, rootLookup, updated,
              Except.bind, Bind.bind] at success
            cases success
            constructor
            · exact binding
            · exact tree_write ctx frame.1 frame.2 recipient name keys evaluated root
                (.composite type fields) nextTree binding allowed key path rootLookup updated

private theorem account_writeCompositePath_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (type : Types.CompositeType) (values : List LedgerFieldExpr)
    (guard : Option (Expr .bool))
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.writeCompositePath name keys type values) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact account_writeCompositePath_active_preserves ctx recipient frame after name keys type
      values binding allowed key success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2 (.writeCompositePath name keys type values) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          exact account_writeCompositePath_active_preserves ctx recipient frame result name keys
            type values binding allowed key activeResult
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases success
        exact ⟨binding, unchanged _ _⟩

private theorem account_listPushFront_active_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (type : Types.CompositeType) (values : List LedgerFieldExpr)
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.listPushFront name keys type values) = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  mint_unfold_semantics runGuardedActiveEffect
  dsimp [Effect.writeTarget] at success
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx frame.2
      (.listPushFront name keys type values) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases leaves : values.mapM
          (fun field => (mint_semantics_helper% evalLedgerField) ctx frame.1 field) with
      | error message => simp [preflight, path, leaves, Except.bind, Bind.bind] at success
      | ok fields =>
        by_cases empty : fields = []
        · simp [preflight, path, leaves, empty, Except.bind, Bind.bind] at success
        · cases rootLookup : frame.2.trees.lookup name with
          | none => simp [preflight, path, leaves, empty, rootLookup,
              Except.bind, Bind.bind] at success
          | some root =>
            cases payload : (mint_semantics_helper% listPayloadAt) root evaluated with
            | error message =>
              simp [preflight, path, leaves, empty, rootLookup, payload,
                Except.bind, Bind.bind] at success
            | ok entries =>
              by_cases overflow : 2 ^ 64 - 1 ≤ entries.length
              · simp [preflight, path, leaves, empty, rootLookup, payload, overflow,
                  Except.bind, Bind.bind] at success
              · cases updated : (mint_semantics_helper% treeSet) root evaluated
                    (.list (fields :: entries)) with
                | none =>
                  simp [preflight, path, leaves, empty, rootLookup, payload, overflow,
                    updated, Except.bind, Bind.bind] at success
                | some nextTree =>
                  simp [preflight, path, leaves, empty, rootLookup, payload, overflow,
                    updated, Except.bind, Bind.bind] at success
                  cases success
                  constructor
                  · exact binding
                  · exact tree_write ctx frame.1 frame.2 recipient name keys evaluated root
                      (.list (fields :: entries)) nextTree binding allowed key path rootLookup updated

private theorem account_listPushFront_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (type : Types.CompositeType) (values : List LedgerFieldExpr)
    (guard : Option (Expr .bool))
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.listPushFront name keys type values) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact account_listPushFront_active_preserves ctx recipient frame after name keys type
      values binding allowed key success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2 (.listPushFront name keys type values) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          exact account_listPushFront_active_preserves ctx recipient frame result name keys
            type values binding allowed key activeResult
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases success
        exact ⟨binding, unchanged _ _⟩

private theorem account_listReset_active_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey)
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.listReset name keys) = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  mint_unfold_semantics runGuardedActiveEffect
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx frame.2
      (.listReset name keys) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases rootLookup : frame.2.trees.lookup name with
      | none => simp [preflight, path, rootLookup, Except.bind, Bind.bind] at success
      | some root =>
        cases updated : (mint_semantics_helper% treeSet) root evaluated (.list []) with
        | none => simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
        | some nextTree =>
          simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
          cases success
          constructor
          · exact binding
          · exact tree_write ctx frame.1 frame.2 recipient name keys evaluated root
              (.list []) nextTree binding allowed key path rootLookup updated

private theorem account_listReset_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (name : String)
    (keys : List PathKey) (guard : Option (Expr .bool))
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.listReset name keys) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact account_listReset_active_preserves ctx recipient frame after name keys
      binding allowed key success
  | some condition =>
    cases active : condition.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind] at success
        cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
            ctx frame.1 frame.2 (.listReset name keys) with
        | error message => simp [activeResult] at success
        | ok result =>
          simp [activeResult] at success
          cases success
          exact account_listReset_active_preserves ctx recipient frame result name keys
            binding allowed key activeResult
      | «false» =>
        mint_unfold_semantics runGuardedEffectStep
        simp [active, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        cases success
        exact ⟨binding, unchanged _ _⟩

private theorem account_require_step_preserves (ctx : EvalContext)
    (recipient : List Nat) (frame after : AccountState) (condition : Expr .bool)
    (guard : Option (Expr .bool))
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.require condition) guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases guard with
  | none =>
    rw [runGuardedEffectStep_unguarded_require] at success
    rw [runEffectsWithEnv_singleton_no_writeTarget ctx
      (.require condition) frame.1 frame.2 rfl] at success
    have same := account_require_success_same ctx frame after condition success
    cases same
    exact ⟨binding, unchanged _ _⟩
  | some guard =>
    cases active : guard.eval ctx frame.1 with
    | error message =>
      mint_unfold_semantics runGuardedEffectStep
      simp [active, Bind.bind, Except.bind] at success
    | ok value =>
      cases value with
      | «true» =>
        rw [(mint_semantics_helper% runGuardedEffectStep_active_require)
          _ _ _ _ guard active] at success
        rw [(mint_semantics_helper% runGuardedActiveEffect_require)] at success
        have same := account_require_success_same ctx frame after condition success
        cases same
        exact ⟨binding, unchanged _ _⟩
      | «false» =>
        rw [(mint_semantics_helper% runGuardedEffectStep_inactive_require)
          _ _ _ condition guard active] at success
        cases success
        exact ⟨binding, unchanged _ _⟩

private theorem account_step_preserves (ctx : EvalContext) (recipient : List Nat)
    (frame after : AccountState) (effect : Effect) (guard : Option (Expr .bool))
    (allowed : admissible effect = _root_.Bool.true)
    (binding : frame.1.lookup "recipient" = some (.bytes 32 recipient))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      effect guard = .ok after) :
    after.1.lookup "recipient" = some (.bytes 32 recipient) ∧
      MintAccountFrame recipient frame.2 after.2 := by
  cases effect <;> simp only [admissible, _root_.Bool.false_eq_true, _root_.Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at allowed
  case readCell name destination ty =>
    exact account_readCell_step_preserves ctx recipient frame after name destination ty guard
      allowed binding success
  case memberPath name destination keys =>
    obtain ⟨value, rfl⟩ := account_memberPath_step_shape ctx frame after name destination keys
      guard success
    constructor
    · simp only [List.lookup_cons, beq_false_of_ne allowed.symm, binding]
    · exact unchanged _ _
  case counterRead name destination keys =>
    obtain ⟨value, rfl⟩ := account_counterRead_step_shape ctx frame after name destination keys
      guard success
    constructor
    · simp only [List.lookup_cons, beq_false_of_ne allowed.symm, binding]
    · exact unchanged _ _
  case counterAdjust name keys subtract amount =>
    exact account_counterAdjust_step_preserves ctx recipient frame after name keys subtract
      amount guard binding (Or.inr (Or.inr allowed.1)) allowed.2 success
  case counterReset name keys =>
    exact account_counterReset_step_preserves ctx recipient frame after name keys guard binding
      (Or.inr (Or.inr allowed.1)) allowed.2 success
  case readCompositePath name destination keys type destinations =>
    exact account_readCompositePath_step_preserves ctx recipient frame after name destination
      keys type destinations guard allowed binding success
  case writeCompositePath name keys type values =>
    exact account_writeCompositePath_step_preserves ctx recipient frame after name keys type
      values guard binding (Or.inl allowed.1) allowed.2 success
  case listPushFront name keys type values =>
    exact account_listPushFront_step_preserves ctx recipient frame after name keys type values
      guard binding (Or.inr (Or.inl allowed.1)) allowed.2 success
  case listReset name keys =>
    exact account_listReset_step_preserves ctx recipient frame after name keys guard binding
      (Or.inr (Or.inl allowed.1)) allowed.2 success
  case «require» condition =>
    exact account_require_step_preserves ctx recipient frame after condition guard binding success
  all_goals
    cases guard with
    | none =>
      rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
      mint_unfold_semantics runGuardedActiveEffect
      mint_unfold_semantics protectPagedEffect
      dsimp [Effect.writeTarget] at success
      repeat' first | mint_peel_success success | split at success
      all_goals
        simp only [Prod.fst, Prod.snd]
        constructor
        · try
            have recipientNe := allowed.symm
            simp only [List.lookup_cons]
            rw [beq_false_of_ne recipientNe]
            rw [binding]
          all_goals try simp_all [List.lookup_cons, List.lookup_append, beq_iff_eq]
        · first
          | exact unchanged _ _
          | (apply tree_write ctx frame.1 frame.2 recipient _ _ _ _ _ _ binding
                (by first | exact .inl allowed.1 | exact .inr (.inl allowed.1) |
                              exact .inr (.inr allowed.1)) allowed.2 <;> assumption)
      all_goals try contradiction
    | some condition =>
      mint_unfold_semantics runGuardedEffectStep
      mint_unfold_semantics runGuardedActiveEffect
      mint_unfold_semantics protectPagedEffect
      dsimp [Effect.writeTarget] at success
      repeat' first | mint_peel_success success | split at success
      all_goals
        simp only [Prod.fst, Prod.snd]
        constructor
        · try
            have recipientNe := allowed.symm
            simp only [List.lookup_cons]
            rw [beq_false_of_ne recipientNe]
            rw [binding]
          all_goals try simp_all [List.lookup_cons, List.lookup_append, beq_iff_eq]
        · first
          | exact unchanged _ _
          | (apply tree_write ctx frame.1 frame.2 recipient _ _ _ _ _ _ binding
                (by first | exact .inl allowed.1 | exact .inr (.inl allowed.1) |
                              exact .inr (.inr allowed.1)) allowed.2 <;> assumption)
      all_goals try contradiction

private theorem account_loop {α : Type} (recipient : List Nat) (items : List α)
    (before after : AccountState) (step : α → AccountState → Except String (ForInStep AccountState))
    (initial : before.1.lookup "recipient" = some (.bytes 32 recipient))
    (success : forIn items before step = .ok after)
    (preserves : ∀ item ∈ items, ∀ frame next,
      frame.1.lookup "recipient" = some (.bytes 32 recipient) →
      step item frame = .ok next →
      (steppedState next).1.lookup "recipient" = some (.bytes 32 recipient) ∧
        MintAccountFrame recipient frame.2 (steppedState next).2) :
    MintAccountFrame recipient before.2 after.2 := by
  induction items generalizing before with
  | nil =>
    cases success
    exact unchanged _ _
  | cons item items ih =>
    rw [List.forIn_cons] at success
    cases stepped : step item before with
    | error msg => simp [stepped, Bind.bind, Except.bind] at success
    | ok next =>
      obtain ⟨binding, same⟩ := preserves item List.mem_cons_self before next initial stepped
      cases next with
      | done next =>
        simp [stepped, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        subst after
        exact same
      | yield next =>
        simp only [stepped, Bind.bind, Except.bind] at success
        exact compose same (ih next binding success (fun current membership =>
          preserves current (List.mem_cons_of_mem item membership)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
/-- The actual prefix writes only the selected account's pending ciphertext,
memo list and credit epoch. Skipped effects preserve the same frame. -/
theorem mint_prefix_account_frame (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState) (recipient : List Nat)
    (binding : env.lookup "recipient" = some (.bytes 32 recipient))
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    MintAccountFrame recipient state state' := by
  have valid : (mintPrefixGuards.isEmpty ||
      mintPrefixGuards.length == mintPrefixEffects.length) = _root_.Bool.true := by
    with_unfolding_all rfl
  have guarded : mintPrefixGuards.all Option.isNone = _root_.Bool.false := by
    with_unfolding_all rfl
  unfold runMintPrefix at success
  rw [runEffectsWithGuardsAndEnv, valid, guarded] at success
  simp only [ite_true] at success
  mint_peel_success success
  change ((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state)
    (_ : Effect × Nat → AccountState → Except String (ForInStep AccountState))) >>= fun
      (frame : AccountState) => (pure (frame.1, frame.2) : Except String AccountState)) = _
    at success
  have project : (fun (frame : AccountState) =>
      (pure (frame.1, frame.2) : Except String AccountState)) =
      (pure : AccountState → Except String AccountState) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure] at success
  refine account_loop recipient _ (env, state) (env', state') _ binding success ?_
  rintro ⟨effect, index⟩ membership frame next current stepped
  have allowed := List.all_eq_true.mp prefix_admissible effect
    (List.fst_mem_of_mem_zipIdx membership)
  clear membership success
  dsimp only [Prod.fst, Prod.snd] at stepped
  generalize mintPrefixGuards[index]?.getD none = guard at stepped
  obtain ⟨value, stepSuccess, nextEq⟩ := account_map_success _ stepped
  have nextIsYield : next = .yield value := by
    change ForInStep.yield value = next at nextEq
    cases next with
    | done stopped => cases nextEq
    | yield stopped =>
      injection nextEq with same
      cases same
      rfl
  rw [nextIsYield]
  exact account_step_preserves ctx recipient frame value effect guard allowed current stepSuccess

end OpenZeppelinPort.ConfidentialTokenMintSupply
