import proofs.ConfidentialTokenMintSupply

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium
open Lean Elab Tactic

private abbrev Frame := EvalEnv × LedgerState

/-- The mint prefix uses cell and tree reads, requirements, and tree writes.
Every read destination here differs from the call input `value`. -/
private def supported : Effect → _root_.Bool
  | .readCell _ destination _ | .memberPath _ destination _ | .counterRead _ destination _ =>
    destination != "value"
  | .readCompositePath _ _ _ _ destinations =>
    destinations.all (fun destination => destination.1 != "value")
  | .require .. | .listReset .. | .counterReset .. |
      .counterAdjust .. | .listPushFront .. | .writeCompositePath .. => _root_.Bool.true
  | _ => _root_.Bool.false

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem prefixSupported : mintPrefixEffects.all supported = _root_.Bool.true := by
  unfold mintPrefixEffects mintPrefixLength mintEntry
  with_unfolding_all rfl

private def guardShape (item : Effect × Nat) : _root_.Bool :=
  let present := (mintPrefixGuards[item.2]?.getD none).isSome
  match item.1 with
  | .listReset .. | .counterReset .. => present
  | _ => !present

private theorem prefixGuardShape :
    mintPrefixEffects.zipIdx.all guardShape = _root_.Bool.true := by
  with_unfolding_all rfl

private def projection (frame : Frame) :=
  (frame.2.cells, frame.1.lookup "value")

private def stepResult : ForInStep Frame → Frame
  | .yield frame | .done frame => frame

private theorem forIn_preserves {α : Type} (items : List α) (before after : Frame)
    (step : α → Frame → Except String (ForInStep Frame))
    (success : forIn items before step = .ok after)
    (preserves : ∀ item ∈ items, ∀ frame next,
      step item frame = .ok next → projection (stepResult next) = projection frame) :
    projection after = projection before := by
  induction items generalizing before with
  | nil =>
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at success
    rw [success]
  | cons item items ih =>
    rw [List.forIn_cons] at success
    cases stepped : step item before with
    | error msg => simp [stepped, Bind.bind, Except.bind] at success
    | ok next =>
      have same := preserves item List.mem_cons_self before next stepped
      cases next with
      | done next =>
        simp [stepped, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        simpa [stepResult, success] using same
      | yield next =>
        simp only [stepped, Bind.bind, Except.bind] at success
        exact (ih next success (fun current membership =>
          preserves current (List.mem_cons_of_mem item membership))).trans same

private theorem except_bind_ok {α β : Type} (first : Except String α)
    (rest : α → Except String β) (final : β)
    (success : (first >>= rest) = .ok final) :
    ∃ value, first = .ok value ∧ rest value = .ok final := by
  cases first <;> simp_all [Bind.bind, Except.bind]

private theorem except_map_ok {α β : Type} (first : Except String α)
    (result : α → β) (final : β)
    (success : (result <$> first) = .ok final) :
    ∃ value, first = .ok value ∧ result value = final := by
  cases first with
  | error message => cases success
  | ok value => exact ⟨value, rfl, Except.ok.inj success⟩

/-- Inspect the outer monadic operation so the frame proof can leave each
fallible evaluator helper opaque. Lean checks the resulting proof term. -/
elab "mint_peel_success " h:ident : tactic => withMainContext do
  let type ← instantiateMVars (← (← getFVarId h).getType)
  let some (_, lhs, _) := type.eq? | throwError "expected success equation"
  match lhs.getAppFn.constName? with
  | some ``Bind.bind =>
    evalTactic (← `(tactic| (
      obtain ⟨value, evaluated, rest⟩ := except_bind_ok _ _ _ $h
      replace $h := rest
      clear rest
      try (dsimp only at $h:ident))))
  | some ``Functor.map =>
    evalTactic (← `(tactic| (
      obtain ⟨value, evaluated, rest⟩ := except_map_ok _ _ _ $h
      replace $h := congrArg (Except.ok (ε := String)) rest
      clear rest
      try (dsimp only at $h:ident))))
  | some ``Pure.pure | some ``Except.ok =>
    evalTactic (← `(tactic| cases ($h:term)))
  | some ``MonadExceptOf.throw | some ``throw | some ``Except.error =>
    evalTactic (← `(tactic| cases ($h:term)))
  | _ => throwError "expected an Except bind, map, success or failure"

private theorem lookup_cons_fresh (destination : String) (value : Value) (env : EvalEnv)
    (fresh : destination ≠ "value") :
    ((destination, value) :: env).lookup "value" = env.lookup "value" := by
  rw [List.lookup_cons, beq_false_of_ne fresh.symm]

/-- Refer to the actual private evaluator helpers to check their output names. -/
elab "mint_semantics_helper% " helper:ident : term => do
  let env ← getEnv
  let expected := `Noctium ++ helper.getId
  let some (name, _) := env.constants.toList.find? (fun (name, _) =>
    privateToUserName? name == some expected) |
    throwError "missing evaluator helper {expected}"
  return mkConst name

elab "mint_unfold_semantics " helper:ident : tactic => do
  let env ← getEnv
  let expected := `Noctium ++ helper.getId
  let some (name, _) := env.constants.toList.find? (fun (name, _) =>
    privateToUserName? name == some expected) |
    throwError "missing evaluator helper {expected}"
  evalTactic (← `(tactic| unfold $(mkIdent name) at *))

private theorem mapM_lookup_none {α : Type} (items : List α)
    (evaluate : α → Except String (String × Value)) (bindings : EvalEnv)
    (fresh : ∀ item ∈ items, ∀ binding, evaluate item = .ok binding → binding.1 ≠ "value")
    (success : items.mapM evaluate = .ok bindings) : bindings.lookup "value" = none := by
  induction items generalizing bindings with
  | nil => cases success; rfl
  | cons head tail ih =>
    rw [List.mapM_cons] at success
    obtain ⟨binding, bindingEval, rest⟩ := except_bind_ok _ _ _ success
    obtain ⟨restBindings, restEval, doneEval⟩ := except_bind_ok _ _ _ rest
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at doneEval
    rw [← doneEval]
    obtain ⟨key, val⟩ := binding
    rw [lookup_cons_fresh key val _ (fresh head List.mem_cons_self _ bindingEval)]
    exact ih restBindings
      (fun item membership => fresh item (List.mem_cons_of_mem head membership)) restEval

private theorem default_bindings_fresh (destinations : List (String × Ty)) (bindings : EvalEnv)
    (fresh : destinations.all (fun destination => destination.1 != "value") = _root_.Bool.true)
    (result : (mint_semantics_helper% defaultBindings) destinations = .ok bindings) :
    bindings.lookup "value" = none := by
  change destinations.mapM (fun (destination, ty) => do
    pure (destination, ← defaultValue ty)) =
      (Except.ok bindings : Except String EvalEnv) at result
  refine mapM_lookup_none _ _ _ ?_ result
  intro ⟨destination, ty⟩ membership binding bindingEval
  obtain ⟨val, _, doneEval⟩ := except_bind_ok _ _ _ bindingEval
  change Except.ok (destination, val) = Except.ok binding at doneEval
  cases doneEval
  exact bne_iff_ne.mp (List.all_eq_true.mp fresh _ membership)

private theorem record_bindings_fresh (ctx : EvalContext) (destinations : List (String × Ty))
    (values : List Value) (typeError canonicalError : String) (bindings : EvalEnv)
    (fresh : destinations.all (fun destination => destination.1 != "value") = _root_.Bool.true)
    (result : (mint_semantics_helper% checkedRecordBindings) ctx destinations values
      typeError canonicalError = .ok bindings) :
    bindings.lookup "value" = none := by
  change (if (values.length == destinations.length) = _root_.Bool.true then
      (destinations.zip values).mapM _ else Except.error typeError) = .ok bindings at result
  split at result
  · refine mapM_lookup_none _ _ _ ?_ result
    intro ⟨⟨destination, ty⟩, raw⟩ membership binding bindingEval
    have destinationMember : (destination, ty) ∈ destinations := by
      exact (List.of_mem_zip membership).1
    dsimp only at bindingEval
    split at bindingEval
    · split at bindingEval
      · cases bindingEval
        exact bne_iff_ne.mp (List.all_eq_true.mp fresh _ destinationMember)
      · contradiction
    · contradiction
  · contradiction

private theorem lookup_append_fresh (env added : EvalEnv)
    (fresh : added.lookup "value" = none) :
    (env ++ added).lookup "value" = env.lookup "value" := by
  rw [List.lookup_append, fresh]
  cases env.lookup "value" <;> rfl

private theorem readCell_success_shape (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name destination : String) (ty : Ty)
    (result : EvalEnv × LedgerState)
    (success : runEffectWithEnv ctx (.readCell name destination ty) env state = .ok result) :
    ∃ value, result = ((destination, Value.pack ty value) :: env, state) := by
  dsimp [runEffectWithEnv] at success
  repeat' first
    | (simp_all [Except.bind, Bind.bind, Pure.pure, Except.pure]; done)
    | (cases success; exact ⟨_, rfl⟩)
    | split at success

private theorem readCell_none_preserves (ctx : EvalContext) (frame result : Frame)
    (name destination : String) (ty : Ty)
    (fresh : (destination != "value") = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.readCell name destination ty) none = .ok result) :
    projection result = projection frame := by
  rw [runGuardedEffectStep_unguarded_readCell] at success
  rw [runEffectsWithEnv_singleton_no_writeTarget ctx
    (.readCell name destination ty) frame.1 frame.2 rfl] at success
  obtain ⟨value, rfl⟩ := readCell_success_shape ctx frame.1 frame.2
    name destination ty result success
  simp [projection, lookup_cons_fresh destination (Value.pack ty value) frame.1
    (bne_iff_ne.mp fresh)]

private theorem require_none_preserves (ctx : EvalContext) (frame result : Frame)
    (condition : Expr .bool)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.require condition) none = .ok result) :
    projection result = projection frame := by
  rw [runGuardedEffectStep_unguarded_require] at success
  rw [runEffectsWithEnv_singleton_no_writeTarget ctx
    (.require condition) frame.1 frame.2 rfl] at success
  dsimp [runEffectWithEnv] at success
  cases guardEval : condition.eval ctx frame.1 with
  | error message => simp [guardEval, Except.bind, Bind.bind] at success
  | ok active =>
    cases active <;> simp [guardEval, Except.bind, Bind.bind] at success <;>
      cases success <;> rfl

private theorem memberPath_none_preserves (ctx : EvalContext) (frame result : Frame)
    (name destination : String) (keys : List PathKey)
    (fresh : (destination != "value") = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.memberPath name destination keys) none = .ok result) :
    projection result = projection frame := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  have shape : ∃ value,
      result = ((destination, .bool value) :: frame.1, frame.2) := by
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [path, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
    | ok evaluated =>
      cases rootLookup : frame.2.trees.lookup name with
      | none => simp [path, rootLookup, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
      | some root =>
        cases memberResult : (mint_semantics_helper% treeMember) root evaluated with
        | error message => simp [path, rootLookup, memberResult, Except.bind,
            Bind.bind, Pure.pure, Except.pure] at success
        | ok value =>
          refine ⟨value, ?_⟩
          simp [path, rootLookup, memberResult, Except.bind, Bind.bind,
            Pure.pure, Except.pure] at success
          cases success
          rfl
  obtain ⟨value, rfl⟩ := shape
  simp [projection, lookup_cons_fresh destination (.bool value) frame.1
    (bne_iff_ne.mp fresh)]

private theorem counterRead_none_preserves (ctx : EvalContext) (frame result : Frame)
    (name destination : String) (keys : List PathKey)
    (fresh : (destination != "value") = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.counterRead name destination keys) none = .ok result) :
    projection result = projection frame := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  have shape : ∃ value,
      result = ((destination, .uint (2 ^ 64 - 1) value) :: frame.1, frame.2) := by
    cases path : (mint_semantics_helper% evaluatePath) ctx frame.1 keys with
    | error message => simp [path, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
    | ok evaluated =>
      cases rootLookup : frame.2.trees.lookup name with
      | none => simp [path, rootLookup, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
      | some root =>
        cases counterResult : (mint_semantics_helper% counterValueAt) ctx root evaluated with
        | error message => simp [path, rootLookup, counterResult, Except.bind,
            Bind.bind, Pure.pure, Except.pure] at success
        | ok value =>
          refine ⟨value, ?_⟩
          simp [path, rootLookup, counterResult, Except.bind, Bind.bind,
            Pure.pure, Except.pure] at success
          cases success
          rfl
  obtain ⟨value, rfl⟩ := shape
  simp [projection, lookup_cons_fresh destination (.uint (2 ^ 64 - 1) value) frame.1
    (bne_iff_ne.mp fresh)]

private theorem counterAdjust_none_preserves (ctx : EvalContext) (frame result : Frame)
    (name : String) (keys : List PathKey) (subtract : _root_.Bool)
    (amount : Expr (.uint (2 ^ 32 - 1)))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.counterAdjust name keys subtract amount) none = .ok result) :
    projection result = projection frame := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  repeat' first
    | (cases success; rfl)
    | mint_peel_success success
    | split at success

private theorem counterReset_active_preserves (ctx : EvalContext) (frame result : Frame)
    (name : String) (keys : List PathKey)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.counterReset name keys) = .ok result) :
    projection result = projection frame := by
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
        | none => simp [preflight, path, rootLookup, updated, Except.bind,
            Bind.bind] at success
        | some nextTree =>
          simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
          cases success
          rfl

private theorem counterReset_some_preserves (ctx : EvalContext) (frame result : Frame)
    (name : String) (keys : List PathKey) (guard : Expr .bool)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.counterReset name keys) (some guard) = .ok result) :
    projection result = projection frame := by
  mint_unfold_semantics runGuardedEffectStep
  mint_unfold_semantics runGuardedActiveEffect
  dsimp only at success
  repeat' first
    | (cases success; rfl)
    | mint_peel_success success
    | split at success
  all_goals
    first
    | (apply counterReset_active_preserves <;> assumption; done)
    | simp_all [Option.isSome]

private theorem listReset_active_preserves (ctx : EvalContext) (frame result : Frame)
    (name : String) (keys : List PathKey)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.listReset name keys) = .ok result) :
    projection result = projection frame := by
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
        | none => simp [preflight, path, rootLookup, updated, Except.bind,
            Bind.bind] at success
        | some nextTree =>
          simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
          cases success
          rfl

private theorem listReset_some_preserves (ctx : EvalContext) (frame result : Frame)
    (name : String) (keys : List PathKey) (guard : Expr .bool)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.listReset name keys) (some guard) = .ok result) :
    projection result = projection frame := by
  mint_unfold_semantics runGuardedEffectStep
  mint_unfold_semantics runGuardedActiveEffect
  dsimp only at success
  repeat' first
    | (cases success; rfl)
    | mint_peel_success success
    | split at success
  all_goals
    first
    | (apply listReset_active_preserves <;> assumption; done)
    | simp_all [Option.isSome]

private theorem listPushFront_none_preserves (ctx : EvalContext) (frame result : Frame)
    (name : String) (keys : List PathKey) (type : Types.CompositeType)
    (values : List LedgerFieldExpr)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.listPushFront name keys type values) none = .ok result) :
    projection result = projection frame := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  repeat' first
    | (cases success; rfl)
    | mint_peel_success success
    | split at success

private theorem writeCompositePath_none_preserves (ctx : EvalContext) (frame result : Frame)
    (name : String) (keys : List PathKey) (type : Types.CompositeType)
    (values : List LedgerFieldExpr)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.writeCompositePath name keys type values) none = .ok result) :
    projection result = projection frame := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  repeat' first
    | (cases success; rfl)
    | mint_peel_success success
    | split at success

private theorem readCompositePath_none_preserves (ctx : EvalContext) (frame result : Frame)
    (name destination : String) (keys : List PathKey) (type : Types.CompositeType)
    (destinations : List (String × Ty))
    (fresh : destinations.all (fun destination => destination.1 != "value") = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.readCompositePath name destination keys type destinations) none = .ok result) :
    projection result = projection frame := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  repeat' first
    | (cases success; rfl)
    | mint_peel_success success
    | split at success
  all_goals
    simp only [projection]
    apply Prod.ext
    · rfl
    · apply lookup_append_fresh
      exact record_bindings_fresh _ _ _ _ _ _ fresh (by assumption)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
private theorem mint_prefix_projection (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState)
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    projection (env', state') = projection (env, state) := by
  have valid : (mintPrefixGuards.isEmpty ||
      mintPrefixGuards.length == mintPrefixEffects.length) = _root_.Bool.true := by
    unfold mintPrefixEffects mintPrefixGuards mintPrefixLength mintEntry
    with_unfolding_all rfl
  have guarded : mintPrefixGuards.all Option.isNone = _root_.Bool.false := by
    unfold mintPrefixGuards mintPrefixLength mintEntry
    with_unfolding_all rfl
  unfold runMintPrefix at success
  rw [runEffectsWithGuardsAndEnv, valid, guarded] at success
  simp only [ite_true] at success
  mint_peel_success success
  change ((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state)
    (_ : Effect × Nat → Frame → Except String (ForInStep Frame))) >>= fun
      (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _ at success
  have project : (fun (frame : Frame) =>
      (pure (frame.1, frame.2) : Except String Frame)) =
      (pure : Frame → Except String Frame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure] at success
  refine forIn_preserves _ _ _ _ success ?_
  rintro ⟨effect, index⟩ membership frame next stepped
  have memberEffect : effect ∈ mintPrefixEffects := List.fst_mem_of_mem_zipIdx membership
  have admitted := List.all_eq_true.mp prefixSupported effect memberEffect
  have guardAdmitted := List.all_eq_true.mp prefixGuardShape (effect, index) membership
  clear membership memberEffect success
  cases effect <;> simp only [supported, _root_.Bool.false_eq_true] at admitted
  all_goals
    dsimp only [Prod.fst, Prod.snd] at stepped
    generalize guardValue : mintPrefixGuards[index]?.getD none = guard at stepped guardAdmitted
    cases guard <;> simp [guardShape] at guardAdmitted <;>
      simp only [Option.isSome, _root_.Bool.false_eq_true, ite_false, ite_true,
        bind_pure_comp, pure_bind] at stepped
    all_goals
      try (simp [guardValue] at guardAdmitted)
      try (simp [guardAdmitted] at guardValue)
      repeat'
        first
        | rfl
        | (simp only [projection, stepResult, lookup_cons_fresh _ _ _ (bne_iff_ne.mp admitted)]; done)
        | mint_peel_success stepped
        | split at stepped
  all_goals
    simp only [projection, stepResult]
    first
    | (apply readCell_none_preserves <;> assumption; done)
    | (apply require_none_preserves <;> assumption; done)
    | (apply memberPath_none_preserves <;> assumption; done)
    | (apply counterRead_none_preserves <;> assumption; done)
    | (apply counterAdjust_none_preserves <;> assumption; done)
    | (apply counterReset_some_preserves <;> assumption; done)
    | (apply listReset_some_preserves <;> assumption; done)
    | (apply listPushFront_none_preserves <;> assumption; done)
    | (apply writeCompositePath_none_preserves <;> assumption; done)
    | (apply readCompositePath_none_preserves <;> assumption; done)
    | (apply Prod.ext
       · rfl
       · apply lookup_append_fresh
         first
         | exact default_bindings_fresh _ _ admitted (by assumption)
         | exact record_bindings_fresh _ _ _ _ _ _ admitted (by assumption))

/-- A successful execution of the actual guarded mint prefix preserves the
entering supply cell and amount binding for any initial environment and ledger. -/
theorem mint_prefix_preserves (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState)
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    state'.cells.lookup "totalSupply" = state.cells.lookup "totalSupply" ∧
      env'.lookup "value" = env.lookup "value" := by
  have preserved := mint_prefix_projection ctx env state env' state' success
  exact ⟨congrArg (fun frame => frame.1.lookup "totalSupply") preserved,
    congrArg Prod.snd preserved⟩

end OpenZeppelinPort.ConfidentialTokenMintSupply
