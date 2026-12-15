import proofs.ConfidentialTokenMintPending

namespace OpenZeppelinPort.ConfidentialTokenMintSupply
open Noctium

private abbrev MemoFrame := EvalEnv × LedgerState
private abbrev Indexed := Effect × Nat

private def beforeMemo := mintPrefixEffects.zipIdx.take 12

private def preludeReads : Effect → _root_.Bool
  | .readCell _ dst _ | .memberPath _ dst _ => dst == "isInitialized" || dst == "registered"
  | .require .. | .readCompositePath .. => _root_.Bool.true
  | _ => _root_.Bool.false

private def preludePreserves (env : EvalEnv) (state : LedgerState) (f : MemoFrame) : Prop :=
  f.2 = state ∧ ∀ key value, key ≠ "isInitialized" → key ≠ "registered" →
    env.lookup key = some value → f.1.lookup key = some value

private def memoStepWithGuard (ctx : EvalContext) (frame : MemoFrame) (effect : Effect)
    (guard : Option (Expr .bool)) : Except String MemoFrame := do
  let active ← match guard with
    | some condition => condition.eval ctx frame.1
    | none => pure _root_.Bool.true
  if active then runEffectWithEnv ctx effect frame.1 frame.2 else pure frame

private def memoStep (ctx : EvalContext) (frame : MemoFrame) (item : Indexed) :
    Except String MemoFrame :=
  memoStepWithGuard ctx frame item.1 (mintPrefixGuards[item.2]?.getD none)

private def memoSourceStep (ctx : EvalContext) (item : Indexed) (frame : MemoFrame) :
    Except String (ForInStep MemoFrame) :=
  ForInStep.yield <$> (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
    item.1 (mintPrefixGuards[item.2]?.getD none)

private def memoKinds : Effect → _root_.Bool
  | .memberPath .. | .counterRead .. | .counterAdjust .. | .require .. |
    .listPushFront .. | .listReset .. | .counterReset .. | .writeCompositePath .. => _root_.Bool.true
  | _ => _root_.Bool.false

private def memoGuardResetEffect : Effect → _root_.Bool
  | .counterReset .. | .listReset .. => _root_.Bool.true
  | _ => _root_.Bool.false

private def memoGuardShape (effect : Effect) (guard : Option (Expr .bool)) : _root_.Bool :=
  guard.isNone || memoGuardResetEffect effect

private def afterReads := mintPrefixEffects.zipIdx.drop 12

private theorem memoLoop {items : List Indexed} (step : Indexed → MemoFrame →
    Except String (ForInStep MemoFrame)) (ctx : EvalContext) (frame : MemoFrame)
    (same : ∀ item ∈ items, ∀ f, step item f = ForInStep.yield <$> memoStep ctx f item) :
    forIn items frame step = items.foldlM (memoStep ctx) frame := by
  induction items generalizing frame with
  | nil => rfl
  | cons head tail ih =>
    rw [List.forIn_cons, same head List.mem_cons_self, List.foldlM_cons]
    cases memoStep ctx frame head with
    | error => rfl
    | ok next => exact ih next (fun item h => same item (List.mem_cons_of_mem head h))

private theorem beforeReadsOk : beforeMemo.all (fun e => preludeReads e.1) = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem tailOk : afterReads.all (fun item => memoKinds item.1 &&
    memoGuardShape item.1 (mintPrefixGuards[item.2]?.getD none)) = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem memoBind {α β : Type} {x : Except String α} {f : α → Except String β}
    {z : β} (ok : (x >>= f) = .ok z) : ∃ y, x = .ok y ∧ f y = .ok z := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem beforeMemoUnguarded : beforeMemo.all (fun item =>
    (mintPrefixGuards[item.2]?.getD none).isNone) = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem memo_map_success {α β : Type} (mapper : α → β)
    {action : Except String α} {final : β}
    (success : mapper <$> action = .ok final) :
    ∃ value, action = .ok value ∧ mapper value = final := by
  cases action with
  | error message => cases success
  | ok value => exact ⟨value, rfl, Except.ok.inj success⟩

private theorem memoGuardedActive_success (ctx : EvalContext) (frame : MemoFrame)
    (effect : Effect) (next : MemoFrame)
    (supported : memoKinds effect = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      effect = .ok next) :
    runEffectWithEnv ctx effect frame.1 frame.2 = .ok next := by
  cases effect <;> simp only [memoKinds, _root_.Bool.false_eq_true] at supported
  all_goals
    mint_unfold_semantics runGuardedActiveEffect
    mint_peel_success success
    dsimp only [runEffectWithEnv] at ⊢ success
    exact success

private theorem memoSourceStep_done_impossible {ctx : EvalContext} {item : Indexed}
    {frame stopped : MemoFrame}
    (success : memoSourceStep ctx item frame = .ok (.done stopped)) : False := by
  unfold memoSourceStep at success
  obtain ⟨value, _, mapped⟩ := memo_map_success ForInStep.yield success
  cases mapped

private theorem memoSourceStep_success {ctx : EvalContext} {item : Indexed}
    {frame : MemoFrame} {stepResult : ForInStep MemoFrame}
    (success : memoSourceStep ctx item frame = .ok stepResult) :
    ∃ next, stepResult = .yield next ∧
      (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 item.1
        (mintPrefixGuards[item.2]?.getD none) = .ok next := by
  unfold memoSourceStep at success
  obtain ⟨value, evaluated, mapped⟩ := memo_map_success ForInStep.yield success
  exact ⟨value, mapped.symm, evaluated⟩

private theorem memoGuardedStep_success_same (ctx : EvalContext) (frame : MemoFrame)
    (effect : Effect) (guard : Option (Expr .bool)) (next : MemoFrame)
    (supported : memoKinds effect = _root_.Bool.true)
    (guardShape : memoGuardShape effect guard = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      effect guard = .ok next) :
    memoStepWithGuard ctx frame effect guard = .ok next := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    have plain := memoGuardedActive_success ctx frame effect next supported success
    simpa [memoStepWithGuard] using plain
  | some condition =>
    cases effect with
    | memberPath name destination keys => simp only [memoGuardShape, memoGuardResetEffect,
        Option.isNone, _root_.Bool.false_or, _root_.Bool.false_eq_true] at guardShape
    | counterRead name destination keys => simp only [memoGuardShape, memoGuardResetEffect,
        Option.isNone, _root_.Bool.false_or, _root_.Bool.false_eq_true] at guardShape
    | counterAdjust name keys subtract amount => simp only [memoGuardShape, memoGuardResetEffect,
        Option.isNone, _root_.Bool.false_or, _root_.Bool.false_eq_true] at guardShape
    | «require» condition' => simp only [memoGuardShape, memoGuardResetEffect,
        Option.isNone, _root_.Bool.false_or, _root_.Bool.false_eq_true] at guardShape
    | listPushFront name keys type values => simp only [memoGuardShape, memoGuardResetEffect,
        Option.isNone, _root_.Bool.false_or, _root_.Bool.false_eq_true] at guardShape
    | writeCompositePath name keys type values => simp only [memoGuardShape, memoGuardResetEffect,
        Option.isNone, _root_.Bool.false_or, _root_.Bool.false_eq_true] at guardShape
    | listReset name keys =>
      mint_unfold_semantics runGuardedEffectStep
      cases evaluated : condition.eval ctx frame.1 with
      | error message => simp [evaluated, Bind.bind, Except.bind] at success
      | ok active =>
        cases active with
        | «false» =>
          simp [evaluated, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
          cases success
          cases frame
          simp [memoStepWithGuard, evaluated, Bind.bind, Except.bind, Pure.pure,
            Except.pure, _root_.Bool.false_eq_true, ite_false]
        | «true» =>
          cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
              ctx frame.1 frame.2 (.listReset name keys) with
          | error message =>
            simp [evaluated, activeResult, Bind.bind, Except.bind,
              Pure.pure, Except.pure] at success
          | ok result =>
            simp [evaluated, activeResult, Bind.bind, Except.bind, Pure.pure, Except.pure]
              at success
            have plain := memoGuardedActive_success ctx frame
              (.listReset name keys) result (by simp [memoKinds]) activeResult
            cases success
            cases result
            simpa [memoStepWithGuard, evaluated, Bind.bind, Except.bind,
              Pure.pure, Except.pure] using plain
    | counterReset name keys =>
      mint_unfold_semantics runGuardedEffectStep
      cases evaluated : condition.eval ctx frame.1 with
      | error message => simp [evaluated, Bind.bind, Except.bind] at success
      | ok active =>
        cases active with
        | «false» =>
          simp [evaluated, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
          cases success
          cases frame
          simp [memoStepWithGuard, evaluated, Bind.bind, Except.bind, Pure.pure,
            Except.pure, _root_.Bool.false_eq_true, ite_false]
        | «true» =>
          cases activeResult : (mint_semantics_helper% runGuardedActiveEffect)
              ctx frame.1 frame.2 (.counterReset name keys) with
          | error message =>
            simp [evaluated, activeResult, Bind.bind, Except.bind,
              Pure.pure, Except.pure] at success
          | ok result =>
            simp [evaluated, activeResult, Bind.bind, Except.bind, Pure.pure, Except.pure]
              at success
            have plain := memoGuardedActive_success ctx frame
              (.counterReset name keys) result (by simp [memoKinds]) activeResult
            cases success
            cases result
            simpa [memoStepWithGuard, evaluated, Bind.bind, Except.bind,
              Pure.pure, Except.pure] using plain
    | _ => simp only [memoKinds, _root_.Bool.false_eq_true] at supported

private theorem memoLoop_success {items : List Indexed} (ctx : EvalContext)
    {frame final : MemoFrame}
    (success : forIn items frame (memoSourceStep ctx) = .ok final)
    (same : ∀ item ∈ items, ∀ f next,
      memoSourceStep ctx item f = .ok (.yield next) → memoStep ctx f item = .ok next) :
    items.foldlM (memoStep ctx) frame = .ok final := by
  induction items generalizing frame with
  | nil => simpa using success
  | cons head tail ih =>
    rw [List.forIn_cons] at success
    obtain ⟨result, stepped, rest⟩ := memoBind success
    cases result with
    | done stopped => exact False.elim (memoSourceStep_done_impossible stepped)
    | yield next =>
      simp only at rest
      have foldStep := same head List.mem_cons_self frame next stepped
      rw [List.foldlM_cons, foldStep]
      exact ih (frame := next) rest (fun item belongs f next stepOk =>
        same item (List.mem_cons_of_mem head belongs) f next stepOk)

private theorem memo_readCell_success_shape (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name destination : String) (ty : Ty)
    (result : EvalEnv × LedgerState)
    (success : runEffectWithEnv ctx (.readCell name destination ty) env state = .ok result) :
    ∃ value, result = ((destination, Value.pack ty value) :: env, state) := by
  dsimp [runEffectWithEnv] at success
  repeat' first
    | (simp_all [Except.bind, Bind.bind, Pure.pure, Except.pure]; done)
    | (cases success; exact ⟨_, rfl⟩)
    | split at success

private theorem memo_readCell_step_shape (ctx : EvalContext) (frame result : MemoFrame)
    (name destination : String) (ty : Ty)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.readCell name destination ty) none = .ok result) :
    ∃ value, result = ((destination, Value.pack ty value) :: frame.1, frame.2) := by
  rw [runGuardedEffectStep_unguarded_readCell] at success
  rw [runEffectsWithEnv_singleton_no_writeTarget ctx
    (.readCell name destination ty) frame.1 frame.2 rfl] at success
  exact memo_readCell_success_shape ctx frame.1 frame.2 name destination ty result success

private theorem memo_require_step_same (ctx : EvalContext) (frame result : MemoFrame)
    (condition : Expr .bool)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.require condition) none = .ok result) : result = frame := by
  rw [runGuardedEffectStep_unguarded_require] at success
  rw [runEffectsWithEnv_singleton_no_writeTarget ctx
    (.require condition) frame.1 frame.2 rfl] at success
  dsimp [runEffectWithEnv] at success
  cases evaluated : condition.eval ctx frame.1 with
  | error message => simp [evaluated, Bind.bind, Except.bind] at success
  | ok active =>
    cases active <;>
      simp [evaluated, Bind.bind, Except.bind, Pure.pure, Except.pure] at success <;>
      cases success <;> rfl

private theorem memo_memberPath_step_shape (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name destination : String) (keys : List PathKey)
    (result : MemoFrame)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx env state
      (.memberPath name destination keys) none = .ok result) :
    ∃ value, result = ((destination, .bool value) :: env, state) := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  dsimp [Effect.writeTarget] at success
  cases path : (mint_semantics_helper% evaluatePath) ctx env keys with
  | error message => simp [path, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
  | ok evaluated =>
    cases rootLookup : state.trees.lookup name with
    | none => simp [path, rootLookup, Except.bind, Bind.bind, Pure.pure, Except.pure] at success
    | some root =>
      cases memberResult : (mint_semantics_helper% treeMember) root evaluated with
      | error message =>
        simp [path, rootLookup, memberResult, Except.bind, Bind.bind, Pure.pure, Except.pure]
          at success
      | ok value =>
        simp [path, rootLookup, memberResult, Except.bind, Bind.bind,
          Pure.pure, Except.pure] at success
        cases success
        exact ⟨value, rfl⟩

private theorem memo_record_bindings_lookup_none (key : String) (ctx : EvalContext)
    (destinations : List (String × Ty)) (values : List Value)
    (typeError canonicalError : String) (bindings : EvalEnv)
    (fresh : destinations.all (fun destination => destination.1 != key) = _root_.Bool.true)
    (result : (mint_semantics_helper% checkedRecordBindings) ctx destinations values
      typeError canonicalError = .ok bindings) :
    bindings.lookup key = none := by
  change (if (values.length == destinations.length) = _root_.Bool.true then
      (destinations.zip values).mapM _ else Except.error typeError) = .ok bindings at result
  by_cases lengthCheck : (values.length == destinations.length) = _root_.Bool.true
  · have lengthEq : values.length = destinations.length := beq_iff_eq.mp lengthCheck
    simp [lengthCheck] at result
    induction destinations generalizing values bindings with
    | nil =>
      cases values with
      | nil =>
        simp only [List.zip_nil_left, List.mapM_nil, Pure.pure, Except.pure,
          Except.ok.injEq] at result
        cases bindings <;> simp_all
      | cons raw tail => simp at lengthEq
    | cons destination rest ih =>
      cases values with
      | nil => simp at lengthEq
      | cons raw tail =>
        have tailLength : tail.length = rest.length := by
          have successorLength := lengthEq
          simp only [List.length_cons] at successorLength
          exact Nat.succ.inj successorLength
        have tailLengthCheck : (tail.length == rest.length) = _root_.Bool.true :=
          beq_iff_eq.mpr tailLength
        simp only [List.zip_cons_cons, List.mapM_cons] at result
        obtain ⟨binding, bindingEval, restResult⟩ := memoBind result
        obtain ⟨restBindings, restEval, done⟩ := memoBind restResult
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at done
        cases destination with
        | mk name ty =>
          dsimp only at bindingEval
          have nameFresh : name ≠ key := by
            have freshName := List.all_eq_true.mp fresh (name, ty) (by simp)
            exact bne_iff_ne.mp freshName
          split at bindingEval
          · split at bindingEval
            · cases bindingEval
              rw [← done, List.lookup_cons, beq_false_of_ne nameFresh.symm]
              exact ih tail restBindings (List.all_eq_true.mpr (by
                  intro item hmem
                  exact List.all_eq_true.mp fresh item (List.mem_cons_of_mem _ hmem)))
                tailLengthCheck tailLength restEval
            · contradiction
          · contradiction
  · simp [lengthCheck] at result

private theorem memo_readCompositePath_active_shape (ctx : EvalContext)
    (frame result : MemoFrame) (name : String) (keys : List PathKey)
    (destination : String) (type : Types.CompositeType)
    (destinations : List (String × Ty))
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2
      (.readCompositePath name destination keys type destinations) = .ok result) :
    ∃ bindings leaves, result = (frame.1 ++ bindings, frame.2) ∧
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

private theorem memo_readCompositePath_step_shape (ctx : EvalContext) (frame result : MemoFrame)
    (name : String) (keys : List PathKey) (destination : String)
    (type : Types.CompositeType) (destinations : List (String × Ty))
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2
      (.readCompositePath name destination keys type destinations) none = .ok result) :
    ∃ bindings leaves, result = (frame.1 ++ bindings, frame.2) ∧
      (mint_semantics_helper% checkedRecordBindings) ctx destinations leaves
        (toString "nested composite state type mismatch '" ++ toString name ++ toString "'")
        (toString "noncanonical nested composite value '" ++ toString name ++ toString "'") =
        .ok bindings := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
  exact memo_readCompositePath_active_shape ctx frame result name keys destination type
    destinations success

set_option maxHeartbeats 3500000 in
private theorem memo_decompose (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (final : MemoFrame) (success : runMintPrefix ctx env state = .ok final) :
    ∃ f, preludePreserves env state f ∧ afterReads.foldlM (memoStep ctx) f = .ok final := by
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
    (memoSourceStep ctx)) >>= fun
      (frame : MemoFrame) => (pure (frame.1, frame.2) : Except String MemoFrame)) = _ at success
  have project : (fun (frame : MemoFrame) =>
      (pure (frame.1, frame.2) : Except String MemoFrame)) =
      (pure : MemoFrame → Except String MemoFrame) := by funext f; rfl
  have splitEq : mintPrefixEffects.zipIdx = beforeMemo ++ afterReads :=
    (List.take_append_drop 12 _).symm
  rw [project, bind_pure, splitEq] at success
  have pre := mint_forIn_suffix _ _ _ _ _ (preludePreserves env state)
    ⟨rfl, fun _ _ _ _ h => h⟩ success
  obtain ⟨f, keeps, run⟩ := pre (by
    rintro ⟨effect, index⟩ belongs frame next ⟨stateKept, lookupKept⟩ stepped
    obtain ⟨after, yielded, actual⟩ := memoSourceStep_success stepped
    have unguarded := List.all_eq_true.mp beforeMemoUnguarded ⟨effect, index⟩ belongs
    have guardOff : (mintPrefixGuards[index]?.getD none) = none := by
      cases guard : mintPrefixGuards[index]?.getD none with
      | none => rfl
      | some condition => simp [guard] at unguarded
    rw [guardOff] at actual
    have good := List.all_eq_true.mp beforeReadsOk ⟨effect, index⟩ belongs
    cases effect <;> simp only [preludeReads, _root_.Bool.false_eq_true] at good
    all_goals
      rw [yielded]
    case readCell name destination ty =>
      obtain ⟨value, shape⟩ := memo_readCell_step_shape ctx frame after name destination ty actual
      cases shape
      have destinationOk : destination = "isInitialized" ∨ destination = "registered" := by
        simpa [preludeReads, _root_.Bool.or_eq_true, beq_iff_eq] using good
      refine ⟨((destination, Value.pack ty value) :: frame.1, frame.2), rfl, ?_⟩
      constructor
      · exact stateKept
      · intro key value' notInitialized notRegistered input
        have old := lookupKept key value' notInitialized notRegistered input
        have keyNe : key ≠ destination := by
          rcases destinationOk with h | h
          · simpa [h] using notInitialized
          · simpa [h] using notRegistered
        simpa only [List.lookup_cons, beq_false_of_ne keyNe] using old
    case memberPath name destination keys =>
      obtain ⟨value, shape⟩ := memo_memberPath_step_shape ctx frame.1 frame.2
        name destination keys after actual
      cases shape
      have destinationOk : destination = "isInitialized" ∨ destination = "registered" := by
        simpa [preludeReads, _root_.Bool.or_eq_true, beq_iff_eq] using good
      refine ⟨((destination, .bool value) :: frame.1, frame.2), rfl, ?_⟩
      constructor
      · exact stateKept
      · intro key value' notInitialized notRegistered input
        have old := lookupKept key value' notInitialized notRegistered input
        have keyNe : key ≠ destination := by
          rcases destinationOk with h | h
          · simpa [h] using notInitialized
          · simpa [h] using notRegistered
        simpa only [List.lookup_cons, beq_false_of_ne keyNe] using old
    case «require» condition =>
      have sameFrame := memo_require_step_same ctx frame after condition actual
      cases sameFrame
      exact ⟨frame, rfl, ⟨stateKept, lookupKept⟩⟩
    case readCompositePath name destination keys type destinations =>
      obtain ⟨bindings, leaves, shape, _⟩ := memo_readCompositePath_step_shape ctx frame after
        name keys destination type destinations actual
      cases shape
      refine ⟨(frame.1 ++ bindings, frame.2), rfl, ?_⟩
      constructor
      · exact stateKept
      · intro key value notInitialized notRegistered input
        have old := lookupKept key value notInitialized notRegistered input
        simpa [List.lookup_append, old])
  refine ⟨f, keeps, ?_⟩
  apply memoLoop_success ctx run
  rintro ⟨effect, index⟩ belongs frame next stepped
  obtain ⟨after, yielded, actual⟩ := memoSourceStep_success stepped
  cases yielded
  have good := List.all_eq_true.mp tailOk (effect, index) belongs
  have supported := (_root_.Bool.and_eq_true_iff.mp good).1
  have guardShape := (_root_.Bool.and_eq_true_iff.mp good).2
  dsimp only [Prod.fst, Prod.snd, memoStep, memoGuardShape] at good actual ⊢
  generalize mintPrefixGuards[index]?.getD none = guard at guardShape actual ⊢
  exact memoGuardedStep_success_same ctx frame effect guard next supported guardShape actual


private def recipientPath (line col : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, col⟩
      (.ref "recipient"))]

private abbrev epochMax : Nat := 2 ^ 64 - 1

private def pushMemo : Effect := .listPushFront "memos" (recipientPath 605 21)
  (.structure "OpenZeppelinPort.ConfidentialToken.Memo")
  [.mk .native (.ref "result.memoX"), .mk .native (.ref "result.memoY"),
   .mk .native (.ref "result.memoAmount")]

private def requireEpoch : Effect := .require
  (.eq (.ref "actualEpoch" : Expr (.uint epochMax)) (.ref "epoch"))

private theorem exactMemoSteps : afterReads = [
    (.memberPath "memos" "memoListPresent" (recipientPath 592 18), 12),
    (.listReset "memos" (recipientPath 594 19), 13),
    (.memberPath "creditEpochs" "epochPresent" (recipientPath 597 25), 14),
    (.counterReset "creditEpochs" (recipientPath 599 26), 15),
    (.counterAdjust "creditEpochs" (recipientPath 602 28) _root_.Bool.false
      (.uint (2 ^ 32 - 1) 1), 16),
    (.counterRead "creditEpochs" "actualEpoch" (recipientPath 603 23), 17),
    (requireEpoch, 18), (pushMemo, 19),
    (.writeCompositePath "pending" (recipientPath 607 19)
      (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.mk .native (.ref "result.nextC1X"), .mk .native (.ref "result.nextC1Y"),
       .mk .native (.ref "result.nextC2X"), .mk .native (.ref "result.nextC2Y")], 20)] := by
  with_unfolding_all rfl

private theorem memoCons {ctx : EvalContext} {item : Indexed} {items : List Indexed}
    {frame final : MemoFrame} (ok : (item :: items).foldlM (memoStep ctx) frame = .ok final) :
    ∃ next, memoStep ctx frame item = .ok next ∧ items.foldlM (memoStep ctx) next = .ok final := by
  rw [List.foldlM_cons] at ok
  exact memoBind ok

private abbrev Entries := List (Value × LedgerValue)

private theorem keyAtFront (recipient : List Nat) (v : LedgerValue) (es : Entries) :
    (updateAssoc (.bytes 32 recipient) v es).lookup (.bytes 32 recipient) = some v := by
  have same : (Value.bytes 32 recipient == Value.bytes 32 recipient) = _root_.Bool.true := by
    change ((32 : Nat) == 32 && recipient == recipient) = _root_.Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

private theorem memoMember {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {name dst : String} {l c : Nat} {next : MemoFrame}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup name = some (.map entries))
    (ok : runEffectWithEnv ctx (.memberPath name dst (recipientPath l c)) env state = .ok next) :
    next = ((dst, .bool (entries.lookup (.bytes 32 recipient)).isSome) :: env, state) := by
  simp only [runEffectWithEnv, root] at ok
  obtain ⟨keys, keyEval, rest⟩ := memoBind ok
  have eq := mint_path_recipient ctx env _ recipient keys input keyEval
  subst keys
  have m : (mint_semantics_helper% treeMember) (.map entries) [.bytes 32 recipient] =
      .ok (entries.lookup (.bytes 32 recipient)).isSome := by rfl
  simp only [m, Bind.bind, Except.bind, Pure.pure, Except.pure] at rest
  exact (Except.ok.inj rest).symm

private theorem memoResetGuard (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (present : _root_.Bool) :
    memoStep ctx (("memoListPresent", .bool present) :: env, state)
      (.listReset "memos" (recipientPath 594 19), 13) =
      if present then .ok (("memoListPresent", .bool present) :: env, state)
      else runEffectWithEnv ctx (.listReset "memos" (recipientPath 594 19))
        (("memoListPresent", .bool present) :: env) state := by
  cases present <;> with_unfolding_all rfl

private theorem epochResetGuard (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (present : _root_.Bool) :
    memoStep ctx (("epochPresent", .bool present) :: env, state)
      (.counterReset "creditEpochs" (recipientPath 599 26), 15) =
      if present then .ok (("epochPresent", .bool present) :: env, state)
      else runEffectWithEnv ctx (.counterReset "creditEpochs" (recipientPath 599 26))
        (("epochPresent", .bool present) :: env) state := by
  cases present <;> with_unfolding_all rfl


private def inserted (state : LedgerState) (name : String) (entries : Entries)
    (recipient : List Nat) (v : LedgerValue) : LedgerState :=
  {state with
    trees := updateAssoc name (.map (updateAssoc (.bytes 32 recipient) v entries)) state.trees}

private theorem resetMemoState {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {next : MemoFrame}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "memos" = some (.map entries))
    (ok : runEffectWithEnv ctx (.listReset "memos" (recipientPath 594 19)) env state = .ok next) :
    next = (env, inserted state "memos" entries recipient (.list [])) := by
  simp only [runEffectWithEnv, root] at ok
  obtain ⟨keys, keyEval, rest⟩ := memoBind ok
  have eq := mint_path_recipient ctx env _ recipient keys input keyEval
  subst keys
  exact (Except.ok.inj rest).symm

private theorem resetEpochState {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {next : MemoFrame}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "creditEpochs" = some (.map entries))
    (ok : runEffectWithEnv ctx (.counterReset "creditEpochs" (recipientPath 599 26)) env state =
      .ok next) :
    next = (env, inserted state "creditEpochs" entries recipient (.scalar (.uint epochMax 0))) := by
  simp only [runEffectWithEnv, root] at ok
  obtain ⟨keys, keyEval, rest⟩ := memoBind ok
  have eq := mint_path_recipient ctx env _ recipient keys input keyEval
  subst keys
  exact (Except.ok.inj rest).symm

private theorem counterAt {ctx : EvalContext} {entries : Entries} {recipient : List Nat}
    {old value : Nat}
    (present : entries.lookup (.bytes 32 recipient) = some (.scalar (.uint epochMax old)))
    (ok : (mint_semantics_helper% counterValueAt) ctx (.map entries) [.bytes 32 recipient] =
      .ok value) : value = old := by
  have lookup : (mint_semantics_helper% treeLookup) (.map entries) [.bytes 32 recipient] =
      some (.scalar (.uint epochMax old)) := by
    change (entries.lookup (.bytes 32 recipient)).bind (fun v => some v) = _
    rw [present]; rfl
  conv at ok => lhs; whnf
  rw [lookup] at ok
  cases flag : (mint_semantics_helper% canonical) ctx (.uint epochMax) old <;>
    simp only [Value.as, beq_self_eq_true, ite_true, flag, _root_.Bool.not_true,
      _root_.Bool.not_false, _root_.Bool.false_eq_true, ite_false] at ok <;> cases ok
  rfl

private theorem stepEpoch {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {next : MemoFrame} {old : Nat}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "creditEpochs" = some (.map entries))
    (present : entries.lookup (.bytes 32 recipient) = some (.scalar (.uint epochMax old)))
    (ok : runEffectWithEnv ctx (.counterAdjust "creditEpochs" (recipientPath 602 28)
      _root_.Bool.false (.uint (2 ^ 32 - 1) 1)) env state = .ok next) :
    old + 1 ≤ epochMax ∧ next = (env,
      inserted state "creditEpochs" entries recipient (.scalar (.uint epochMax (old + 1)))) := by
  simp only [runEffectWithEnv, root] at ok
  obtain ⟨keys, keyEval, rest⟩ := memoBind ok
  have eq := mint_path_recipient ctx env _ recipient keys input keyEval
  subst keys
  obtain ⟨current, currentEval, rest⟩ := memoBind rest
  have eq := counterAt present currentEval
  subst current
  obtain ⟨amount, amountEval, rest⟩ := memoBind rest
  have one : amount = 1 := by
    simp only [Expr.eval] at amountEval
    split at amountEval <;> cases amountEval
    rfl
  subst amount
  obtain ⟨n, nEval, rest⟩ := memoBind rest
  change (do
    if old > epochMax - 1 then throw "Counter addition overflow"
    pure (old + 1)) = (Except.ok n : Except String Nat) at nEval
  split at nEval
  · cases nEval
  · cases nEval
    exact ⟨by unfold epochMax at *; omega, (Except.ok.inj rest).symm⟩

private theorem readEpoch {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {next : MemoFrame} {epoch : Nat}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "creditEpochs" = some (.map entries))
    (present : entries.lookup (.bytes 32 recipient) = some (.scalar (.uint epochMax epoch)))
    (ok : runEffectWithEnv ctx (.counterRead "creditEpochs" "actualEpoch" (recipientPath 603 23))
      env state = .ok next) :
    next = (("actualEpoch", .uint epochMax epoch) :: env, state) := by
  simp only [runEffectWithEnv, root] at ok
  obtain ⟨keys, keyEval, rest⟩ := memoBind ok
  have eq := mint_path_recipient ctx env _ recipient keys input keyEval
  subst keys
  obtain ⟨actual, eval, rest⟩ := memoBind rest
  have eq := counterAt present eval
  subst actual
  exact (Except.ok.inj rest).symm


private theorem epochMatches {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {actual expected : Nat} {next : MemoFrame}
    (given : env.lookup "epoch" = some (.uint epochMax expected))
    (ok : runEffectWithEnv ctx requireEpoch
      (("actualEpoch", .uint epochMax actual) :: env) state = .ok next) :
    actual = expected ∧ next = (("actualEpoch", .uint epochMax actual) :: env, state) := by
  let frame := ("actualEpoch", Value.uint epochMax actual) :: env
  have named : frame.lookup "epoch" = some (.uint epochMax expected) := given
  have actualNamed : frame.lookup "actualEpoch" = some (.uint epochMax actual) := rfl
  have same (a b : Nat) : (mint_semantics_helper% sameValue) (.uint epochMax) a b =
      (a == b) := rfl
  change runEffectWithEnv ctx requireEpoch frame state = .ok next at ok
  cases a : (mint_semantics_helper% canonical) ctx (.uint epochMax) actual <;>
    cases b : (mint_semantics_helper% canonical) ctx (.uint epochMax) expected <;>
    simp only [runEffectWithEnv, requireEpoch, Expr.eval, named, actualNamed, Value.as,
      same, beq_self_eq_true, ite_true, a, b, _root_.Bool.not_true, _root_.Bool.not_false,
      _root_.Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  all_goals
    try cases ok; done
  split at ok
  · cases ok
  · rename_i matchOk
    cases ok
    exact ⟨by simpa using matchOk, rfl⟩

private theorem pushMemoState {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {next : MemoFrame}
    {old : List (List Value)} {x y amount : Nat}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "memos" = some (.map entries))
    (present : entries.lookup (.bytes 32 recipient) = some (.list old))
    (memoX : env.lookup "result.memoX" = some (.native x))
    (memoY : env.lookup "result.memoY" = some (.native y))
    (memoAmount : env.lookup "result.memoAmount" = some (.native amount))
    (ok : runEffectWithEnv ctx pushMemo env state = .ok next) :
    next = (env, inserted state "memos" entries recipient
      (.list ([.native x, .native y, .native amount] :: old))) := by
  simp only [runEffectWithEnv, pushMemo, root] at ok
  obtain ⟨keys, keyEval, rest⟩ := memoBind ok
  have eq := mint_path_recipient ctx env _ recipient keys input keyEval
  subst keys
  obtain ⟨leaves, eval, rest⟩ := memoBind rest
  obtain ⟨tail, rfl, ys⟩ := mint_native_cons _ _ _ _ _ _ memoX eval
  obtain ⟨last, rfl, zs⟩ := mint_native_cons _ _ _ _ _ _ memoY ys
  obtain ⟨empty, rfl, doneEval⟩ := mint_native_cons _ _ _ _ _ _ memoAmount zs
  cases doneEval
  have lookup : (mint_semantics_helper% treeLookup) (.map entries) [.bytes 32 recipient] =
      some (.list old) := by
    change (entries.lookup (.bytes 32 recipient)).bind (fun v => some v) = _
    rw [present]; rfl
  have payload : (mint_semantics_helper% listPayloadAt) (.map entries) [.bytes 32 recipient] =
      .ok old := by
    conv => lhs; whnf
    rw [lookup]
    rfl
  simp only [List.isEmpty_cons, _root_.Bool.false_eq_true, ite_false, payload, Bind.bind,
    Except.bind] at rest
  split at rest
  · cases rest
  · exact (Except.ok.inj rest).symm

private theorem treeUnchanged {a b : String} (ne : a ≠ b)
    (v : LedgerValue) (trees : List (String × LedgerValue)) :
    (updateAssoc b v trees).lookup a = trees.lookup a := by
  rw [updateAssoc, List.lookup_cons, beq_false_of_ne ne]
  dsimp only
  induction trees with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k, x⟩ := head
    by_cases same : k = b
    · subst k
      simp only [List.filter_cons, beq_self_eq_true, _root_.Bool.not_true,
        _root_.Bool.false_eq_true, ite_false, List.lookup_cons, beq_false_of_ne ne]
      exact ih
    · simp only [List.filter_cons, beq_false_of_ne same, _root_.Bool.not_false,
        ite_true, List.lookup_cons]
      rw [ih]

private theorem pendingPreserves {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {keys : List PathKey} {ty : Types.CompositeType} {values : List LedgerFieldExpr}
    {next : MemoFrame}
    (ok : runEffectWithEnv ctx (.writeCompositePath "pending" keys ty values) env state =
      .ok next) :
    next.2.trees.lookup "creditEpochs" = state.trees.lookup "creditEpochs" ∧
    next.2.trees.lookup "memos" = state.trees.lookup "memos" := by
  dsimp only [runEffectWithEnv] at ok
  repeat' first | mint_peel_success ok | split at ok
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨treeUnchanged (by decide : "creditEpochs" ≠ "pending") _ _,
    treeUnchanged (by decide : "memos" ≠ "pending") _ _⟩


private theorem replaceTwice (addr : List Nat) (x y : LedgerValue) (xs : Entries) :
    updateAssoc (.bytes 32 addr) y (updateAssoc (.bytes 32 addr) x xs) =
      updateAssoc (.bytes 32 addr) y xs := by
  have same : (Value.bytes 32 addr == Value.bytes 32 addr) = _root_.Bool.true := by
    change ((32 : Nat) == 32 && addr == addr) = _root_.Bool.true
    simp
  simp [updateAssoc, same, List.filter_filter]

private theorem listReady {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {old : Option (List (List Value))} {next : MemoFrame}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "memos" = some (.map entries))
    (prior : entries.lookup (.bytes 32 recipient) = old.map LedgerValue.list)
    (ok : memoStep ctx (("memoListPresent", .bool (entries.lookup (.bytes 32 recipient)).isSome)
      :: env, state) (.listReset "memos" (recipientPath 594 19), 13) = .ok next) :
    ∃ es, next.1 = ("memoListPresent", .bool old.isSome) :: env ∧
      next.2.trees.lookup "memos" = some (.map es) ∧
      es.lookup (.bytes 32 recipient) = some (.list (old.getD [])) ∧
      next.2.trees.lookup "creditEpochs" = state.trees.lookup "creditEpochs" ∧
      ∀ v, updateAssoc (.bytes 32 recipient) v es =
        updateAssoc (.bytes 32 recipient) v entries := by
  rw [prior, memoResetGuard] at ok
  cases old with
  | none =>
    have addr : (("memoListPresent", Value.bool _root_.Bool.false) :: env).lookup "recipient" =
        some (.bytes 32 recipient) := input
    rw [resetMemoState addr root ok]
    exact ⟨_, rfl, rfl, keyAtFront .., treeUnchanged (by decide : "creditEpochs" ≠ "memos") _ _, fun v => replaceTwice _ _ v _⟩
  | some old =>
    cases ok
    exact ⟨entries, rfl, root, prior, rfl, fun _ => rfl⟩

private theorem epochReady {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {recipient : List Nat} {entries : Entries} {old : Option Nat} {next : MemoFrame}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "creditEpochs" = some (.map entries))
    (prior : entries.lookup (.bytes 32 recipient) =
      old.map (fun n => LedgerValue.scalar (.uint epochMax n)))
    (ok : memoStep ctx (("epochPresent", .bool (entries.lookup (.bytes 32 recipient)).isSome)
      :: env, state) (.counterReset "creditEpochs" (recipientPath 599 26), 15) = .ok next) :
    ∃ es, next.1 = ("epochPresent", .bool old.isSome) :: env ∧
      next.2.trees.lookup "creditEpochs" = some (.map es) ∧
      es.lookup (.bytes 32 recipient) = some (.scalar (.uint epochMax (old.getD 0))) ∧
      next.2.trees.lookup "memos" = state.trees.lookup "memos" ∧
      ∀ v, updateAssoc (.bytes 32 recipient) v es =
        updateAssoc (.bytes 32 recipient) v entries := by
  rw [prior, epochResetGuard] at ok
  cases old with
  | none =>
    have addr : (("epochPresent", Value.bool _root_.Bool.false) :: env).lookup "recipient" =
        some (.bytes 32 recipient) := input
    rw [resetEpochState addr root ok]
    exact ⟨_, rfl, rfl, keyAtFront .., treeUnchanged (by decide : "memos" ≠ "creditEpochs") _ _, fun v => replaceTwice _ _ v _⟩
  | some old =>
    cases ok
    exact ⟨entries, rfl, root, prior, rfl, fun _ => rfl⟩


private theorem alwaysActive (ctx : EvalContext) (f : MemoFrame) (e : Effect) (i : Nat)
    (guardOff : mintPrefixGuards[i]?.getD none = none) :
    memoStep ctx f (e, i) = runEffectWithEnv ctx e f.1 f.2 := by
  simp only [memoStep, memoStepWithGuard, guardOff, pure_bind, ite_true]

set_option maxHeartbeats 2000000 in
/-- A successful guarded mint prepends exactly the three supplied native memo
fields to the recipient's old list. It stores the successor of the old credit
epoch and checks that successor against the input epoch. Missing entries start
with an empty list and zero, independently for the two trees. -/
theorem mint_prefix_memo_epoch
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState) (recipient : List Nat)
    (memoX memoY memoAmount epoch : Nat)
    (memoEntries epochEntries : List (Value × LedgerValue))
    (oldMemos : Option (List (List Value))) (oldEpoch : Option Nat)
    (recipientInput : env.lookup "recipient" = some (.bytes 32 recipient))
    (xInput : env.lookup "result.memoX" = some (.native memoX))
    (yInput : env.lookup "result.memoY" = some (.native memoY))
    (amountInput : env.lookup "result.memoAmount" = some (.native memoAmount))
    (epochInput : env.lookup "epoch" = some (.uint (2 ^ 64 - 1) epoch))
    (memos : state.trees.lookup "memos" = some (.map memoEntries))
    (epochs : state.trees.lookup "creditEpochs" = some (.map epochEntries))
    (priorList : memoEntries.lookup (.bytes 32 recipient) = oldMemos.map LedgerValue.list)
    (priorEpoch : epochEntries.lookup (.bytes 32 recipient) =
      oldEpoch.map (fun n => LedgerValue.scalar (.uint (2 ^ 64 - 1) n)))
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    epoch = oldEpoch.getD 0 + 1 ∧ epoch ≤ 2 ^ 64 - 1 ∧
    ∃ newMemos newEpochs,
      state'.trees.lookup "memos" = some (.map newMemos) ∧
      state'.trees.lookup "creditEpochs" = some (.map newEpochs) ∧
      newMemos.lookup (.bytes 32 recipient) =
        some (.list ([.native memoX, .native memoY, .native memoAmount] :: oldMemos.getD [])) ∧
      newEpochs.lookup (.bytes 32 recipient) = some (.scalar (.uint (2 ^ 64 - 1) epoch)) ∧
      newMemos = updateAssoc (.bytes 32 recipient)
        (.list ([.native memoX, .native memoY, .native memoAmount] :: oldMemos.getD [])) memoEntries ∧
      newEpochs = updateAssoc (.bytes 32 recipient) (.scalar (.uint (2 ^ 64 - 1) epoch)) epochEntries := by
  obtain ⟨⟨e, s⟩, ⟨hs, keep⟩, run⟩ := memo_decompose ctx env state _ success
  change s = state at hs
  subst s
  have addr : e.lookup "recipient" = some (.bytes 32 recipient) :=
    keep _ _ (by decide) (by decide) recipientInput
  rw [exactMemoSteps] at run
  obtain ⟨f12, op12, run⟩ := memoCons run
  rw [alwaysActive _ _ _ _ (by with_unfolding_all rfl)] at op12
  rw [memoMember addr memos op12] at run
  obtain ⟨⟨e13, s13⟩, op13, run⟩ := memoCons run
  obtain ⟨ms, he13, rootM, presentM, keepE, exactM⟩ := listReady addr memos priorList op13
  dsimp only at he13 rootM keepE
  subst e13
  obtain ⟨f14, op14, run⟩ := memoCons run
  rw [alwaysActive _ _ _ _ (by with_unfolding_all rfl)] at op14
  have addr13 : (("memoListPresent", Value.bool oldMemos.isSome) :: e).lookup "recipient" =
      some (.bytes 32 recipient) := addr
  rw [memoMember addr13 (keepE.trans epochs) op14] at run
  obtain ⟨⟨e15, s15⟩, op15, run⟩ := memoCons run
  obtain ⟨es, he15, rootE, presentE, keepM, exactE⟩ :=
    epochReady addr13 (keepE.trans epochs) priorEpoch op15
  dsimp only at he15 rootE keepM
  have addr15 : e15.lookup "recipient" = some (.bytes 32 recipient) := by rw [he15]; exact addr
  obtain ⟨f16, op16, run⟩ := memoCons run
  rw [alwaysActive _ _ _ _ (by with_unfolding_all rfl)] at op16
  obtain ⟨fits, adjusted⟩ := stepEpoch addr15 rootE presentE op16
  rw [adjusted] at run
  obtain ⟨f17, op17, run⟩ := memoCons run
  rw [alwaysActive _ _ _ _ (by with_unfolding_all rfl)] at op17
  let n := oldEpoch.getD 0 + 1
  let charged := inserted s15 "creditEpochs" es recipient (.scalar (.uint epochMax n))
  have chargedRoot : charged.trees.lookup "creditEpochs" =
      some (.map (updateAssoc (.bytes 32 recipient) (.scalar (.uint epochMax n)) es)) := rfl
  rw [readEpoch addr15 chargedRoot (keyAtFront ..) op17] at run
  obtain ⟨f18, op18, run⟩ := memoCons run
  rw [alwaysActive _ _ _ _ (by with_unfolding_all rfl)] at op18
  have given : e15.lookup "epoch" = some (.uint epochMax epoch) := by
    rw [he15]
    exact keep _ _ (by decide) (by decide) epochInput
  obtain ⟨matched, unchanged⟩ := epochMatches given op18
  rw [unchanged] at run
  obtain ⟨f19, op19, run⟩ := memoCons run
  rw [alwaysActive _ _ _ _ (by with_unfolding_all rfl)] at op19
  let e18 := ("actualEpoch", Value.uint epochMax n) :: e15
  have addr18 : e18.lookup "recipient" = some (.bytes 32 recipient) := addr15
  have root18 : charged.trees.lookup "memos" = some (.map ms) :=
    (treeUnchanged (by decide : "memos" ≠ "creditEpochs") _ _).trans (keepM.trans rootM)
  have x18 : e18.lookup "result.memoX" = some (.native memoX) := by
    unfold e18; rw [he15]; exact keep _ _ (by decide) (by decide) xInput
  have y18 : e18.lookup "result.memoY" = some (.native memoY) := by
    unfold e18; rw [he15]; exact keep _ _ (by decide) (by decide) yInput
  have amount18 : e18.lookup "result.memoAmount" = some (.native memoAmount) := by
    unfold e18; rw [he15]; exact keep _ _ (by decide) (by decide) amountInput
  rw [pushMemoState addr18 root18 presentM x18 y18 amount18 op19] at run
  obtain ⟨f20, op20, doneEval⟩ := memoCons run
  cases doneEval
  rw [alwaysActive _ _ _ _ (by with_unfolding_all rfl)] at op20
  obtain ⟨epochFinal, memoFinal⟩ := pendingPreserves op20
  rw [← matched]
  refine ⟨rfl, fits, _, _, memoFinal.trans rfl, epochFinal.trans ?_, keyAtFront ..,
    keyAtFront _ _ es, exactM _, exactE _⟩
  exact (treeUnchanged (by decide : "creditEpochs" ≠ "memos") _ _).trans chargedRoot

end OpenZeppelinPort.ConfidentialTokenMintSupply
