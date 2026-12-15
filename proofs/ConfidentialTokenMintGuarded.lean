import proofs.ConfidentialTokenMintSupply

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

private abbrev Frame := EvalEnv × LedgerState
private abbrev GuardedStep := (Effect × Nat) → Frame → Except String (ForInStep Frame)

private def mintPreflight (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) : Except String PUnit :=
  forIn effects.zipIdx PUnit.unit fun (effect, index) _ => do
    if (guards[index]?.getD none).isSome then
      if let some target := effect.writeTarget then
        if ctx.pagedBindings.any (fun b => b.pages == target) then
          throw "guarded paged OpaqueBytes Map writes unsupported"
    pure (.yield PUnit.unit)

theorem mint_entry_name : mintEntry.name = "mint" := by
  with_unfolding_all rfl

theorem mint_effect_guards_aligned : mintEntry.effectGuards.length = mintEntry.effects.length := by
  with_unfolding_all rfl

/-- The final supply read and write are always active. -/
theorem mint_supply_suffix_guards_absent :
    mintEntry.effectGuards.drop mintPrefixLength = [none, none] := by
  with_unfolding_all rfl

private theorem mint_effects_split :
    mintEntry.effects = mintPrefixEffects ++ mintSupplySuffix := by
  with_unfolding_all rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem mint_preflight_eq (ctx : EvalContext) :
    mintPreflight ctx mintEntry.effects mintEntry.effectGuards =
      mintPreflight ctx mintPrefixEffects mintPrefixGuards := by
  with_unfolding_all rfl

/-- Splitting a loop preserves errors. Each successful prefix step must yield
so the original loop also runs the suffix from the prefix's final frame. -/
private theorem forIn_split (pre suffix : List (Effect × Nat))
    (fullStep prefixStep : GuardedStep)
    (initial : Frame) (same : ∀ item ∈ pre, ∀ frame, fullStep item frame = prefixStep item frame)
    (noDone : ∀ item ∈ pre, ∀ frame stopped, prefixStep item frame ≠ .ok (.done stopped)) :
    forIn (pre ++ suffix) initial fullStep =
      (forIn pre initial prefixStep).bind (fun frame => forIn suffix frame fullStep) := by
  induction pre generalizing initial with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.cons_append, List.forIn_cons, same item (by simp)]
    have restSame : ∀ x ∈ rest, ∀ frame, fullStep x frame = prefixStep x frame :=
      fun x belongs => same x (List.mem_cons_of_mem item belongs)
    have restNoDone : ∀ x ∈ rest, ∀ frame stopped, prefixStep x frame ≠ .ok (.done stopped) :=
      fun x belongs => noDone x (List.mem_cons_of_mem item belongs)
    cases step : prefixStep item initial with
    | error => rfl
    | ok progress =>
      cases progress with
      | done stopped => exact (noDone item (by simp) initial stopped step).elim
      | yield frame => exact ih frame restSame restNoDone

private theorem forIn_eq_source (ctx : EvalContext) (items : List (Effect × Nat)) (step : GuardedStep)
    (initial : Frame) (same : ∀ item ∈ items, ∀ frame, step item frame =
      ForInStep.yield <$> runEffectsWithEnv ctx [item.1] frame.1 frame.2) :
    forIn items initial step = runEffectsWithEnv ctx (items.map Prod.fst) initial.1 initial.2 := by
  induction items generalizing initial with
  | nil => cases initial; rfl
  | cons item rest ih =>
    rw [List.forIn_cons, same item List.mem_cons_self]
    have rhs : runEffectsWithEnv ctx ((item :: rest).map Prod.fst)
        initial.1 initial.2 =
        (runEffectsWithEnv ctx [item.1] initial.1 initial.2).bind (fun frame =>
          runEffectsWithEnv ctx (rest.map Prod.fst) frame.1 frame.2) := by
      change runEffectsWithEnv ctx ([item.1] ++ rest.map Prod.fst) initial.1 initial.2 = _
      unfold runEffectsWithEnv
      rw [List.foldlM_append]
      rfl
    rw [rhs]
    cases runEffectsWithEnv ctx [item.1] initial.1 initial.2 with
    | error => rfl
    | ok next => exact ih next (fun x belongs => same x (List.mem_cons_of_mem item belongs))

private theorem returnFrame (result : Except String Frame) :
    (result >>= fun frame => pure (frame.1, frame.2)) = result := by
  cases result with
  | error => rfl
  | ok frame => cases frame; rfl

private def mintPrefixStepShape : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .counterRead .. | .readCompositePath .. |
      .require .. | .listReset .. | .counterReset .. | .counterAdjust .. |
      .listPushFront .. | .writeCompositePath .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem mintPrefixStepShapes : mintPrefixEffects.all mintPrefixStepShape = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem bind_ne_done {α : Type} (action : Except String α)
    (thenDo : α → Except String (ForInStep Frame)) (stopped : Frame)
    (continues : ∀ value, thenDo value ≠ .ok (.done stopped)) :
    (action >>= thenDo) ≠ .ok (.done stopped) := by
  cases action with
  | error message => intro h; cases h
  | ok value => exact continues value

set_option maxHeartbeats 1200000 in
/-- The production guarded run executes the source prefix with its original
guards, then runs the unconditional supply suffix with the resulting frame. -/
theorem mint_guarded_split (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    runMintEffects ctx env state =
      (runMintPrefix ctx env state).bind
        (fun frame => runEffectsWithEnv ctx mintSupplySuffix frame.1 frame.2) := by
  have fullValid : (mintEntry.effectGuards.isEmpty ||
      mintEntry.effectGuards.length == mintEntry.effects.length) = _root_.Bool.true := by
    with_unfolding_all rfl
  have prefixValid : (mintPrefixGuards.isEmpty ||
      mintPrefixGuards.length == mintPrefixEffects.length) = _root_.Bool.true := by
    with_unfolding_all rfl
  have fullGuarded : mintEntry.effectGuards.all Option.isNone = _root_.Bool.false := by
    with_unfolding_all rfl
  have prefixGuarded : mintPrefixGuards.all Option.isNone = _root_.Bool.false := by
    with_unfolding_all rfl
  unfold runMintEffects runMintPrefix
  simp only [runEffectsWithGuardsAndEnv, fullValid, prefixValid,
    fullGuarded, prefixGuarded, ite_true]
  change (mintPreflight ctx mintEntry.effects mintEntry.effectGuards).bind
      (fun _ => ((forIn (m := Except String) mintEntry.effects.zipIdx (env, state)
        (_ : GuardedStep)) >>= fun (frame : Frame) => pure (frame.1, frame.2))) =
    ((mintPreflight ctx mintPrefixEffects mintPrefixGuards).bind
      (fun _ => ((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state)
        (_ : GuardedStep)) >>= fun (frame : Frame) => pure (frame.1, frame.2)))).bind
      (fun frame => runEffectsWithEnv ctx mintSupplySuffix frame.1 frame.2)
  rw [mint_preflight_eq]
  cases preflightResult : mintPreflight ctx mintPrefixEffects mintPrefixGuards with
  | error message => rfl
  | ok value =>
    cases value
    simp only [Except.bind]
    -- Both runs reduce to the guarded loop with their actual metadata.
    change ((forIn (m := Except String) mintEntry.effects.zipIdx (env, state) (_ : GuardedStep))
      >>= fun (frame : Frame) => pure (frame.1, frame.2)) =
      (((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state) (_ : GuardedStep))
        >>= fun (frame : Frame) => pure (frame.1, frame.2)).bind
          (fun frame => runEffectsWithEnv ctx mintSupplySuffix frame.1 frame.2))
    rw [returnFrame, returnFrame]
    conv =>
      lhs
      rw [mint_effects_split, List.zipIdx_append]
    rw [forIn_split]
    · congr 1
      funext frame
      have length : mintPrefixEffects.length = mintPrefixLength := by with_unfolding_all rfl
      have indices : mintSupplySuffix.zipIdx (0 + mintPrefixEffects.length) =
          [(mintSupplyRead, mintPrefixLength), (mintSupplyWrite, mintPrefixLength + 1)] := by
        rw [length, Nat.zero_add]
        rfl
      have suffixGuard (offset : Nat) :
          mintEntry.effectGuards[mintPrefixLength + offset]?.getD none = none := by
        rw [← List.getElem?_drop, mint_supply_suffix_guards_absent]
        cases offset with
        | zero => rfl
        | succ offset => cases offset <;> rfl
      have readGuard := suffixGuard 0
      rw [Nat.add_zero] at readGuard
      -- Compare the two last loop callbacks with the ordinary effect evaluator.
      rw [indices]
      apply forIn_eq_source
      rintro ⟨effect, index⟩ belongs current
      simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with equal | equal <;> cases equal
      all_goals
        dsimp only [Prod.fst, Prod.snd]
        first | rw [readGuard] | rw [suffixGuard 1]
        dsimp [mintSupplyRead, mintSupplyWrite, runEffectWithEnv, Option.isSome, Pure.pure,
          Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
        repeat' first
        | rfl
        | contradiction
        | split
    · rintro ⟨effect, index⟩ belongs frame
      have within : index < mintPrefixLength := by
        exact Nat.lt_of_lt_of_le (List.snd_lt_of_mem_zipIdx belongs) (List.length_take_le ..)
      dsimp only [Prod.fst, Prod.snd]
      rw [mintPrefixGuards, List.getElem?_take, ite_eq_left within]
    · rintro ⟨effect, index⟩ belongs frame stopped
      dsimp only [Prod.fst, Prod.snd]
      generalize guardValue : mintPrefixGuards[index]?.getD none = guard
      have admitted := List.all_eq_true.mp mintPrefixStepShapes effect
        (List.fst_mem_of_mem_zipIdx belongs)
      clear belongs guardValue
      cases effect <;> simp only [mintPrefixStepShape, _root_.Bool.false_eq_true] at admitted
      all_goals
        cases guard <;> try simp only [Option.isSome, _root_.Bool.false_eq_true,
          ite_false, ite_true, pure_bind]
        repeat' first
        | (intro h; cases h; done)
        | (apply bind_ne_done; intro; try dsimp only)
        | split

/-- A prefix error propagates unchanged and leaves no successor frame. -/
theorem mint_guarded_prefix_error (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (message : String) (failure : runMintPrefix ctx env state = .error message) :
    runMintEffects ctx env state = .error message := by
  rw [mint_guarded_split, failure]
  rfl

end OpenZeppelinPort.ConfidentialTokenMintSupply
