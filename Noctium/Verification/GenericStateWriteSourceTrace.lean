import Noctium.Verification.GenericStateSourceTrace

namespace Noctium.Verification.GenericStateWriteSourceTrace
open ScalarNormalization

private theorem list_any_eq_false_of_forall {α : Type} (items : List α)
    (predicate : α → Bool)
    (allFalse : ∀ item ∈ items, predicate item = false) :
    items.any predicate = false := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    have headFalse := allFalse head (by simp)
    have tailFalse : ∀ item ∈ tail, predicate item = false := by
      intro item member
      exact allFalse item (by simp [member])
    simp [headFalse, ih tailFalse]

private theorem scalarType_of_canonical {ty : Ty} {value : ty.Denote}
    (canonical : Canonical ty value) : Nonempty (ScalarType ty) := by
  cases ty with
  | native => exact ⟨.native⟩
  | bool => exact ⟨.bool⟩
  | uint maximum => exact ⟨.uint maximum⟩
  | _ => simp [Canonical, sourceNumber?] at canonical

/-- Original source cell-write success exposes both the prior typed cell and
the canonical evaluated value used in the exact source update. -/
theorem writeCell_step_value (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name : String) (ty : Ty) (expression : Expr ty)
    (after : SourceEffects.Frame) (admission : ScalarExpression expression)
    (modulus : ctx.modulus = Field.modulus)
    (success : SourceEffects.step ctx (.writeCell name ty expression)
      (env, state) = .ok after) :
    ∃ oldValue value : ty.Denote,
      state.cells.lookup name = some (Value.pack ty oldValue) ∧
      expression.eval ctx env = .ok value ∧ Canonical ty value ∧
      after = (env, {state with cells := SourceEffects.updateEntry name (Value.pack ty value) state.cells}) := by
  have successful : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeCell name ty expression] env state =
        .ok (finalEnv, finalState) := by
    cases after with
    | mk finalEnv finalState =>
      exact ⟨finalEnv, finalState, by simpa [SourceEffects.step] using success⟩
  have unboundTarget := runEffectsWithEnv_singleton_writeCell_success_unboundTarget
    ctx env state name ty expression successful
  have v2Unbound := runEffectsWithEnv_singleton_writeCell_success_v2Unbound
    ctx env state name ty expression successful
  have noPagedRoot : ctx.pagedBindings.any
      (fun binding => binding.root == name) = false :=
    list_any_eq_false_of_forall ctx.pagedBindings
      (fun binding => binding.root == name)
      (fun binding member => by
        have rootNe := (unboundTarget binding member).2.1.symm
        simp [rootNe])
  have sourceStepEq : SourceEffects.step ctx (.writeCell name ty expression)
      (env, state) = runEffectWithEnv ctx (.writeCell name ty expression) env state := by
    change runEffectsWithEnv ctx [.writeCell name ty expression] env state = _
    exact runEffectsWithEnv_singleton_unbound_writeTarget ctx
      (.writeCell name ty expression) env state name rfl unboundTarget v2Unbound
  rw [sourceStepEq] at success
  cases found : state.cells.lookup name with
  | none =>
    simp [SourceEffects.step, runEffectWithEnv, found, noPagedRoot, throw, throwThe,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  | some raw =>
    cases typed : raw.as ty with
    | none =>
      simp [SourceEffects.step, runEffectWithEnv, found, typed, noPagedRoot, throw, throwThe,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at success
    | some oldValue =>
      cases evaluated : expression.eval ctx env with
      | error message =>
        simp [SourceEffects.step, runEffectWithEnv, found, typed, evaluated, noPagedRoot,
          Bind.bind, Except.bind] at success
      | ok value =>
        have canonical := GenericStateEvaluationCanonical.expression_eval_canonical
          ctx env expression admission value modulus evaluated
        obtain ⟨scalarType⟩ := scalarType_of_canonical canonical
        have rawTyped := GenericStateSourceTrace.typed_value_eq_pack
          scalarType raw oldValue typed
        subst raw
        have exactStep : runEffectWithEnv ctx (.writeCell name ty expression) env state =
            .ok (env, {state with cells := SourceEffects.updateEntry name (Value.pack ty value) state.cells}) := by
          simp [runEffectWithEnv, found, typed, evaluated, noPagedRoot,
            SourceEffects.updateEntry, updateAssoc, Bind.bind, Except.bind,
            Pure.pure, Except.pure]
        rw [exactStep] at success
        exact ⟨oldValue, value, rfl, rfl,
          canonical,
          (Except.ok.inj success).symm⟩

/-- Original source map-write success exposes its canonical key/value and
exact tentative map replacement. Existing-entry validation stays on the
original evaluator path rather than becoming a new assumed condition. -/
theorem writeMap_step_values (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (name : String) (keyTy valueTy : Ty)
    (keyExpr : Expr keyTy) (valueExpr : Expr valueTy)
    (after : SourceEffects.Frame) (keyAdmission : ScalarExpression keyExpr)
    (valueAdmission : ScalarExpression valueExpr)
    (modulus : ctx.modulus = Field.modulus)
    (success : SourceEffects.step ctx (.writeMap name keyTy valueTy keyExpr valueExpr)
      (env, state) = .ok after) :
    ∃ key : keyTy.Denote, ∃ value : valueTy.Denote, ∃ entries,
      keyExpr.eval ctx env = .ok key ∧ valueExpr.eval ctx env = .ok value ∧
      Canonical keyTy key ∧ Canonical valueTy value ∧
      state.maps.lookup name = some entries ∧
      after = (env, {state with maps := SourceEffects.updateEntry name (SourceEffects.updateEntry (Value.pack keyTy key) (Value.pack valueTy value) entries) state.maps}) := by
  have successful : ∃ finalEnv finalState,
      runEffectsWithEnv ctx [.writeMap name keyTy valueTy keyExpr valueExpr] env state =
        .ok (finalEnv, finalState) := by
    cases after with
    | mk finalEnv finalState =>
      exact ⟨finalEnv, finalState, by simpa [SourceEffects.step] using success⟩
  have sourceTargetAllowed :=
    runEffectsWithEnv_singleton_writeMap_success_sourceTargetAllowed
      ctx env state name keyTy valueTy keyExpr valueExpr successful
  have v2Unbound := runEffectsWithEnv_singleton_writeMap_success_v2Unbound
    ctx env state name keyTy valueTy keyExpr valueExpr successful
  have preflightAllowed : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧
        (name ≠ binding.pages ∨
          state.cells.lookup binding.marker = some (.bool false)) := by
    intro binding member
    rcases sourceTargetAllowed binding member with ⟨markerNe, rootNe, pagesSafe⟩
    refine ⟨markerNe, rootNe, ?_⟩
    rcases pagesSafe with pagesNe | ⟨markerFalse, _⟩
    · exact Or.inl pagesNe
    · exact Or.inr markerFalse
  have noPublishedPageWrite : ¬ ∃ binding, binding ∈ ctx.pagedBindings ∧
      binding.pages = name ∧ binding.root ∈ state.pagedPublished := by
    intro witness
    obtain ⟨binding, member, pagesEq, published⟩ := witness
    rcases (sourceTargetAllowed binding member).2.2 with pagesNe | ⟨_, rootUnpublished⟩
    · exact pagesNe pagesEq.symm
    · apply rootUnpublished
      exact (List.contains_iff_mem).2 published
  have noPublishedPageWriteBool : ctx.pagedBindings.any
      (fun binding => binding.pages == name &&
        state.pagedPublished.contains binding.root) = false :=
    list_any_eq_false_of_forall ctx.pagedBindings
      (fun binding => binding.pages == name &&
        state.pagedPublished.contains binding.root)
      (fun binding member => by
        by_cases pagesEq : binding.pages = name
        · have unpublished : binding.root ∉ state.pagedPublished := by
            intro published
            exact noPublishedPageWrite ⟨binding, member, pagesEq, published⟩
          simp [pagesEq, List.contains_iff_mem, unpublished]
        · simp [pagesEq])
  have sourceStepEq : SourceEffects.step ctx
      (.writeMap name keyTy valueTy keyExpr valueExpr) (env, state) =
      runEffectWithEnv ctx (.writeMap name keyTy valueTy keyExpr valueExpr) env state := by
    change runEffectsWithEnv ctx
      [.writeMap name keyTy valueTy keyExpr valueExpr] env state = _
    exact runEffectsWithEnv_singleton_preflightAllowed_writeMap ctx env state
      name keyTy valueTy keyExpr valueExpr preflightAllowed v2Unbound
  rw [sourceStepEq] at success
  cases keyEval : keyExpr.eval ctx env with
  | error message =>
    simp only [runEffectWithEnv, keyEval, Bind.bind, Except.bind] at success
    rw [noPublishedPageWriteBool] at success
    simp only [Bool.false_eq_true, ite_false] at success
    cases success
  | ok key =>
    cases valueEval : valueExpr.eval ctx env with
    | error message =>
      simp only [runEffectWithEnv, keyEval, valueEval, Bind.bind, Except.bind] at success
      rw [noPublishedPageWriteBool] at success
      simp only [Bool.false_eq_true, ite_false] at success
      cases success
    | ok value =>
      cases found : state.maps.lookup name with
      | none =>
        simp only [runEffectWithEnv, keyEval, valueEval, found, Bind.bind, Except.bind] at success
        rw [noPublishedPageWriteBool] at success
        change Except.error _ = .ok after at success
        cases success
      | some entries =>
        simp only [runEffectWithEnv, keyEval, valueEval, found, bind, Except.bind] at success
        rw [noPublishedPageWriteBool] at success
        simp only [Bool.false_eq_true, ite_false] at success
        split at success
        · simp at success
        · change Except.ok _ = .ok after at success
          exact ⟨key, value, entries, rfl, rfl,
            GenericStateEvaluationCanonical.expression_eval_canonical ctx env keyExpr
              keyAdmission key modulus keyEval,
            GenericStateEvaluationCanonical.expression_eval_canonical ctx env valueExpr
              valueAdmission value modulus valueEval,
            rfl, (Except.ok.inj success).symm⟩

end Noctium.Verification.GenericStateWriteSourceTrace
