import Noctium.Backend.Impact

namespace Noctium.Verification.GuardedEffectPrefix
open Backend

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

inductive ReadTraceEffect : Option (Expr .bool) → Effect → Prop where
  | unguarded_readCell (name destination : String) (ty : Ty) :
      ReadTraceEffect none (.readCell name destination ty)
  | unguarded_readMap (name destination : String) (keyTy valueTy : Ty)
      (key : Expr keyTy) :
      ReadTraceEffect none (.readMap name destination keyTy valueTy key)
  | unguarded_requireAbsent (name : String) (keyTy : Ty) (key : Expr keyTy) :
      ReadTraceEffect none (.requireAbsent name keyTy key)
  | unguarded_require (condition : Expr .bool) :
      ReadTraceEffect none (.require condition)
  | unguarded_writeCell (name : String) (ty : Ty) (value : Expr ty) :
      ReadTraceEffect none (.writeCell name ty value)
  | unguarded_writeMap (name : String) (keyTy valueTy : Ty)
      (key : Expr keyTy) (value : Expr valueTy) :
      ReadTraceEffect none (.writeMap name keyTy valueTy key value)
  | guarded_require (condition required : Expr .bool) :
      ReadTraceEffect (some condition) (.require required)
  | guarded_readCell (condition : Expr .bool) (name destination : String)
      (ty : Ty) :
      ReadTraceEffect (some condition) (.readCell name destination ty)
  | guarded_readMap (condition : Expr .bool) (name destination : String)
      (keyTy valueTy : Ty) (key : Expr keyTy) :
      ReadTraceEffect (some condition)
        (.readMap name destination keyTy valueTy key)
  | guarded_writeCell (condition : Expr .bool) (name : String) (ty : Ty)
      (value : Expr ty) :
      ReadTraceEffect (some condition) (.writeCell name ty value)
  | guarded_writeMap (condition : Expr .bool) (name : String)
      (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy) :
      ReadTraceEffect (some condition)
        (.writeMap name keyTy valueTy key value)

def ReadTraceNoPagedMapWrite (bindings : List PagedOpaqueBinding) : Effect → Prop
  | .writeMap name .. =>
      bindings.find? (fun binding => binding.pages == name) = none
  | _ => True

inductive ReadTraceSourceEffect : Effect → Prop where
  | readCell (name destination : String) (ty : Ty) :
      ReadTraceSourceEffect (.readCell name destination ty)
  | readMap (name destination : String) (keyTy valueTy : Ty)
      (key : Expr keyTy) :
      ReadTraceSourceEffect (.readMap name destination keyTy valueTy key)
  | requireAbsent (name : String) (keyTy : Ty) (key : Expr keyTy) :
      ReadTraceSourceEffect (.requireAbsent name keyTy key)
  | require (condition : Expr .bool) :
      ReadTraceSourceEffect (.require condition)
  | writeCell (name : String) (ty : Ty) (value : Expr ty) :
      ReadTraceSourceEffect (.writeCell name ty value)
  | writeMap (name : String) (keyTy valueTy : Ty)
      (key : Expr keyTy) (value : Expr valueTy) :
      ReadTraceSourceEffect (.writeMap name keyTy valueTy key value)

private theorem appendEffect_pagedBindings
    (state : List StateDecl) (effect : Effect) (before after : Impact.Plan)
    (scope : ReadTraceSourceEffect effect)
    (noPagedMapWrite : ReadTraceNoPagedMapWrite before.pagedBindings effect)
    (accepted : Impact.appendEffect state effect before = .ok after) :
    after.pagedBindings = before.pagedBindings := by
  cases scope with
  | readCell name destination ty =>
    simp only [Impact.appendEffect, bind_ok] at accepted
    rcases accepted with ⟨slot, _, value, _, result⟩
    cases result
    rfl
  | readMap name destination keyTy valueTy key =>
    simp only [Impact.appendEffect, bind_ok] at accepted
    rcases accepted with ⟨slot, _, aligned, _, stored, _, result⟩
    cases result
    rfl
  | requireAbsent name keyTy key =>
    simp only [Impact.appendEffect, bind_ok] at accepted
    rcases accepted with ⟨slot, _, aligned, _, result⟩
    cases result
    rfl
  | require condition =>
    simp only [Impact.appendEffect] at accepted
    cases accepted
    rfl
  | writeCell name ty value =>
    simp only [Impact.appendEffect, bind_ok] at accepted
    rcases accepted with ⟨slot, _, stored, _, result⟩
    cases result
    rfl
  | writeMap name keyTy valueTy key value =>
    cases h : before.pagedBindings.find? (fun binding => binding.pages == name) with
    | some _ => simp [ReadTraceNoPagedMapWrite, h] at noPagedMapWrite
    | none =>
      simp only [Impact.appendEffect, h, bind_ok] at accepted
      rcases accepted with ⟨plan, planAccepted, restAccepted⟩
      have planEq := Except.ok.inj planAccepted
      subst plan
      rcases restAccepted with ⟨slot, _, aligned, _, stored, _, result⟩
      simp only [Pure.pure, Except.pure] at result
      cases result
      rfl

theorem appendEffect_readCell_operation_suffix (state : List StateDecl)
    (name destination : String) (ty : Ty) (before after : Impact.Plan)
    (step : Impact.appendEffect state (.readCell name destination ty) before =
      .ok after) :
    ∃ slot value, after.operations = before.operations ++
      [.dup, .index slot, value] := by
  simp only [Impact.appendEffect, bind_ok] at step
  rcases step with ⟨slot, slotAccepted, value, valueAccepted, resultAccepted⟩
  cases resultAccepted
  exact ⟨slot, value, rfl⟩

private theorem appendEffect_readCell_read_suffix (state : List StateDecl)
    (name destination : String) (ty : Ty) (before after : Impact.Plan)
    (step : Impact.appendEffect state (.readCell name destination ty) before =
      .ok after) :
    ∃ read, after.reads = before.reads ++ [read] ∧
      read.name = destination ∧ read.ty = ty ∧ read.components = [] := by
  simp only [Impact.appendEffect, bind_ok] at step
  rcases step with ⟨slot, slotAccepted, value, valueAccepted, resultAccepted⟩
  simp only [Pure.pure, Except.pure] at resultAccepted
  have stateEq := Except.ok.inj resultAccepted
  let read : Impact.Read :=
    after.reads[before.reads.length]?.getD {name := destination, ty}
  have readsShape : after.reads = before.reads ++ [read] := by
    simp [read, stateEq.symm]
  exact ⟨read, readsShape, by simp [read, stateEq.symm],
    by simp [read, stateEq.symm], by simp [read, stateEq.symm]⟩

private theorem appendEffectWithActivity_readCell_wrapper_shape
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (condition : Expr .bool) (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state (.readCell name destination ty)
      (some condition) before = .ok after) :
    ∃ result read,
      Impact.appendEffect state (.readCell name destination ty) before = .ok result ∧
      result.reads[before.reads.length]? = some read ∧
      {result with
        reads := result.reads.take before.reads.length ++
          [{read with guard := some condition}]
        activityGuards :=
          (if before.activityGuards.isEmpty then
            List.replicate before.operations.length none else before.activityGuards) ++
            List.replicate (result.operations.length - before.operations.length)
              (some condition)} = after := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  rcases step with ⟨lowered, loweredAccepted, result, appendAccepted, wrapperAccepted⟩
  have effectShape : lowered = .readCell name destination ty := by
    change Except.ok (.readCell name destination ty) = Except.ok lowered at loweredAccepted
    exact (Except.ok.inj loweredAccepted).symm
  subst lowered
  cases readFound : result.reads[before.reads.length]? with
  | none => simp [readFound] at wrapperAccepted
  | some read =>
    simp only [readFound, Pure.pure, Except.pure] at wrapperAccepted
    exact ⟨result, read, appendAccepted, readFound, Except.ok.inj wrapperAccepted⟩

private theorem appendEffect_readCell_empty_plan_chunk
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (before after base : Impact.Plan)
    (step : Impact.appendEffect state (.readCell name destination ty) before = .ok after)
    (emptyStep : Impact.appendEffect state (.readCell name destination ty) {} = .ok base) :
    ∃ slot value read,
      after.operations = before.operations ++ [.dup, .index slot, value] ∧
      base.operations = [.dup, .index slot, value] ∧
      after.reads = before.reads ++ [read] ∧ base.reads = [read] := by
  simp only [Impact.appendEffect, bind_ok] at step emptyStep
  rcases step with ⟨slot, slotAccepted, value, valueAccepted, resultAccepted⟩
  rcases emptyStep with
    ⟨emptySlot, emptySlotAccepted, emptyValue, emptyValueAccepted, emptyResultAccepted⟩
  have slotEq : slot = emptySlot :=
    Except.ok.inj (slotAccepted.symm.trans emptySlotAccepted)
  subst emptySlot
  have valueEq : value = emptyValue :=
    Except.ok.inj (valueAccepted.symm.trans emptyValueAccepted)
  subst emptyValue
  simp only [Pure.pure, Except.pure] at resultAccepted emptyResultAccepted
  have resultEq := Except.ok.inj resultAccepted
  have emptyResultEq := Except.ok.inj emptyResultAccepted
  cases resultEq
  cases emptyResultEq
  exact ⟨slot, value, _, rfl, by simp, rfl, by simp⟩

theorem appendEffect_writeCell_operation_suffix (state : List StateDecl)
    (name : String) (ty : Ty) (value : Expr ty) (before after : Impact.Plan)
    (step : Impact.appendEffect state (.writeCell name ty value) before =
      .ok after) :
    ∃ slot stored, after.operations = before.operations ++
      [.push (.field (.native slot)), stored, .insert 1] := by
  simp only [Impact.appendEffect, bind_ok] at step
  rcases step with ⟨slot, slotAccepted, stored, storedAccepted, resultAccepted⟩
  cases resultAccepted
  exact ⟨slot, stored, rfl⟩

theorem appendEffect_readMap_operation_suffix (state : List StateDecl)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (before after : Impact.Plan)
    (step : Impact.appendEffect state
      (.readMap name destination keyTy valueTy key) before = .ok after) :
    ∃ slot alignedKey stored, after.operations = before.operations ++
      [.dup, .mapIndex slot alignedKey, stored] := by
  simp only [Impact.appendEffect, bind_ok] at step
  rcases step with ⟨slot, slotAccepted, alignedKey, keyAccepted,
    stored, storedAccepted, resultAccepted⟩
  cases resultAccepted
  exact ⟨slot, alignedKey, stored, rfl⟩

/-- Plain Map reads append one descriptor for the actual destination. -/
theorem appendEffect_readMap_read_suffix (state : List StateDecl)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (before after : Impact.Plan)
    (step : Impact.appendEffect state (.readMap name destination keyTy valueTy key)
      before = .ok after) :
    after.reads = before.reads ++ [{name := destination, ty := valueTy}] := by
  simp only [Impact.appendEffect, bind_ok] at step
  obtain ⟨_, _, _, _, _, _, result⟩ := step
  cases result
  rfl

theorem appendEffect_writeMap_operation_suffix (state : List StateDecl)
    (name : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (value : Expr valueTy) (before after : Impact.Plan)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (step : Impact.appendEffect state
      (.writeMap name keyTy valueTy key value) before = .ok after) :
    ∃ slot, ∃ keyPush : Impact.Op, ∃ stored,
      after.operations = before.operations ++
        [.index slot true, keyPush, stored, .insert 2] := by
  cases h : before.pagedBindings.find? (fun binding => binding.pages == name) with
  | some _ => simp [h] at noPagedBinding
  | none =>
      simp only [Impact.appendEffect, h] at step
      simp only [bind_ok] at step
      rcases step with ⟨plan, planAccepted, restAccepted⟩
      change Except.ok before = Except.ok plan at planAccepted
      have planEq := Except.ok.inj planAccepted
      subst plan
      rcases restAccepted with ⟨slot, slotAccepted, _alignedKey, keyAccepted,
        stored, storedAccepted, resultAccepted⟩
      simp only [Pure.pure, Except.pure] at resultAccepted
      cases resultAccepted
      exact ⟨slot, _, stored, rfl⟩

/-- Without a guard, the wrapper retains the exact operations and reads
from the source effect, including when an earlier effect had a guard. -/
theorem appendEffectWithActivity_none_result
    (state : List StateDecl) (effect : Effect) (before after : Impact.Plan)
    (accepted : Impact.appendEffectWithActivity state effect none before = .ok after) :
    ∃ result, Impact.appendEffect state effect before = .ok result ∧
      after.operations = result.operations ∧ after.reads = result.reads := by
  have shape : Impact.appendEffectWithActivity state effect none before = (do
      let result ← Impact.appendEffect state effect before
      if before.activityGuards.isEmpty then
        pure result
      else
        let guards := before.activityGuards ++
          List.replicate (result.operations.length - before.operations.length) none
        pure ({result with activityGuards := guards} : Impact.Plan)) := by
    cases effect <;> rfl
  rw [shape, bind_ok] at accepted
  obtain ⟨result, appended, finished⟩ := accepted
  refine ⟨result, appended, ?_⟩
  split at finished <;> cases finished <;> exact ⟨rfl, rfl⟩

private theorem appendEffectWithActivity_none_pagedBindings
    (state : List StateDecl) (effect : Effect) (before after : Impact.Plan)
    (accepted : Impact.appendEffectWithActivity state effect none before = .ok after) :
    ∃ result, Impact.appendEffect state effect before = .ok result ∧
      after.pagedBindings = result.pagedBindings := by
  have shape : Impact.appendEffectWithActivity state effect none before = (do
      let result ← Impact.appendEffect state effect before
      if before.activityGuards.isEmpty then
        pure result
      else
        let guards := before.activityGuards ++
          List.replicate (result.operations.length - before.operations.length) none
        pure ({result with activityGuards := guards} : Impact.Plan)) := by
    cases effect <;> rfl
  rw [shape, bind_ok] at accepted
  obtain ⟨result, appended, finished⟩ := accepted
  refine ⟨result, appended, ?_⟩
  split at finished <;> cases finished <;> rfl

private theorem readCell_empty_of_raw
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (before raw : Impact.Plan)
    (appended : Impact.appendEffect state (.readCell name destination ty) before = .ok raw) :
    ∃ base, Impact.appendEffect state (.readCell name destination ty) {} = .ok base ∧
      raw.operations = before.operations ++ base.operations := by
  simp only [Impact.appendEffect, bind_ok] at appended
  obtain ⟨slot, chosenSlot, value, storedValue, result⟩ := appended
  let base : Impact.Plan :=
    {operations := raw.operations.drop before.operations.length,
      reads := raw.reads.drop before.reads.length}
  have exactRaw := Except.ok.inj result
  refine ⟨base, ?_, ?_⟩
  · simp only [Impact.appendEffect, bind_ok]
    refine ⟨slot, chosenSlot, value, storedValue, ?_⟩
    simp [base, ← exactRaw, Pure.pure, Except.pure]
  · rw [← exactRaw]
    simp [base, ← exactRaw]

/-- An unguarded Cell read appends the operation chunk from its empty-plan step. -/
theorem appendEffectWithActivity_unguarded_readCell_chunk
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (before after : Impact.Plan)
    (accepted : Impact.appendEffectWithActivity state (.readCell name destination ty)
      none before = .ok after) :
    ∃ base, Impact.appendEffect state (.readCell name destination ty) {} = .ok base ∧
      after.operations = before.operations ++ base.operations := by
  obtain ⟨raw, appended, wrappedOperations, _⟩ :=
    appendEffectWithActivity_none_result state (.readCell name destination ty) before after accepted
  obtain ⟨base, empty, exactOperations⟩ := readCell_empty_of_raw state name destination ty before raw appended
  exact ⟨base, empty, wrappedOperations.trans exactOperations⟩

/-- A successful guarded or ordinary Cell read has a corresponding empty-plan step. -/
theorem appendEffectWithActivity_readCell_empty_plan
    (state : List StateDecl) (name destination : String) (ty : Ty) (guard : Option (Expr .bool))
    (before after : Impact.Plan)
    (accepted : Impact.appendEffectWithActivity state (.readCell name destination ty)
      guard before = .ok after) :
    ∃ base, Impact.appendEffect state (.readCell name destination ty) {} = .ok base := by
  cases guard with
  | none =>
    obtain ⟨base, empty, _⟩ :=
      appendEffectWithActivity_unguarded_readCell_chunk state name destination ty before after accepted
    exact ⟨base, empty⟩
  | some condition =>
    obtain ⟨raw, _, appended, _, _⟩ :=
      appendEffectWithActivity_readCell_wrapper_shape state name destination ty condition before after accepted
    obtain ⟨base, empty, _⟩ := readCell_empty_of_raw state name destination ty before raw appended
    exact ⟨base, empty⟩

/-- A raw write appends the same operations as its accepted empty-plan step. -/
theorem appendEffect_writeCell_chunk
    (state : List StateDecl) (name : String) (ty : Ty) (value : Expr ty)
    (before result : Impact.Plan)
    (accepted : Impact.appendEffect state (.writeCell name ty value)
      before = .ok result) :
    ∃ base, Impact.appendEffect state (.writeCell name ty value) {} = .ok base ∧
      result.operations = before.operations ++ base.operations := by
  simp only [Impact.appendEffect, bind_ok] at accepted
  obtain ⟨slot, slotAccepted, stored, storeAccepted, finished⟩ := accepted
  cases finished
  let base : Impact.Plan :=
    {operations := [.push (.field (.native slot)), stored, .insert 1]}
  refine ⟨base, ?_, rfl⟩
  simp only [Impact.appendEffect, bind_ok]
  exact ⟨slot, slotAccepted, stored, storeAccepted, rfl⟩

/-- A raw write appends the same operations as its accepted empty-plan step. -/
theorem appendEffect_writeMap_chunk
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (before result : Impact.Plan)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (accepted : Impact.appendEffect state (.writeMap name keyTy valueTy key value)
      before = .ok result) :
    ∃ base, Impact.appendEffect state (.writeMap name keyTy valueTy key value) {} = .ok base ∧
      result.operations = before.operations ++ base.operations := by
  cases h : before.pagedBindings.find? (fun binding => binding.pages == name) with
  | some _ => simp [h] at noPagedBinding
  | none =>
      simp only [Impact.appendEffect, h] at accepted
      simp only [bind_ok] at accepted
      rcases accepted with ⟨plan, planAccepted, restAccepted⟩
      change Except.ok before = Except.ok plan at planAccepted
      have planEq := Except.ok.inj planAccepted
      subst plan
      obtain ⟨slot, slotAccepted, aligned, keyAccepted, stored, storeAccepted, finished⟩ := restAccepted
      simp only [Pure.pure, Except.pure] at finished
      let base : Impact.Plan := {operations := result.operations.drop before.operations.length}
      have exactResult := Except.ok.inj finished
      refine ⟨base, ?_, ?_⟩
      · simp only [Impact.appendEffect, List.find?_nil, bind_ok]
        refine ⟨{}, rfl, ?_⟩
        refine ⟨slot, slotAccepted, ?_⟩
        refine ⟨aligned, keyAccepted, ?_⟩
        refine ⟨stored, storeAccepted, ?_⟩
        simp [base, ← exactResult, Pure.pure, Except.pure]
      · rw [← exactResult]
        simp [base, ← exactResult]

/-- A write to a bound paged Map first checks its marker, then appends the
ordinary Map insertion operations. The empty-plan base names only that Map
suffix, so callers can reason about the marker check and state update as two
separate VM segments. -/
theorem appendEffect_writeMap_paged_chunk_with_marker_evidence
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (before result : Impact.Plan)
    (bindingIsBound : before.pagedBindings.find?
      (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy key value) before = .ok result) :
    ∃ binding markerSlot base,
      before.pagedBindings.find? (fun binding => binding.pages == name) = some binding ∧
      Impact.appendEffect state (.writeMap name keyTy valueTy key value) {} = .ok base ∧
      result.operations = before.operations ++
        [.dup, .index markerSlot,
          .popeq (.field (.cast .native
            (.ref (toString "_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)))] ++
          base.operations ∧
      result.reads = before.reads ++
        [{name := toString "_noctium_paged_marker_" ++ before.reads.length.repr, ty := .bool}] ∧
      result.guards = before.guards ++
        [.eq (.ref (toString "_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)
          (.bool false)] ∧
      result.pagedBindings = before.pagedBindings ∧
      result.activityGuards = before.activityGuards ∧
      state.findIdx? (·.name == binding.marker) = some markerSlot ∧
      (∃ declaration, declaration ∈ state ∧ declaration.name = binding.marker ∧
        declaration.kind = .cell .bool) := by
  obtain ⟨binding, markerSlot, slot, alignedKey, stored, bindingAt,
      operationsShape, readsShape, guardsShape, bindingsShape, activityShape,
      markerLocated, markerDeclaration⟩ :=
    Impact.appendEffect_pagedMapWrite_operation_shape_with_marker_evidence
      state name keyTy valueTy key value before result bindingIsBound accepted
  simp only [Impact.appendEffect, bindingAt, bind_ok] at accepted
  rcases accepted with ⟨preflight, preflightAccepted, slot', slotAccepted,
    alignedKey', keyAccepted, stored', storedAccepted, resultAccepted⟩
  let markerPrefix : List Impact.Op :=
    [.dup, .index markerSlot,
      .popeq (.field (.cast .native
        (.ref (toString "_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)))]
  let opPrefix := before.operations ++ markerPrefix
  let base : Impact.Plan := {operations := result.operations.drop opPrefix.length}
  have resultLengthShaped : result.operations.length = before.operations.length + 7 := by
    rw [operationsShape]
    simp [List.length_append, List.length_cons]
  have resultLengthRaw : result.operations.length = preflight.operations.length + 4 := by
    have resultEq := Except.ok.inj resultAccepted
    rw [← resultEq]
    simp [List.length_append, List.length_cons]
  have preflightLength : preflight.operations.length = before.operations.length + 3 := by
    omega
  have prefixLength : opPrefix.length = preflight.operations.length := by
    simp [opPrefix, markerPrefix, preflightLength]
  have baseAccepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy key value) {} = .ok base := by
    simp only [Impact.appendEffect, List.find?_nil, bind_ok]
    refine ⟨{}, rfl, slot', slotAccepted, alignedKey', keyAccepted, stored', storedAccepted, ?_⟩
    have resultEq := Except.ok.inj resultAccepted
    simp only [base]
    rw [← resultEq]
    simp [opPrefix, markerPrefix, preflightLength, Pure.pure, Except.pure]
  have prefixTake : result.operations.take opPrefix.length = opPrefix := by
    rw [operationsShape]
    change List.take opPrefix.length (opPrefix ++ _) = opPrefix
    rw [List.take_append_of_le_length (l₁ := opPrefix)
      (i := opPrefix.length) (by simp [opPrefix, markerPrefix])]
    simp
  have resultOperations : result.operations = before.operations ++ markerPrefix ++ base.operations := by
    have decomposition := (List.take_append_drop opPrefix.length result.operations).symm
    rw [prefixTake] at decomposition
    simpa [opPrefix, base] using decomposition
  refine ⟨binding, markerSlot, base, bindingAt, baseAccepted, ?_, readsShape,
    guardsShape, bindingsShape, activityShape, markerLocated, markerDeclaration⟩
  exact resultOperations

/-- A raw write to a bound paged Map appends its marker check before the
ordinary Map insertion operations. -/
theorem appendEffect_writeMap_paged_chunk
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (before result : Impact.Plan)
    (bindingIsBound : before.pagedBindings.find?
      (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy key value) before = .ok result) :
    ∃ binding markerSlot base,
      before.pagedBindings.find? (fun binding => binding.pages == name) = some binding ∧
      Impact.appendEffect state (.writeMap name keyTy valueTy key value) {} = .ok base ∧
      result.operations = before.operations ++
        [.dup, .index markerSlot,
          .popeq (.field (.cast .native
            (.ref (toString "_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)))] ++
          base.operations ∧
      result.reads = before.reads ++
        [{name := toString "_noctium_paged_marker_" ++ before.reads.length.repr, ty := .bool}] ∧
      result.guards = before.guards ++
        [.eq (.ref (toString "_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)
          (.bool false)] ∧
      result.pagedBindings = before.pagedBindings ∧
      result.activityGuards = before.activityGuards := by
  obtain ⟨binding, markerSlot, base, bindingAt, baseAccepted,
    operations, reads, guards, bindings, activityGuards, _, _⟩ :=
    appendEffect_writeMap_paged_chunk_with_marker_evidence
      state name keyTy valueTy key value before result bindingIsBound accepted
  exact ⟨binding, markerSlot, base, bindingAt, baseAccepted,
    operations, reads, guards, bindings, activityGuards⟩

/-- An unguarded production Cell write appends exactly its empty-plan
operations, following the actual operations already emitted. -/
theorem appendEffectWithActivity_unguarded_writeCell_chunk
    (state : List StateDecl) (name : String) (ty : Ty) (value : Expr ty)
    (before after : Impact.Plan)
    (accepted : Impact.appendEffectWithActivity state (.writeCell name ty value)
      none before = .ok after) :
    ∃ base, Impact.appendEffect state (.writeCell name ty value) {} = .ok base ∧
      after.operations = before.operations ++ base.operations := by
  obtain ⟨result, appended, operations, _⟩ := appendEffectWithActivity_none_result
    state (.writeCell name ty value) before after accepted
  obtain ⟨base, emptyAccepted, rawOperations⟩ := appendEffect_writeCell_chunk
    state name ty value before result appended
  exact ⟨base, emptyAccepted, operations.trans rawOperations⟩

/-- An unguarded production Map write appends its exact key, value and
insertion operations, independently of the previous transcript length. -/
theorem appendEffectWithActivity_unguarded_writeMap_chunk
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (before after : Impact.Plan)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (accepted : Impact.appendEffectWithActivity state (.writeMap name keyTy valueTy key value)
      none before = .ok after) :
    ∃ base, Impact.appendEffect state (.writeMap name keyTy valueTy key value) {} = .ok base ∧
      after.operations = before.operations ++ base.operations := by
  obtain ⟨result, appended, operations, _⟩ := appendEffectWithActivity_none_result
    state (.writeMap name keyTy valueTy key value) before after accepted
  obtain ⟨base, emptyAccepted, rawOperations⟩ := appendEffect_writeMap_chunk
    state name keyTy valueTy key value before result noPagedBinding appended
  exact ⟨base, emptyAccepted, operations.trans rawOperations⟩

/-- An unguarded non-paged production Map write preserves the accumulated
read descriptors. A write to a bound `pages` Map also appends its marker check,
so this read-tape fact requires the explicit no-matching-binding premise. -/
theorem appendEffectWithActivity_unguarded_writeMap_no_reads
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (before after : Impact.Plan)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (accepted : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) none before = .ok after) :
    after.reads = before.reads := by
  obtain ⟨raw, appended, _, sameReads⟩ :=
    appendEffectWithActivity_none_result state
      (.writeMap name keyTy valueTy key value) before after accepted
  cases h : before.pagedBindings.find? (fun binding => binding.pages == name) with
  | some _ => simp [h] at noPagedBinding
  | none =>
    simp only [Impact.appendEffect, h, bind_ok] at appended
    rcases appended with ⟨plan, planAccepted, restAccepted⟩
    have planEq := Except.ok.inj planAccepted
    subst plan
    rcases restAccepted with ⟨slot, _, aligned, _, stored, _, result⟩
    simp only [Pure.pure, Except.pure] at result
    cases result
    exact sameReads.trans rfl

theorem appendEffectWithActivity_readCell_operation_suffix
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (condition : Expr .bool) (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state (.readCell name destination ty)
      (some condition) before = .ok after) :
    ∃ slot value, after.operations = before.operations ++
      [.dup, .index slot, value] := by
  obtain ⟨result, _, appendAccepted, _, wrapperShape⟩ :=
    appendEffectWithActivity_readCell_wrapper_shape state name destination ty condition
      before after step
  obtain ⟨slot, value, operationsShape⟩ :=
    appendEffect_readCell_operation_suffix state name destination ty before result appendAccepted
  have wrappedOperations : after.operations = result.operations := by
    exact (congrArg Impact.Plan.operations wrapperShape).symm
  exact ⟨slot, value, wrappedOperations.trans operationsShape⟩

/-- A guarded cell read appends the same destination and type as its source
effect, binds that read to the source condition, and assigns the guard to all
three appended operations. Existing guard prefixes retain their padding rule. -/
theorem appendEffectWithActivity_readCell_provenance
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (condition : Expr .bool) (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state (.readCell name destination ty)
      (some condition) before = .ok after) :
    ∃ slot value read,
      read.name = destination ∧ read.ty = ty ∧ read.guard = some condition ∧
      after.reads = before.reads ++ [read] ∧
      after.operations = before.operations ++ [.dup, .index slot, value] ∧
      after.activityGuards =
        (if before.activityGuards.isEmpty then
          List.replicate before.operations.length none else before.activityGuards) ++
          List.replicate 3 (some condition) := by
  obtain ⟨result, wrapperRead, appendAccepted, wrapperReadAt, wrapperShape⟩ :=
    appendEffectWithActivity_readCell_wrapper_shape state name destination ty condition
      before after step
  obtain ⟨sourceRead, readsShape, sourceName, sourceTy, _⟩ :=
    appendEffect_readCell_read_suffix state name destination ty before result appendAccepted
  have sourceReadAt : result.reads[before.reads.length]? = some sourceRead := by
    rw [readsShape]
    simp
  have wrapperReadEq : wrapperRead = sourceRead :=
    Option.some.inj (wrapperReadAt.symm.trans sourceReadAt)
  obtain ⟨slot, value, operationShape⟩ :=
    appendEffect_readCell_operation_suffix state name destination ty before result appendAccepted
  let read : Impact.Read := {sourceRead with guard := some condition}
  have readFields : read.name = destination ∧ read.ty = ty ∧
      read.guard = some condition := by
    exact ⟨by simpa [read] using sourceName,
      by simpa [read] using sourceTy, rfl⟩
  have readsOut : after.reads = before.reads ++ [read] := by
    have projected := congrArg (fun plan : Impact.Plan => plan.reads) wrapperShape
    have updatedReads :
        result.reads.take before.reads.length ++
          [{wrapperRead with guard := some condition}] = before.reads ++ [read] := by
      rw [wrapperReadEq, readsShape]
      simp [read]
    exact projected.symm.trans updatedReads
  have operationsOut : after.operations = before.operations ++
      [.dup, .index slot, value] := by
    have projected := congrArg Impact.Plan.operations wrapperShape
    exact projected.symm.trans operationShape
  have operationCount : result.operations.length = before.operations.length + 3 := by
    rw [operationShape, List.length_append]
    simp
  have appendedCount : result.operations.length - before.operations.length = 3 := by
    omega
  have guardsOut : after.activityGuards =
      (if before.activityGuards.isEmpty then
        List.replicate before.operations.length none else before.activityGuards) ++
        List.replicate 3 (some condition) := by
    have projected := congrArg Impact.Plan.activityGuards wrapperShape
    calc
      after.activityGuards =
          (if before.activityGuards.isEmpty then
            List.replicate before.operations.length none else before.activityGuards) ++
            List.replicate (result.operations.length - before.operations.length)
              (some condition) := projected.symm
      _ = (if before.activityGuards.isEmpty then
          List.replicate before.operations.length none else before.activityGuards) ++
          List.replicate 3 (some condition) := by rw [appendedCount]
  exact ⟨slot, value, read, readFields.1, readFields.2.1, readFields.2.2,
    readsOut, operationsOut, guardsOut⟩

theorem appendEffectWithActivity_readCell_components_empty
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (condition : Expr .bool) (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state (.readCell name destination ty)
      (some condition) before = .ok after) :
    ∃ read, after.reads = before.reads ++ [read] ∧ read.components = [] := by
  obtain ⟨result, wrapperRead, appendAccepted, wrapperReadAt, wrapperShape⟩ :=
    appendEffectWithActivity_readCell_wrapper_shape state name destination ty condition
      before after step
  obtain ⟨sourceRead, readsShape, _, _, sourceComponents⟩ :=
    appendEffect_readCell_read_suffix state name destination ty before result appendAccepted
  have sourceReadAt : result.reads[before.reads.length]? = some sourceRead := by
    rw [readsShape]
    simp
  have wrapperReadEq : wrapperRead = sourceRead :=
    Option.some.inj (wrapperReadAt.symm.trans sourceReadAt)
  let read : Impact.Read := {sourceRead with guard := some condition}
  have readsOut : after.reads = before.reads ++ [read] := by
    have projected := congrArg (fun plan : Impact.Plan => plan.reads) wrapperShape
    have updatedReads :
        result.reads.take before.reads.length ++
          [{wrapperRead with guard := some condition}] = before.reads ++ [read] := by
      rw [wrapperReadEq, readsShape]
      simp [read]
    exact projected.symm.trans updatedReads
  exact ⟨read, readsOut, by simp [read, sourceComponents]⟩

/-- A guarded cell read appends the same operations as an unguarded
empty-plan read, with the source guard attached to its read descriptor. -/
theorem appendEffectWithActivity_readCell_empty_chunk
    (state : List StateDecl) (name destination : String) (ty : Ty)
    (condition : Expr .bool) (before after base : Impact.Plan)
    (guardedStep : Impact.appendEffectWithActivity state
      (.readCell name destination ty) (some condition) before = .ok after)
    (emptyStep : Impact.appendEffect state (.readCell name destination ty) {} = .ok base) :
    after.operations = before.operations ++ base.operations ∧
      after.reads = before.reads ++
        base.reads.map (fun read => {read with guard := some condition}) := by
  obtain ⟨result, wrapperRead, appendAccepted, wrapperReadAt, wrapperShape⟩ :=
    appendEffectWithActivity_readCell_wrapper_shape state name destination ty condition
      before after guardedStep
  obtain ⟨slot, value, sourceRead, resultOperations, baseOperations,
    resultReads, baseReads⟩ := appendEffect_readCell_empty_plan_chunk
      state name destination ty before result base appendAccepted emptyStep
  have sourceReadAt : result.reads[before.reads.length]? = some sourceRead := by
    rw [resultReads]
    simp
  have wrapperReadEq : wrapperRead = sourceRead :=
    Option.some.inj (wrapperReadAt.symm.trans sourceReadAt)
  have operationsOut : after.operations = before.operations ++ base.operations := by
    have projected := congrArg Impact.Plan.operations wrapperShape
    calc
      after.operations = result.operations := projected.symm
      _ = before.operations ++ [.dup, .index slot, value] := resultOperations
      _ = before.operations ++ base.operations := by rw [baseOperations]
  have readsOut : after.reads = before.reads ++
      base.reads.map (fun read => {read with guard := some condition}) := by
    have projected := congrArg (fun plan : Impact.Plan => plan.reads) wrapperShape
    have updatedReads :
        result.reads.take before.reads.length ++
          [{wrapperRead with guard := some condition}] =
        before.reads ++ [{sourceRead with guard := some condition}] := by
      rw [wrapperReadEq, resultReads]
      simp
    calc
      after.reads = before.reads ++ [{sourceRead with guard := some condition}] :=
        projected.symm.trans updatedReads
      _ = before.reads ++ base.reads.map (fun read =>
          {read with guard := some condition}) := by
        rw [baseReads]
        simp
  exact ⟨operationsOut, readsOut⟩

theorem appendEffectWithActivity_writeCell_operation_suffix
    (state : List StateDecl) (name : String) (ty : Ty) (value : Expr ty)
    (condition : Expr .bool) (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state (.writeCell name ty value)
      (some condition) before = .ok after) :
    ∃ slot stored, after.operations = before.operations ++
      [.push (.field (.native slot)), stored, .insert 1] := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  rcases step with ⟨lowered, loweredAccepted, result, appendAccepted, wrapperAccepted⟩
  have effectShape : ∃ guardedValue,
      lowered = .writeCell name ty guardedValue := by
    simp only [Pure.pure, Except.pure] at loweredAccepted
    cases loweredAccepted
    exact ⟨_, rfl⟩
  obtain ⟨guardedValue, rfl⟩ := effectShape
  obtain ⟨slot, stored, operationsShape⟩ :=
    appendEffect_writeCell_operation_suffix state name ty _ before result appendAccepted
  have wrappedOperations : after.operations = result.operations := by
    have projected := congrArg (Except.map Impact.Plan.operations) wrapperAccepted
    simp only [Pure.pure, Except.pure, Except.map] at projected
    exact (Except.ok.inj projected).symm
  exact ⟨slot, stored, wrappedOperations.trans operationsShape⟩

theorem appendEffectWithActivity_readMap_operation_suffix
    (state : List StateDecl) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (condition : Expr .bool)
    (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state
      (.readMap name destination keyTy valueTy key) (some condition) before =
      .ok after) :
    ∃ slot, ∃ alignedKey : Impact.Aligned, ∃ stored,
      after.operations = before.operations ++
        [.dup, .mapIndex slot alignedKey, stored] := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  rcases step with ⟨lowered, loweredAccepted, result, appendAccepted, wrapperAccepted⟩
  have effectShape : ∃ guardedKey : Expr keyTy,
      lowered = .readMap name destination keyTy valueTy guardedKey := by
    simp only [Pure.pure, Except.pure] at loweredAccepted
    cases loweredAccepted
    exact ⟨_, rfl⟩
  obtain ⟨guardedKey, rfl⟩ := effectShape
  obtain ⟨slot, alignedKey, stored, operationsShape⟩ :=
    appendEffect_readMap_operation_suffix state name destination keyTy valueTy _
      before result appendAccepted
  have wrappedOperations : after.operations = result.operations := by
    cases readFound : result.reads[before.reads.length]? with
    | none => simp [readFound] at wrapperAccepted
    | some read =>
      have projected := congrArg (Except.map Impact.Plan.operations) wrapperAccepted
      simp only [readFound, Pure.pure, Except.pure, Except.map] at projected
      exact (Except.ok.inj projected).symm
  exact ⟨slot, alignedKey, stored, wrappedOperations.trans operationsShape⟩

/-- A guarded plain Map read keeps the actual destination and type after
the lowering totalizes its key. The wrapper attaches the source condition. -/
theorem appendEffectWithActivity_readMap_read_suffix
    (state : List StateDecl) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (condition : Expr .bool)
    (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state
      (.readMap name destination keyTy valueTy key) (some condition) before = .ok after) :
    after.reads = before.reads ++ [{name := destination, ty := valueTy, guard := some condition}] := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  obtain ⟨lowered, lowerAccepted, raw, appendAccepted, wrapperAccepted⟩ := step
  have loweredShape : ∃ guardedKey : Expr keyTy,
      lowered = .readMap name destination keyTy valueTy guardedKey := by
    simp only [Pure.pure, Except.pure] at lowerAccepted
    cases lowerAccepted
    exact ⟨_, rfl⟩
  obtain ⟨guardedKey, rfl⟩ := loweredShape
  have reads := appendEffect_readMap_read_suffix state name destination keyTy valueTy
    guardedKey before raw appendAccepted
  have readFound : raw.reads[before.reads.length]? = some {name := destination, ty := valueTy} := by
    rw [reads]
    simp
  have projected := congrArg (Except.map Impact.Plan.reads) wrapperAccepted
  simp only [readFound, Pure.pure, Except.pure, Except.map] at projected
  rw [← Except.ok.inj projected]
  simp [reads]

theorem appendEffectWithActivity_writeMap_operation_suffix
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (condition : Expr .bool)
    (before after : Impact.Plan)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (step : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) (some condition) before =
      .ok after) :
    ∃ slot, ∃ keyPush : Impact.Op, ∃ stored,
      after.operations = before.operations ++
        [.index slot true, keyPush, stored, .insert 2] := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  rcases step with ⟨lowered, loweredAccepted, result, appendAccepted, wrapperAccepted⟩
  have effectShape : ∃ guardedKey : Expr keyTy, ∃ guardedValue : Expr valueTy,
      lowered = .writeMap name keyTy valueTy guardedKey guardedValue := by
    simp only [Pure.pure, Except.pure] at loweredAccepted
    cases loweredAccepted
    exact ⟨_, _, rfl⟩
  obtain ⟨guardedKey, guardedValue, rfl⟩ := effectShape
  obtain ⟨slot, keyPush, stored, operationsShape⟩ :=
    appendEffect_writeMap_operation_suffix state name keyTy valueTy _ _ before result
      noPagedBinding appendAccepted
  have wrappedOperations : after.operations = result.operations := by
    have projected := congrArg (Except.map Impact.Plan.operations) wrapperAccepted
    simp only [Pure.pure, Except.pure, Except.map] at projected
    exact (Except.ok.inj projected).symm
  exact ⟨slot, keyPush, stored,
    wrappedOperations.trans operationsShape⟩

/-- A guarded production Cell write changes operations and activity guards,
but does not append a read descriptor. -/
theorem appendEffectWithActivity_guarded_writeCell_no_reads
    (state : List StateDecl) (name : String) (ty : Ty) (value : Expr ty)
    (condition : Expr .bool) (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state (.writeCell name ty value)
      (some condition) before = .ok after) :
    after.reads = before.reads := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  rcases step with ⟨lowered, loweredAccepted, result, appendAccepted, wrapperAccepted⟩
  have effectShape : ∃ guardedValue,
      lowered = .writeCell name ty guardedValue := by
    simp only [Pure.pure, Except.pure] at loweredAccepted
    cases loweredAccepted
    exact ⟨_, rfl⟩
  obtain ⟨guardedValue, rfl⟩ := effectShape
  simp only [Impact.appendEffect, bind_ok] at appendAccepted
  rcases appendAccepted with ⟨slot, slotAccepted, stored, storedAccepted, resultAccepted⟩
  simp only [Pure.pure, Except.pure] at resultAccepted
  have resultReads : result.reads = before.reads := by
    have resultShape := Except.ok.inj resultAccepted
    rw [← resultShape]
  have projected := congrArg (Except.map Impact.Plan.reads) wrapperAccepted
  simp only [Pure.pure, Except.pure, Except.map] at projected
  exact (Except.ok.inj projected).symm.trans resultReads

/-- A guarded production Map write changes operations and activity guards,
but does not append a read descriptor. -/
theorem appendEffectWithActivity_guarded_writeMap_no_reads
    (state : List StateDecl) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (condition : Expr .bool)
    (before after : Impact.Plan)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (step : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) (some condition) before = .ok after) :
    after.reads = before.reads := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  rcases step with ⟨lowered, loweredAccepted, result, appendAccepted, wrapperAccepted⟩
  have effectShape : ∃ guardedKey : Expr keyTy, ∃ guardedValue : Expr valueTy,
      lowered = .writeMap name keyTy valueTy guardedKey guardedValue := by
    simp only [Pure.pure, Except.pure] at loweredAccepted
    cases loweredAccepted
    exact ⟨_, _, rfl⟩
  obtain ⟨guardedKey, guardedValue, rfl⟩ := effectShape
  cases h : before.pagedBindings.find? (fun binding => binding.pages == name) with
  | some _ => simp [h] at noPagedBinding
  | none =>
      simp only [Impact.appendEffect, h] at appendAccepted
      simp only [bind_ok] at appendAccepted
      rcases appendAccepted with ⟨plan, planAccepted, restAccepted⟩
      change Except.ok before = Except.ok plan at planAccepted
      have planEq := Except.ok.inj planAccepted
      subst plan
      rcases restAccepted with
        ⟨slot, slotAccepted, alignedKey, keyAccepted, stored, storedAccepted, resultAccepted⟩
      simp only [Pure.pure, Except.pure] at resultAccepted
      have resultReads : result.reads = before.reads := by
        have resultShape := Except.ok.inj resultAccepted
        rw [← resultShape]
      have projected := congrArg (Except.map Impact.Plan.reads) wrapperAccepted
      simp only [Pure.pure, Except.pure, Except.map] at projected
      exact (Except.ok.inj projected).symm.trans resultReads

/-- A guarded requirement becomes an assertion and preserves the existing
read descriptors. -/
theorem appendEffectWithActivity_guarded_require_no_reads
    (state : List StateDecl) (condition required : Expr .bool)
    (before after : Impact.Plan)
    (step : Impact.appendEffectWithActivity state (.require required)
      (some condition) before = .ok after) :
    after.reads = before.reads := by
  unfold Impact.appendEffectWithActivity at step
  simp only [bind_ok] at step
  rcases step with ⟨lowered, loweredAccepted, result, appendAccepted, wrapperAccepted⟩
  have effectShape : ∃ guardedRequired : Expr .bool,
      lowered = .require guardedRequired := by
    simp only [Pure.pure, Except.pure] at loweredAccepted
    cases loweredAccepted
    exact ⟨_, rfl⟩
  obtain ⟨guardedRequired, rfl⟩ := effectShape
  simp only [Impact.appendEffect] at appendAccepted
  have resultAccepted := Except.ok.inj appendAccepted
  have resultReads : result.reads = before.reads := by
    rw [← resultAccepted]
  have projected := congrArg (Except.map Impact.Plan.reads) wrapperAccepted
  simp only [Pure.pure, Except.pure, Except.map] at projected
  exact (Except.ok.inj projected).symm.trans resultReads

/-- In the ordinary read-trace fragment, activity wrapping preserves the
paged-binding context. Map writes carry a no-matching-pages premise because
the read summaries model their non-paged form. -/
theorem appendEffectWithActivity_pagedBindings
    (state : List StateDecl) (effect : Effect) (guard : Option (Expr .bool))
    (before after : Impact.Plan) (scope : ReadTraceEffect guard effect)
    (noPagedMapWrite : ReadTraceNoPagedMapWrite before.pagedBindings effect)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    after.pagedBindings = before.pagedBindings := by
  cases scope with
  | unguarded_readCell name destination ty =>
    obtain ⟨raw, appended, wrapped⟩ := appendEffectWithActivity_none_pagedBindings
      state (.readCell name destination ty) before after accepted
    exact wrapped.trans (appendEffect_pagedBindings state _ before raw
      (.readCell name destination ty) (by simp [ReadTraceNoPagedMapWrite]) appended)
  | unguarded_readMap name destination keyTy valueTy key =>
    obtain ⟨raw, appended, wrapped⟩ := appendEffectWithActivity_none_pagedBindings
      state (.readMap name destination keyTy valueTy key) before after accepted
    exact wrapped.trans (appendEffect_pagedBindings state _ before raw
      (.readMap name destination keyTy valueTy key)
      (by simp [ReadTraceNoPagedMapWrite]) appended)
  | unguarded_requireAbsent name keyTy key =>
    obtain ⟨raw, appended, wrapped⟩ := appendEffectWithActivity_none_pagedBindings
      state (.requireAbsent name keyTy key) before after accepted
    exact wrapped.trans (appendEffect_pagedBindings state _ before raw
      (.requireAbsent name keyTy key) (by simp [ReadTraceNoPagedMapWrite]) appended)
  | unguarded_require condition =>
    obtain ⟨raw, appended, wrapped⟩ := appendEffectWithActivity_none_pagedBindings
      state (.require condition) before after accepted
    exact wrapped.trans (appendEffect_pagedBindings state _ before raw
      (.require condition) (by simp [ReadTraceNoPagedMapWrite]) appended)
  | unguarded_writeCell name ty value =>
    obtain ⟨raw, appended, wrapped⟩ := appendEffectWithActivity_none_pagedBindings
      state (.writeCell name ty value) before after accepted
    exact wrapped.trans (appendEffect_pagedBindings state _ before raw
      (.writeCell name ty value) (by simp [ReadTraceNoPagedMapWrite]) appended)
  | unguarded_writeMap name keyTy valueTy key value =>
    have noPaged : ReadTraceNoPagedMapWrite before.pagedBindings
        (.writeMap name keyTy valueTy key value) := by
      simpa [ReadTraceNoPagedMapWrite] using noPagedMapWrite
    obtain ⟨raw, appended, wrapped⟩ := appendEffectWithActivity_none_pagedBindings
      state (.writeMap name keyTy valueTy key value) before after accepted
    exact wrapped.trans (appendEffect_pagedBindings state _ before raw
      (.writeMap name keyTy valueTy key value) noPaged appended)
  | guarded_require condition required =>
    rw [Impact.appendEffectWithActivity_require] at accepted
    exact appendEffect_pagedBindings state _ before after
      (.require (Impact.totalizeActivityCondition condition required))
      (by simp [ReadTraceNoPagedMapWrite]) accepted
  | guarded_readCell condition name destination ty =>
    obtain ⟨raw, _, appended, _, wrapperShape⟩ :=
      appendEffectWithActivity_readCell_wrapper_shape state name destination ty
        condition before after accepted
    have wrapperFrame : after.pagedBindings = raw.pagedBindings := by
      have projected := congrArg Impact.Plan.pagedBindings wrapperShape
      simpa using projected.symm
    exact wrapperFrame.trans (appendEffect_pagedBindings state _ before raw
      (.readCell name destination ty) (by simp [ReadTraceNoPagedMapWrite]) appended)
  | guarded_readMap condition name destination keyTy valueTy key =>
    unfold Impact.appendEffectWithActivity at accepted
    simp only [bind_ok] at accepted
    obtain ⟨lowered, lowerAccepted, raw, appended, wrapped⟩ := accepted
    have loweredShape : ∃ guardedKey : Expr keyTy,
        lowered = .readMap name destination keyTy valueTy guardedKey := by
      simp only [Pure.pure, Except.pure] at lowerAccepted
      cases lowerAccepted
      exact ⟨_, rfl⟩
    obtain ⟨guardedKey, rfl⟩ := loweredShape
    have reads := appendEffect_readMap_read_suffix state name destination
      keyTy valueTy guardedKey before raw appended
    have readFound : raw.reads[before.reads.length]? =
        some {name := destination, ty := valueTy} := by
      rw [reads]
      simp
    have projected := congrArg (Except.map Impact.Plan.pagedBindings) wrapped
    simp only [readFound, Pure.pure, Except.pure, Except.map] at projected
    have wrapperFrame : after.pagedBindings = raw.pagedBindings :=
      (Except.ok.inj projected).symm
    exact wrapperFrame.trans (appendEffect_pagedBindings state _ before raw
      (.readMap name destination keyTy valueTy guardedKey)
      (by simp [ReadTraceNoPagedMapWrite]) appended)
  | guarded_writeCell condition name ty value =>
    unfold Impact.appendEffectWithActivity at accepted
    simp only [bind_ok] at accepted
    obtain ⟨lowered, lowerAccepted, raw, appended, wrapped⟩ := accepted
    have loweredShape : ∃ guardedValue : Expr ty,
        lowered = .writeCell name ty guardedValue := by
      simp only [Pure.pure, Except.pure] at lowerAccepted
      cases lowerAccepted
      exact ⟨_, rfl⟩
    obtain ⟨guardedValue, rfl⟩ := loweredShape
    have projected := congrArg (Except.map Impact.Plan.pagedBindings) wrapped
    simp only [Pure.pure, Except.pure, Except.map] at projected
    have wrapperFrame : after.pagedBindings = raw.pagedBindings :=
      (Except.ok.inj projected).symm
    exact wrapperFrame.trans (appendEffect_pagedBindings state _ before raw
      (.writeCell name ty guardedValue) (by simp [ReadTraceNoPagedMapWrite]) appended)
  | guarded_writeMap condition name keyTy valueTy key value =>
    have noPaged : ReadTraceNoPagedMapWrite before.pagedBindings
        (.writeMap name keyTy valueTy key value) := by
      simpa [ReadTraceNoPagedMapWrite] using noPagedMapWrite
    unfold Impact.appendEffectWithActivity at accepted
    simp only [bind_ok] at accepted
    obtain ⟨lowered, lowerAccepted, raw, appended, wrapped⟩ := accepted
    have loweredShape : ∃ guardedKey : Expr keyTy, ∃ guardedValue : Expr valueTy,
        lowered = .writeMap name keyTy valueTy guardedKey guardedValue := by
      simp only [Pure.pure, Except.pure] at lowerAccepted
      cases lowerAccepted
      exact ⟨_, _, rfl⟩
    obtain ⟨guardedKey, guardedValue, rfl⟩ := loweredShape
    have projected := congrArg (Except.map Impact.Plan.pagedBindings) wrapped
    simp only [Pure.pure, Except.pure, Except.map] at projected
    have wrapperFrame : after.pagedBindings = raw.pagedBindings :=
      (Except.ok.inj projected).symm
    exact wrapperFrame.trans (appendEffect_pagedBindings state _ before raw
      (.writeMap name keyTy valueTy guardedKey guardedValue) noPaged appended)

end Noctium.Verification.GuardedEffectPrefix
