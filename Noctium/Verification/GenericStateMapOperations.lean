import Noctium.Verification.GenericStateCellAdmission

namespace Noctium.Verification.GenericStateMapOperations

open Backend GenericStateCellAdmission

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem append_suffix_supported (before suffix : List Impact.Op)
    (previous : ∀ operation ∈ before, GenericStateOps.ScalarOperation operation)
    (suffixSupported : ∀ operation ∈ suffix, GenericStateOps.ScalarOperation operation) :
    ∀ operation ∈ before ++ suffix, GenericStateOps.ScalarOperation operation := by
  intro operation member
  rcases List.mem_append.mp member with old | added
  · exact previous operation old
  · exact suffixSupported operation added

/-- An accepted plain Map read appends exactly the scalar key lookup and
destination projection represented by its key and value witnesses. -/
theorem append_read_map_scalar_supported (state : List StateDecl)
    (before after : Impact.Plan) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy)
    (keyScalar : ScalarCellType keyTy) (valueScalar : ScalarCellType valueTy)
    (accepted : Impact.appendEffect state
      (.readMap name destination keyTy valueTy key) before = .ok after)
    (previous : ∀ operation ∈ before.operations,
      GenericStateOps.ScalarOperation operation) :
    ∃ slot, after.operations = before.operations ++
      [.dup,
        .mapIndex slot (.field (scalarCellWriteExpression keyScalar key)),
        .popeq (.field (scalarCellReadExpression valueScalar destination))] ∧
      (∀ operation ∈ after.operations, GenericStateOps.ScalarOperation operation) := by
  simp only [Impact.appendEffect, bind_ok] at accepted
  rcases accepted with ⟨slot, slotAccepted, alignedKey, keyAccepted,
    stored, storedAccepted, resultAccepted⟩
  have keyShape : alignedKey = .field (scalarCellWriteExpression keyScalar key) := by
    cases keyScalar with
    | native =>
      change (Except.ok (.field key) : Except String Impact.Aligned) = .ok alignedKey
        at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | bool =>
      change (Except.ok (.field (.select key (.native 1) (.native 0))) :
        Except String Impact.Aligned) = .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | uint maximum valid =>
      change (Except.ok (.field (.cast .native key)) : Except String Impact.Aligned) =
        .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
  have storedShape : stored =
      .popeq (.field (scalarCellReadExpression valueScalar destination)) := by
    cases valueScalar with
    | native =>
      change (Except.ok (.popeq (.field (.ref destination))) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | bool =>
      change (Except.ok (.popeq
        (.field (.cast .native (.ref destination : Expr .bool))) : Impact.Op) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | uint maximum valid =>
      change (Except.ok (.popeq
        (.field (.cast .native (.ref destination : Expr (.uint maximum)))) : Impact.Op) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
  have operationsShape : after.operations = before.operations ++
      [.dup,
        .mapIndex slot (.field (scalarCellWriteExpression keyScalar key)),
        .popeq (.field (scalarCellReadExpression valueScalar destination))] := by
    rw [keyShape, storedShape] at resultAccepted
    change (Except.ok ({before with
      operations := before.operations ++
        [.dup,
          .mapIndex slot (.field (scalarCellWriteExpression keyScalar key)),
          .popeq (.field (scalarCellReadExpression valueScalar destination))]
      reads := before.reads ++ [{name := destination, ty := valueTy}]} : Impact.Plan)) =
        .ok after at resultAccepted
    cases resultAccepted
    rfl
  have suffixSupported : ∀ operation ∈
      [.dup,
        .mapIndex slot (.field (scalarCellWriteExpression keyScalar key)),
        .popeq (.field (scalarCellReadExpression valueScalar destination))],
      GenericStateOps.ScalarOperation operation := by
    intro operation member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second | third
    · cases first
      simp [GenericStateOps.ScalarOperation]
    · cases second
      simp [GenericStateOps.ScalarOperation]
    · cases third
      simp [GenericStateOps.ScalarOperation, GenericStateOps.ScalarAligned]
  refine ⟨slot, operationsShape, ?_⟩
  rw [operationsShape]
  exact append_suffix_supported before.operations _ previous suffixSupported

/-- An accepted plain Map write appends its scalar key, scalar value, and
insertion operations in source order. -/
theorem append_write_map_scalar_supported (state : List StateDecl)
    (before after : Impact.Plan) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (keyScalar : ScalarCellType keyTy) (valueScalar : ScalarCellType valueTy)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (accepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy key value) before = .ok after)
    (previous : ∀ operation ∈ before.operations,
      GenericStateOps.ScalarOperation operation) :
    ∃ slot, after.operations = before.operations ++
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2] ∧
      (∀ operation ∈ after.operations, GenericStateOps.ScalarOperation operation) := by
  cases h : before.pagedBindings.find? (fun binding => binding.pages == name) with
  | some _ => simp [h] at noPagedBinding
  | none =>
  simp only [Impact.appendEffect, h] at accepted
  simp only [bind_ok] at accepted
  rcases accepted with ⟨plan, planAccepted, restAccepted⟩
  change Except.ok before = Except.ok plan at planAccepted
  have planEq := Except.ok.inj planAccepted
  subst plan
  rcases restAccepted with ⟨slot, slotAccepted, alignedKey, keyAccepted,
    stored, storedAccepted, resultAccepted⟩
  have alignedKeyShape : alignedKey =
      .field (scalarCellWriteExpression keyScalar key) := by
    cases keyScalar with
    | native =>
      change (Except.ok (.field key) : Except String Impact.Aligned) =
        .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | bool =>
      change (Except.ok (.field (.select key (.native 1) (.native 0))) :
        Except String Impact.Aligned) = .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | uint maximum valid =>
      change (Except.ok (.field (.cast .native key)) : Except String Impact.Aligned) =
        .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
  have storedShape : stored =
      .push (.field (scalarCellWriteExpression valueScalar value)) true := by
    cases valueScalar with
    | native =>
      change (Except.ok (.push (.field value) true) : Except String Impact.Op) =
        .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | bool =>
      change (Except.ok (.push
        (.field (.select value (.native 1) (.native 0))) true) : Except String Impact.Op) =
        .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | uint maximum valid =>
      change (Except.ok (.push (.field (.cast .native value)) true) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
  have operationsShape : after.operations = before.operations ++
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2] := by
    rw [alignedKeyShape, storedShape] at resultAccepted
    change (Except.ok ({before with operations := before.operations ++
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2]} : Impact.Plan)) = .ok after at resultAccepted
    cases resultAccepted
    rfl
  have suffixSupported : ∀ operation ∈
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2], GenericStateOps.ScalarOperation operation := by
    intro operation member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second | third | fourth
    · cases first
      simp [GenericStateOps.ScalarOperation]
    · cases second
      simp [GenericStateOps.ScalarOperation, GenericStateOps.ScalarAligned]
    · cases third
      simp [GenericStateOps.ScalarOperation, GenericStateOps.ScalarAligned]
    · cases fourth
      simp [GenericStateOps.ScalarOperation]
  refine ⟨slot, operationsShape, ?_⟩
  rw [operationsShape]
  exact append_suffix_supported before.operations _ previous suffixSupported

private theorem appendEffectWithActivity_none_raw (state : List StateDecl)
    (effect : Effect) (before after : Impact.Plan)
    (accepted : Impact.appendEffectWithActivity state effect none before = .ok after) :
    ∃ raw, Impact.appendEffect state effect before = .ok raw ∧
      after.operations = raw.operations := by
  unfold Impact.appendEffectWithActivity at accepted
  simp only [bind_ok] at accepted
  rcases accepted with ⟨lowered, loweredAccepted, raw, appended, wrapped⟩
  have loweredShape : lowered = effect := by
    simp only [Pure.pure, Except.pure] at loweredAccepted
    exact (Except.ok.inj loweredAccepted).symm
  subst lowered
  have sameOperations : after.operations = raw.operations := by
    have projected := congrArg (Except.map Impact.Plan.operations) wrapped
    simp only [Pure.pure, Except.pure, Except.map] at projected
    by_cases guardsEmpty : before.activityGuards.isEmpty
    · simp [guardsEmpty] at projected
      exact projected.symm
    · simp [guardsEmpty] at projected
      exact projected.symm
  exact ⟨raw, appended, sameOperations⟩

/-- Accepted writes to a bound paged Map expose the marker-check opcode group
before the ordinary Map insertion suffix. -/
abbrev append_write_map_paged_operation_shape :=
  Impact.appendEffect_pagedMapWrite_operation_shape

/-- A bound paged Map write keeps scalar operation support, including the
marker preflight that precedes its Map suffix. -/
theorem append_write_map_paged_scalar_supported (state : List StateDecl)
    (before after : Impact.Plan) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (keyScalar : ScalarCellType keyTy) (valueScalar : ScalarCellType valueTy)
    (bindingIsBound : before.pagedBindings.find? (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy key value) before = .ok after)
    (previous : ∀ operation ∈ before.operations,
      GenericStateOps.ScalarOperation operation) :
    ∃ markerSlot slot,
      after.operations = before.operations ++
        [.dup, .index markerSlot,
          .popeq (.field (.cast .native
            (.ref (ty := .bool)
              (toString "_noctium_paged_marker_" ++ before.reads.length.repr))))] ++
        [.index slot true,
          .push (.field (scalarCellWriteExpression keyScalar key)) false,
          .push (.field (scalarCellWriteExpression valueScalar value)) true,
          .insert 2] ∧
      (∀ operation ∈ after.operations, GenericStateOps.ScalarOperation operation) := by
  obtain ⟨binding, markerSlot, pagedSlot, pagedAlignedKey, pagedStored,
      bindingAt, pagedOperations, _, _, _, _⟩ :=
    append_write_map_paged_operation_shape state name keyTy valueTy key value
      before after bindingIsBound accepted
  simp only [Impact.appendEffect, bindingAt, bind_ok] at accepted
  rcases accepted with ⟨preflight, preflightAccepted, slot, slotAccepted,
    alignedKey, keyAccepted, stored, storedAccepted, resultAccepted⟩
  have alignedKeyShape : alignedKey =
      .field (scalarCellWriteExpression keyScalar key) := by
    cases keyScalar with
    | native =>
      change (Except.ok (.field key) : Except String Impact.Aligned) =
        .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | bool =>
      change (Except.ok (.field (.select key (.native 1) (.native 0))) :
        Except String Impact.Aligned) = .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | uint maximum valid =>
      change (Except.ok (.field (.cast .native key)) : Except String Impact.Aligned) =
        .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
  have storedShape : stored =
      .push (.field (scalarCellWriteExpression valueScalar value)) true := by
    cases valueScalar with
    | native =>
      change (Except.ok (.push (.field value) true) : Except String Impact.Op) =
        .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | bool =>
      change (Except.ok (.push
        (.field (.select value (.native 1) (.native 0))) true) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | uint maximum valid =>
      change (Except.ok (.push (.field (.cast .native value)) true) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
  have directOperations : after.operations = preflight.operations ++
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2] := by
    rw [alignedKeyShape, storedShape] at resultAccepted
    change (Except.ok ({preflight with operations := preflight.operations ++
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2]} : Impact.Plan)) = .ok after at resultAccepted
    cases resultAccepted
    rfl
  let markerName := toString "_noctium_paged_marker_" ++ before.reads.length.repr
  let markerPrefix : List Impact.Op :=
    [.dup, .index markerSlot,
      .popeq (.field (.cast .native (.ref (ty := .bool) markerName)))]
  let preflightPrefix := before.operations ++ markerPrefix
  have preflightPrefixLength : preflightPrefix.length = preflight.operations.length := by
    have pagedLength := congrArg List.length pagedOperations
    have directLength := congrArg List.length directOperations
    simp only [preflightPrefix, markerPrefix, List.length_append,
      List.length_cons, List.length_nil] at pagedLength
    simp only [List.length_append, List.length_cons, List.length_nil] at directLength
    change (before.operations ++ markerPrefix).length = preflight.operations.length
    simp only [markerPrefix, List.length_append, List.length_cons, List.length_nil]
    omega
  have operationsParts := pagedOperations.symm.trans directOperations
  have preflightPrefixEq : preflightPrefix = preflight.operations := by
    have takeEq := congrArg (List.take preflightPrefix.length) operationsParts
    rw [List.take_append_of_le_length (l₁ := preflightPrefix)
      (i := preflightPrefix.length) (by simp)] at takeEq
    rw [List.take_append_of_le_length (l₁ := preflight.operations)
      (i := preflightPrefix.length) (by omega)] at takeEq
    calc
      preflightPrefix = List.take preflightPrefix.length preflightPrefix := by simp
      _ = List.take preflightPrefix.length preflight.operations := takeEq
      _ = preflight.operations := by
        rw [preflightPrefixLength]
        simp
  have operationsShape : after.operations = preflightPrefix ++
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2] := by
    rw [directOperations, preflightPrefixEq.symm]
  have fullOperationsShape : after.operations = before.operations ++ markerPrefix ++
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2] := by
    simpa [preflightPrefix] using operationsShape
  have markerSupported : ∀ operation ∈ markerPrefix,
      GenericStateOps.ScalarOperation operation := by
    intro operation member
    simp only [markerPrefix, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second | third
    · cases first
      simp [GenericStateOps.ScalarOperation]
    · cases second
      simp [GenericStateOps.ScalarOperation]
    · cases third
      simp [GenericStateOps.ScalarOperation, GenericStateOps.ScalarAligned]
  have markerPrefixSupported : ∀ operation ∈ preflightPrefix,
      GenericStateOps.ScalarOperation operation :=
    append_suffix_supported before.operations markerPrefix previous markerSupported
  have suffixSupported : ∀ operation ∈
      [.index slot true,
        .push (.field (scalarCellWriteExpression keyScalar key)) false,
        .push (.field (scalarCellWriteExpression valueScalar value)) true,
        .insert 2], GenericStateOps.ScalarOperation operation := by
    intro operation member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second | third | fourth
    · cases first
      simp [GenericStateOps.ScalarOperation]
    · cases second
      simp [GenericStateOps.ScalarOperation, GenericStateOps.ScalarAligned]
    · cases third
      simp [GenericStateOps.ScalarOperation, GenericStateOps.ScalarAligned]
    · cases fourth
      simp [GenericStateOps.ScalarOperation]
  refine ⟨markerSlot, slot, fullOperationsShape, ?_⟩
  rw [operationsShape]
  exact append_suffix_supported preflightPrefix _ markerPrefixSupported suffixSupported

/-- Accepted guarded and unguarded plain Map reads retain the scalar operation
fragment. Guarded reads use Impact's accepted totalized key append. -/
theorem append_read_map_with_activity_scalar_supported (state : List StateDecl)
    (before after : Impact.Plan) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (guard : Option (Expr .bool))
    (keyScalar : ScalarCellType keyTy) (valueScalar : ScalarCellType valueTy)
    (accepted : Impact.appendEffectWithActivity state
      (.readMap name destination keyTy valueTy key) guard before = .ok after)
    (previous : ∀ operation ∈ before.operations,
      GenericStateOps.ScalarOperation operation) :
    ∀ operation ∈ after.operations, GenericStateOps.ScalarOperation operation := by
  cases guard with
  | none =>
    obtain ⟨raw, appended, sameOperations⟩ := appendEffectWithActivity_none_raw state
      (.readMap name destination keyTy valueTy key) before after accepted
    obtain ⟨_, _, supported⟩ := append_read_map_scalar_supported state before raw
      name destination keyTy valueTy key keyScalar valueScalar appended previous
    rw [sameOperations]
    exact supported
  | some condition =>
    have keyNonForeign : ∀ kind, keyTy ≠ .foreign kind := by
      cases keyScalar <;> simp
    obtain ⟨binder, _, raw, appended, sameOperations⟩ :=
      Impact.appendEffectWithActivity_readMap_key state name destination keyTy valueTy
        key condition before after keyNonForeign accepted
    let emittedKey : Expr keyTy :=
      .letE binder condition (Noctium.GuardedExpression.totalize (.ref binder) key)
    obtain ⟨_, _, supported⟩ := append_read_map_scalar_supported state before raw
      name destination keyTy valueTy emittedKey keyScalar valueScalar appended previous
    rw [sameOperations]
    exact supported

/-- Accepted guarded and unguarded plain Map writes retain the scalar operation
fragment. Guarded writes use Impact's accepted totalized key and value append. -/
private theorem appendEffectWithActivity_writeMap_raw (state : List StateDecl)
    (before after : Impact.Plan) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Option (Expr .bool)) (keyScalar : ScalarCellType keyTy)
    (accepted : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) guard before = .ok after) :
    ∃ emittedKey emittedValue raw, Impact.appendEffect state
      (.writeMap name keyTy valueTy emittedKey emittedValue) before = .ok raw ∧
      after.operations = raw.operations := by
  cases guard with
  | none =>
    obtain ⟨raw, appended, sameOperations⟩ := appendEffectWithActivity_none_raw state
      (.writeMap name keyTy valueTy key value) before after accepted
    exact ⟨key, value, raw, appended, sameOperations⟩
  | some condition =>
    have keyNonForeign : ∀ kind, keyTy ≠ .foreign kind := by
      cases keyScalar <;> simp
    obtain ⟨keyBinder, _, valueBinder, _, raw, appended, sameOperations⟩ :=
      Impact.appendEffectWithActivity_writeMap_key_value state name keyTy valueTy
        key value condition before after keyNonForeign accepted
    let emittedKey : Expr keyTy :=
      .letE keyBinder condition
        (Noctium.GuardedExpression.totalize (.ref keyBinder) key)
    let emittedValue : Expr valueTy :=
      .letE valueBinder condition
        (Noctium.GuardedExpression.totalize (.ref valueBinder) value)
    exact ⟨emittedKey, emittedValue, raw, appended, sameOperations⟩

theorem append_write_map_with_activity_scalar_supported (state : List StateDecl)
    (before after : Impact.Plan) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Option (Expr .bool))
    (keyScalar : ScalarCellType keyTy) (valueScalar : ScalarCellType valueTy)
    (noPagedBinding : before.pagedBindings.find? (fun binding => binding.pages == name) = none)
    (accepted : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) guard before = .ok after)
    (previous : ∀ operation ∈ before.operations,
      GenericStateOps.ScalarOperation operation) :
    ∀ operation ∈ after.operations, GenericStateOps.ScalarOperation operation := by
  cases guard with
  | none =>
    obtain ⟨raw, appended, sameOperations⟩ := appendEffectWithActivity_none_raw state
      (.writeMap name keyTy valueTy key value) before after accepted
    obtain ⟨_, _, supported⟩ := append_write_map_scalar_supported state before raw
      name keyTy valueTy key value keyScalar valueScalar noPagedBinding appended previous
    rw [sameOperations]
    exact supported
  | some condition =>
    have keyNonForeign : ∀ kind, keyTy ≠ .foreign kind := by
      cases keyScalar <;> simp
    obtain ⟨keyBinder, _, valueBinder, _, raw, appended, sameOperations⟩ :=
      Impact.appendEffectWithActivity_writeMap_key_value state name keyTy valueTy
        key value condition before after keyNonForeign accepted
    let emittedKey : Expr keyTy :=
      .letE keyBinder condition
        (Noctium.GuardedExpression.totalize (.ref keyBinder) key)
    let emittedValue : Expr valueTy :=
      .letE valueBinder condition
        (Noctium.GuardedExpression.totalize (.ref valueBinder) value)
    obtain ⟨_, _, supported⟩ := append_write_map_scalar_supported state before raw
      name keyTy valueTy emittedKey emittedValue keyScalar valueScalar noPagedBinding
      appended previous
    rw [sameOperations]
    exact supported

/-- Accepted writes to a bound page retain scalar operation support after the
marker preflight, including when an activity guard totalizes the operands. -/
theorem append_write_map_with_activity_paged_scalar_supported (state : List StateDecl)
    (before after : Impact.Plan) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Option (Expr .bool))
    (keyScalar : ScalarCellType keyTy) (valueScalar : ScalarCellType valueTy)
    (bindingIsBound : before.pagedBindings.find? (fun binding => binding.pages == name) ≠ none)
    (accepted : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy key value) guard before = .ok after)
    (previous : ∀ operation ∈ before.operations,
      GenericStateOps.ScalarOperation operation) :
    ∀ operation ∈ after.operations, GenericStateOps.ScalarOperation operation := by
  obtain ⟨emittedKey, emittedValue, raw, appended, sameOperations⟩ :=
    appendEffectWithActivity_writeMap_raw
      state before after name keyTy valueTy key value guard keyScalar accepted
  obtain ⟨_, _, _, supported⟩ := append_write_map_paged_scalar_supported state
    before raw name keyTy valueTy emittedKey emittedValue keyScalar valueScalar
    bindingIsBound appended previous
  rw [sameOperations]
  exact supported

end Noctium.Verification.GenericStateMapOperations
