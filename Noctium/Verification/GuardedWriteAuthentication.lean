import Noctium.Verification.GenericStateConverseWrite
import Noctium.Verification.GenericStateWriteAuthentication
import Noctium.Verification.GuardedWriteLowering
import Noctium.Verification.GuardedWriteSourceStep

namespace Noctium.Verification.GuardedWriteAuthentication
open Backend NativeRelation NativeState ScalarNormalization GenericStateEncoding

private theorem active_writeCell_source_step (ctx : EvalContext) (env : EvalEnv)
    (current : LedgerState) (name : String) (ty : Ty) (expression : Expr ty)
    (guard : Expr .bool)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty expression] [some guard] env current =
      SourceEffects.step ctx (.writeCell name ty expression) (env, current) := by
  exact GuardedWriteSourceStep.run_active_writeCell ctx env current name expression
    unbound v2Unbound guard active

private theorem active_writeMap_source_step (ctx : EvalContext) (env : EvalEnv)
    (current : LedgerState) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (guard : Expr .bool)
    (unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx
        [.writeMap name keyTy valueTy key value] [some guard] env current =
      SourceEffects.step ctx (.writeMap name keyTy valueTy key value) (env, current) := by
  exact GuardedWriteSourceStep.run_active_writeMap ctx env current name key value
    unbound v2Unbound guard active

/-- A checked active Cell write uses the source value and the exact
emitted suffix to determine the next source and native states. -/
theorem active_writeCell_candidate_source_step (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (guard : Expr .bool) (active : guard.eval ctx sourceEnv = .ok true)
    (guardAgreement : guard.eval ctx sourceEnv = guard.eval ctx candidateEnv)
    (current : LedgerState) (slots : List NativeState.Slot)
    (name : String) (ty : Ty) (expression : Expr ty)
    (admission : ScalarExpression expression)
    (agreement : expression.eval ctx sourceEnv = expression.eval ctx candidateEnv)
    (before plan : Impact.Plan) (segment : List NativeState.Op)
    (reads : List NativeState.Cell) (after : NativeState.Machine)
    (compiled : Impact.appendEffectWithActivity state (.writeCell name ty expression)
      (some guard) before = .ok plan)
    (sourceDeclaration : StateDecl)
    (sourceFound : state.find? (·.name == name) = some sourceDeclaration)
    (sourceNamed : sourceDeclaration.name = name)
    (sourceKind : sourceDeclaration.kind = .cell ty)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (stateBound : state.length < Field.modulus)
    (unboundTarget : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (modulus : ctx.modulus = Field.modulus)
    (evaluated : (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx candidateEnv) =
      .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after) :
    ∃ next nextSlots,
      runEffectsWithGuardsAndEnv ctx [.writeCell name ty expression] [some guard] sourceEnv current =
        .ok (sourceEnv, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      after = ⟨[.vector nextSlots], reads⟩ := by
  obtain ⟨emittedValue, valueEval, raw, appended, sameOps⟩ :=
    GuardedWriteLowering.active_writeCell_chunk ctx candidateEnv state name ty expression
      admission guard before plan (guardAgreement.symm.trans active) modulus compiled
  rw [sameOps] at evaluated
  rw [active_writeCell_source_step ctx sourceEnv current name ty expression guard
    unboundTarget v2Unbound active]
  exact GenericStateWriteAuthentication.writeCell_chunk_source_step
    ctx sourceEnv candidateEnv state current slots name ty expression emittedValue
    admission (agreement.trans valueEval.symm) before raw segment reads after appended
    sourceDeclaration sourceFound sourceNamed sourceKind distinct encoded stateBound
    unboundTarget v2Unbound modulus evaluated checked

/-- A successful active source Cell write determines the emitted native
suffix and the encoding of the same successor state. -/
theorem source_active_writeCell_emitted (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (guard : Expr .bool) (active : guard.eval ctx sourceEnv = .ok true)
    (guardAgreement : guard.eval ctx sourceEnv = guard.eval ctx candidateEnv)
    (current : LedgerState) (slots : List Slot)
    (name : String) (ty : Ty) (expression : Expr ty)
    (admission : ScalarExpression expression)
    (sourceAfter : SourceEffects.Frame) (before plan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : runEffectsWithGuardsAndEnv ctx [.writeCell name ty expression]
      [some guard] sourceEnv current = .ok sourceAfter)
    (candidateAgreement : expression.eval ctx candidateEnv =
      expression.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .cell ty)
    (compiled : Impact.appendEffectWithActivity state (.writeCell name ty expression)
      (some guard) before = .ok plan)
    (encoded : encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ slot value nextSlots,
      state.findIdx? (·.name == name) = some slot ∧
      (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx candidateEnv) =
        .ok (GenericStateVM.writeCellOps slot
          (field (scalar (number ty value)))) ∧
      encodeState state sourceAfter.2 = some nextSlots ∧
      run (GenericStateVM.writeCellOps slot
        (field (scalar (number ty value))))
        ⟨[.vector slots], reads⟩ =
        some ⟨[.vector nextSlots], reads⟩ ∧
      sourceAfter.1 = sourceEnv := by
  have v2Unbound := runEffectsWithGuardsAndEnv_singleton_active_writeCell_success_v2Unbound
    ctx sourceEnv current name ty expression guard active
    ⟨sourceAfter.1, sourceAfter.2, by simpa using sourceStep⟩
  have pagesSafe : ctx.pagedBindings.any
      (fun binding => binding.pages == name) = false := by
    cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
    | false => rfl
    | true =>
      obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
      have pageBound : ∃ binding ∈ ctx.pagedBindings,
          binding.pages = name :=
        ⟨binding, member, beq_iff_eq.mp pageMatch⟩
      have failed : runEffectsWithGuardsAndEnv ctx
          [.writeCell name ty expression] [some guard] sourceEnv current =
          .error "guarded paged OpaqueBytes Map writes unsupported" := by
        simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, pageBound] <;> rfl
      rw [failed] at sourceStep
      cases sourceStep
  have unguardedStep : runEffectsWithEnv ctx [.writeCell name ty expression]
      sourceEnv current = .ok sourceAfter := by
    exact (runEffectsWithGuardsAndEnv_singleton_active_writeCell_pagesSafe
      ctx sourceEnv current name ty expression guard pagesSafe v2Unbound active).symm.trans sourceStep
  have unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages :=
    runEffectsWithEnv_singleton_writeCell_success_unboundTarget ctx sourceEnv current
      name ty expression ⟨sourceAfter.1, sourceAfter.2, unguardedStep⟩
  rw [active_writeCell_source_step ctx sourceEnv current name ty expression guard
    unbound v2Unbound active] at sourceStep
  obtain ⟨emittedValue, valueEval, raw, appended, sameOps⟩ :=
    GuardedWriteLowering.active_writeCell_chunk ctx candidateEnv state name ty expression
      admission guard before plan (guardAgreement.symm.trans active) modulus compiled
  rw [sameOps]
  exact GenericStateConverseWrite.source_writeCell_chunk
    ctx sourceEnv candidateEnv state current slots name ty expression emittedValue
    admission sourceAfter before raw reads sourceStep (valueEval.trans candidateAgreement)
    sourceDeclaration declared named kind appended encoded distinct stateBound modulus

/-- A checked active Map write uses the source value and the exact
emitted suffix to determine the next source and native states. -/
theorem active_writeMap_candidate_source_step (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (guard : Expr .bool) (active : guard.eval ctx sourceEnv = .ok true)
    (guardAgreement : guard.eval ctx sourceEnv = guard.eval ctx candidateEnv)
    (current : LedgerState) (slots : List NativeState.Slot)
    (name : String) (keyTy valueTy : Ty)
    (keyExpr : Expr keyTy) (valueExpr : Expr valueTy)
    (keyAdmission : ScalarExpression keyExpr) (valueAdmission : ScalarExpression valueExpr)
    (keyAgreement : keyExpr.eval ctx sourceEnv = keyExpr.eval ctx candidateEnv)
    (valueAgreement : valueExpr.eval ctx sourceEnv = valueExpr.eval ctx candidateEnv)
    (before plan : Impact.Plan) (segment : List NativeState.Op)
    (reads : List NativeState.Cell) (after : NativeState.Machine)
    (compiled : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy keyExpr valueExpr) (some guard) before = .ok plan)
    (sourceDeclaration : StateDecl)
    (sourceFound : state.find? (·.name == name) = some sourceDeclaration)
    (sourceNamed : sourceDeclaration.name = name)
    (sourceKind : sourceDeclaration.kind = .map keyTy valueTy)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (encoded : GenericStateEncoding.encodeState state current = some slots)
    (stateBound : state.length < Field.modulus)
    (contextBindings : before.pagedBindings = ctx.pagedBindings)
    (unboundTarget : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (modulus : ctx.modulus = Field.modulus)
    (evaluated : (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx candidateEnv) =
      .ok segment)
    (checked : NativeState.run segment ⟨[.vector slots], reads⟩ = some after) :
    ∃ next nextSlots,
      runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy keyExpr valueExpr]
        [some guard] sourceEnv current =
        .ok (sourceEnv, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      after = ⟨[.vector nextSlots], reads⟩ := by
  obtain ⟨emittedKey, emittedValue, keyEval, valueEval, raw, appended, sameOps⟩ :=
    GuardedWriteLowering.active_writeMap_chunk ctx candidateEnv state name keyTy valueTy keyExpr valueExpr
      keyAdmission valueAdmission guard before plan (guardAgreement.symm.trans active) modulus compiled
  have sourceTargetAllowed : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧
        (name ≠ binding.pages ∨
          (current.cells.lookup binding.marker = some (.bool false) ∧
            ¬ current.pagedPublished.contains binding.root)) := by
    intro binding member
    rcases unboundTarget binding member with ⟨markerNe, rootNe, pagesNe⟩
    exact ⟨markerNe, rootNe, Or.inl pagesNe⟩
  have pagesSafe : ctx.pagedBindings.any
      (fun binding => binding.pages == name) = false := by
    cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
    | false => rfl
    | true =>
      obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
      have pagesNe := (unboundTarget binding member).2.2
      exact False.elim (pagesNe (beq_iff_eq.mp pageMatch).symm)
  have noPagedBinding : before.pagedBindings.find?
      (fun binding => binding.pages == name) = none := by
    cases bindingAt : before.pagedBindings.find?
        (fun binding => binding.pages == name) with
    | none => rfl
    | some binding =>
      have bindingMember : binding ∈ before.pagedBindings :=
        List.mem_of_find?_eq_some bindingAt
      have contextMember : binding ∈ ctx.pagedBindings := by
        rw [← contextBindings]
        exact bindingMember
      have pagesMatch : (binding.pages == name) = true :=
        List.find?_some (p := fun item : PagedOpaqueBinding => item.pages == name) bindingAt
      have noMatch := (List.any_eq_false.mp pagesSafe) binding contextMember
      exact False.elim (noMatch pagesMatch)
  rw [sameOps] at evaluated
  obtain ⟨next, _sourceNextSlots, _sourceReads, sourceStep, _sourceEncoding, _native⟩ :=
    GenericStateWriteAuthentication.writeMap_chunk_source_step ctx sourceEnv candidateEnv
      state current slots name keyTy valueTy keyExpr emittedKey valueExpr emittedValue
      keyAdmission valueAdmission (keyAgreement.trans keyEval.symm)
      (valueAgreement.trans valueEval.symm) before raw segment reads after appended
      sourceDeclaration sourceFound sourceNamed sourceKind distinct encoded stateBound
      contextBindings sourceTargetAllowed v2Unbound modulus evaluated checked
  obtain ⟨slot, key, value, nextSlots, located, emitted, nextEncoded, nativeRun,
      _sourceEnvSame⟩ :=
    GenericStateConverseWrite.source_writeMap_chunk ctx sourceEnv candidateEnv state current slots
      name keyTy valueTy keyExpr emittedKey valueExpr emittedValue keyAdmission valueAdmission
      (sourceEnv, next) before raw reads sourceStep (keyEval.trans keyAgreement.symm)
      (valueEval.trans valueAgreement.symm) sourceDeclaration sourceFound sourceNamed sourceKind
      appended noPagedBinding contextBindings encoded distinct stateBound modulus
  rw [emitted] at evaluated
  have afterShape : after = ⟨[.vector nextSlots], reads⟩ := by
    rw [← Except.ok.inj evaluated, nativeRun] at checked
    exact Option.some.inj checked.symm
  have guardedResult : runEffectsWithGuardsAndEnv ctx
      [.writeMap name keyTy valueTy keyExpr valueExpr] [some guard] sourceEnv current =
        .ok (sourceEnv, next) := by
    rw [active_writeMap_source_step ctx sourceEnv current name keyTy valueTy keyExpr valueExpr guard
      unboundTarget v2Unbound active]
    exact sourceStep
  exact ⟨next, nextSlots, guardedResult, nextEncoded, afterShape⟩

/-- A successful active source Map write determines the emitted native
suffix and the encoding of the same successor state. -/
theorem source_active_writeMap_emitted (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (guard : Expr .bool) (active : guard.eval ctx sourceEnv = .ok true)
    (guardAgreement : guard.eval ctx sourceEnv = guard.eval ctx candidateEnv)
    (current : LedgerState) (slots : List Slot)
    (name : String) (keyTy valueTy : Ty)
    (keyExpr : Expr keyTy) (valueExpr : Expr valueTy)
    (keyAdmission : ScalarExpression keyExpr) (valueAdmission : ScalarExpression valueExpr)
    (sourceAfter : SourceEffects.Frame) (before plan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy keyExpr valueExpr]
      [some guard] sourceEnv current = .ok sourceAfter)
    (contextBindings : before.pagedBindings = ctx.pagedBindings)
    (candidateKeyAgreement : keyExpr.eval ctx candidateEnv =
      keyExpr.eval ctx sourceEnv)
    (candidateValueAgreement : valueExpr.eval ctx candidateEnv =
      valueExpr.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .map keyTy valueTy)
    (compiled : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy keyExpr valueExpr) (some guard) before = .ok plan)
    (encoded : encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ slot key value nextSlots,
      state.findIdx? (·.name == name) = some slot ∧
      (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx candidateEnv) =
        .ok (GenericStateVM.writeMapOps slot
          (scalar (number keyTy key)) (scalar (number valueTy value))) ∧
      encodeState state sourceAfter.2 = some nextSlots ∧
      run (GenericStateVM.writeMapOps slot
        (scalar (number keyTy key)) (scalar (number valueTy value)))
        ⟨[.vector slots], reads⟩ =
        some ⟨[.vector nextSlots], reads⟩ ∧
      sourceAfter.1 = sourceEnv := by
  have pagesSafe : ctx.pagedBindings.any
      (fun binding => binding.pages == name) = false := by
    cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
    | false => rfl
    | true =>
      obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
      have pageBound : ∃ binding ∈ ctx.pagedBindings,
          binding.pages = name :=
        ⟨binding, member, beq_iff_eq.mp pageMatch⟩
      have failed : runEffectsWithGuardsAndEnv ctx
          [.writeMap name keyTy valueTy keyExpr valueExpr] [some guard]
          sourceEnv current = .error "guarded paged OpaqueBytes Map writes unsupported" := by
        simp [runEffectsWithGuardsAndEnv, Effect.writeTarget, pageBound] <;> rfl
      rw [failed] at sourceStep
      cases sourceStep
  have noPagedBinding : before.pagedBindings.find?
      (fun binding => binding.pages == name) = none := by
    cases bindingAt : before.pagedBindings.find?
        (fun binding => binding.pages == name) with
    | none => rfl
    | some binding =>
      have bindingMember : binding ∈ before.pagedBindings :=
        List.mem_of_find?_eq_some bindingAt
      have contextMember : binding ∈ ctx.pagedBindings := by
        rw [← contextBindings]
        exact bindingMember
      have pagesMatch : (binding.pages == name) = true :=
        List.find?_some (p := fun item : PagedOpaqueBinding => item.pages == name) bindingAt
      have noMatch := (List.any_eq_false.mp pagesSafe) binding contextMember
      exact False.elim (noMatch pagesMatch)
  have v2Unbound := runEffectsWithGuardsAndEnv_singleton_active_writeMap_success_v2Unbound
    ctx sourceEnv current name keyTy valueTy keyExpr valueExpr guard active
    ⟨sourceAfter.1, sourceAfter.2, by simpa using sourceStep⟩
  have unguardedStep : runEffectsWithEnv ctx
      [.writeMap name keyTy valueTy keyExpr valueExpr] sourceEnv current = .ok sourceAfter := by
    exact (runEffectsWithGuardsAndEnv_singleton_active_writeMap_pagesSafe
      ctx sourceEnv current name keyTy valueTy keyExpr valueExpr guard pagesSafe v2Unbound active).symm.trans sourceStep
  have sourceTargetAllowed :=
    runEffectsWithEnv_singleton_writeMap_success_sourceTargetAllowed ctx sourceEnv current name
      keyTy valueTy keyExpr valueExpr ⟨sourceAfter.1, sourceAfter.2, unguardedStep⟩
  have unbound : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages := by
    intro binding member
    rcases sourceTargetAllowed binding member with ⟨markerNe, rootNe, pageAllowed⟩
    refine ⟨markerNe, rootNe, ?_⟩
    rcases pageAllowed with pagesNe | _
    · exact pagesNe
    · intro equal
      have noMatch := (List.any_eq_false.mp pagesSafe) binding member
      have pagesMatch : (binding.pages == name) = true :=
        beq_iff_eq.mpr equal.symm
      exact False.elim (noMatch pagesMatch)
  rw [active_writeMap_source_step ctx sourceEnv current name keyTy valueTy keyExpr valueExpr guard
    unbound v2Unbound active] at sourceStep
  obtain ⟨emittedKey, emittedValue, keyEval, valueEval, raw, appended, sameOps⟩ :=
    GuardedWriteLowering.active_writeMap_chunk ctx candidateEnv state name keyTy valueTy keyExpr valueExpr
      keyAdmission valueAdmission guard before plan (guardAgreement.symm.trans active) modulus compiled
  rw [sameOps]
  exact GenericStateConverseWrite.source_writeMap_chunk
    ctx sourceEnv candidateEnv state current slots name keyTy valueTy keyExpr emittedKey valueExpr emittedValue
    keyAdmission valueAdmission sourceAfter before raw reads sourceStep (keyEval.trans candidateKeyAgreement) (valueEval.trans candidateValueAgreement)
    sourceDeclaration declared named kind appended noPagedBinding contextBindings encoded
    distinct stateBound modulus

end Noctium.Verification.GuardedWriteAuthentication
