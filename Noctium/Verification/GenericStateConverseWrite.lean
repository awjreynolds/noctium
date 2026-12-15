import Noctium.Verification.GenericStateSchemaSpans
import Noctium.Verification.GenericStateWriteSourceTrace
import Noctium.Verification.GenericStateWriteEvaluation
import Noctium.Verification.GuardedEffectPrefix
import Noctium.Verification.GuardedSourceEffects
import Noctium.Verification.GuardedWriteSourceStep
import Noctium.Verification.GuardedPlanExecution
import Noctium.Verification.GuardedWriteLowering

namespace Noctium.Verification.GenericStateConverseWrite
open Backend NativeRelation ScalarNormalization NativeState GenericStateEncoding

private theorem stateDecl_same_name (state : List StateDecl)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    {left right : StateDecl} (leftMember : left ∈ state) (rightMember : right ∈ state)
    (sameName : left.name = right.name) : left = right := by
  induction state generalizing left right with
  | nil => simp at leftMember
  | cons head tail ih =>
    simp only [List.pairwise_cons] at distinct
    rcases List.mem_cons.mp leftMember with leftHead | leftTail
    · subst left
      rcases List.mem_cons.mp rightMember with rightHead | rightTail
      · cases rightHead
        rfl
      · have different := distinct.1 right rightTail
        exact False.elim (different sameName)
    · rcases List.mem_cons.mp rightMember with rightHead | rightTail
      · subst right
        have different := distinct.1 left leftTail
        exact False.elim (different sameName.symm)
      · exact ih distinct.2 leftTail rightTail sameName

/-- The exact appended Cell write agrees with the source when the emitted expressions
have the original evaluation. -/
theorem source_writeCell_chunk (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List Slot)
    (name : String) (ty : Ty) (expression emittedValue : Expr ty)
    (admission : ScalarExpression expression)
    (sourceAfter : SourceEffects.Frame) (before plan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : SourceEffects.step ctx (.writeCell name ty expression)
      (sourceEnv, current) = .ok sourceAfter)
    (candidateAgreement : emittedValue.eval ctx candidateEnv =
      expression.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .cell ty)
    (compiled : Impact.appendEffect state (.writeCell name ty emittedValue)
      before = .ok plan)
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
  obtain ⟨_, value, _, sourceEval, canonical, _⟩ :=
    GenericStateWriteSourceTrace.writeCell_step_value ctx sourceEnv current
      name ty expression sourceAfter admission modulus sourceStep
  have candidateEval : emittedValue.eval ctx candidateEnv = .ok value := by
    rw [candidateAgreement]
    exact sourceEval
  obtain ⟨base, compiledBase, appended⟩ :=
    GuardedEffectPrefix.appendEffect_writeCell_chunk
      state name ty emittedValue before plan compiled
  have alignment := GenericStateSchemaSpans.encoded_named_cell_alignment_none
    state current slots name sourceDeclaration ty declared kind encoded
  have cellDecl : Impact.UnalignedCellDeclaration state name ty :=
    ⟨sourceDeclaration, declared, kind, alignment⟩
  obtain ⟨slot, located, segmentEval⟩ :=
    GenericStateWriteEvaluation.writeCell_candidate_eval state name ty
      emittedValue base ctx candidateEnv value compiledBase cellDecl stateBound modulus
      candidateEval canonical
  have declarationAt : state[slot]? = some sourceDeclaration := by
    rw [List.find?_eq_bind_findIdx?_getElem?, located] at declared
    exact declared
  have unboundTarget : ∀ binding ∈ ctx.pagedBindings,
      name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages :=
    Noctium.runEffectsWithEnv_singleton_writeCell_success_unboundTarget
      ctx sourceEnv current name ty expression
      ⟨sourceAfter.1, sourceAfter.2, by simpa [SourceEffects.step] using sourceStep⟩
  have v2Unbound := Noctium.runEffectsWithEnv_singleton_writeCell_success_v2Unbound
    ctx sourceEnv current name ty expression
    ⟨sourceAfter.1, sourceAfter.2, by simpa [SourceEffects.step] using sourceStep⟩
  obtain ⟨next, sourceAgain, encodedNext, nativeRun⟩ :=
    GenericStateSchemaSpans.writeCell_source_step ctx sourceEnv state current
      slots slot sourceDeclaration name ty expression value reads declarationAt
      named kind distinct encoded stateBound unboundTarget v2Unbound sourceEval canonical
  have sameFrame : sourceAfter = (sourceEnv, next) := by
    rw [sourceStep] at sourceAgain
    exact Except.ok.inj sourceAgain
  refine ⟨slot, value,
    slots.set slot (.cell (field (scalar (number ty value)))), located,
    (by simpa [appended] using segmentEval), ?_, nativeRun, ?_⟩
  · rw [sameFrame]
    exact encodedNext
  · rw [sameFrame]

/-- A successful source cell write drives the actual unguarded suffix and
the same encoded VM successor. Candidate evaluation must agree on the
source-validated expression scope, established separately for full calls. -/
theorem source_writeCell_native (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List Slot)
    (name : String) (ty : Ty) (expression : Expr ty)
    (admission : ScalarExpression expression)
    (sourceAfter : SourceEffects.Frame) (before plan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : SourceEffects.step ctx (.writeCell name ty expression)
      (sourceEnv, current) = .ok sourceAfter)
    (candidateAgreement : expression.eval ctx candidateEnv =
      expression.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .cell ty)
    (compiled : Impact.appendEffectWithActivity state (.writeCell name ty expression)
      none before = .ok plan)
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
  obtain ⟨raw, appended, sameOps, _⟩ := GuardedEffectPrefix.appendEffectWithActivity_none_result
    state (.writeCell name ty expression) before plan compiled
  rw [sameOps]
  exact source_writeCell_chunk ctx sourceEnv candidateEnv state current slots name ty
    expression expression admission sourceAfter before raw reads sourceStep candidateAgreement
    sourceDeclaration declared named kind appended encoded distinct stateBound modulus

/-- The exact appended Map write agrees with the source when the emitted expressions
have the original evaluation. -/
theorem source_writeMap_chunk (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List Slot)
    (name : String) (keyTy valueTy : Ty)
    (keyExpr emittedKey : Expr keyTy) (valueExpr emittedValue : Expr valueTy)
    (keyAdmission : ScalarExpression keyExpr) (valueAdmission : ScalarExpression valueExpr)
    (sourceAfter : SourceEffects.Frame) (before plan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : SourceEffects.step ctx
      (.writeMap name keyTy valueTy keyExpr valueExpr)
      (sourceEnv, current) = .ok sourceAfter)
    (candidateKeyAgreement : emittedKey.eval ctx candidateEnv =
      keyExpr.eval ctx sourceEnv)
    (candidateValueAgreement : emittedValue.eval ctx candidateEnv =
      valueExpr.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .map keyTy valueTy)
    (compiled : Impact.appendEffect state
      (.writeMap name keyTy valueTy emittedKey emittedValue) before = .ok plan)
    (noPagedBinding : before.pagedBindings.find?
      (fun binding => binding.pages == name) = none)
    (contextCoherence : before.pagedBindings = ctx.pagedBindings)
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
  obtain ⟨key, value, _, sourceKey, sourceValue,
    canonicalKey, canonicalValue, _, _⟩ :=
    GenericStateWriteSourceTrace.writeMap_step_values ctx sourceEnv current
      name keyTy valueTy keyExpr valueExpr sourceAfter keyAdmission valueAdmission modulus sourceStep
  have candidateKey : emittedKey.eval ctx candidateEnv = .ok key := by
    rw [candidateKeyAgreement]
    exact sourceKey
  have candidateValue : emittedValue.eval ctx candidateEnv = .ok value := by
    rw [candidateValueAgreement]
    exact sourceValue
  have sourceTargetAllowed :=
    Noctium.runEffectsWithEnv_singleton_writeMap_success_sourceTargetAllowed
      ctx sourceEnv current name keyTy valueTy keyExpr valueExpr
      ⟨sourceAfter.1, sourceAfter.2, by simpa [SourceEffects.step] using sourceStep⟩
  have v2Unbound := Noctium.runEffectsWithEnv_singleton_writeMap_success_v2Unbound
    ctx sourceEnv current name keyTy valueTy keyExpr valueExpr
    ⟨sourceAfter.1, sourceAfter.2, by simpa [SourceEffects.step] using sourceStep⟩
  obtain ⟨base, compiledBase, appended⟩ :=
    GuardedEffectPrefix.appendEffect_writeMap_chunk
      state name keyTy valueTy emittedKey emittedValue before plan noPagedBinding compiled
  obtain ⟨slot, located, segmentEval⟩ :=
    GenericStateWriteEvaluation.writeMap_candidate_eval state name keyTy valueTy
      emittedKey emittedValue base ctx candidateEnv key value compiledBase modulus
      candidateKey candidateValue canonicalKey canonicalValue
  have declarationAt : state[slot]? = some sourceDeclaration := by
    rw [List.find?_eq_bind_findIdx?_getElem?, located] at declared
    exact declared
  obtain ⟨next, encodedEntries, sourceAgain, encodedNext, nativeRun⟩ :=
    GenericStateSchemaSpans.writeMap_source_step ctx sourceEnv state current
      slots slot sourceDeclaration name keyTy valueTy keyExpr valueExpr key value
      reads declarationAt named kind distinct encoded stateBound sourceTargetAllowed v2Unbound sourceKey
      sourceValue canonicalKey canonicalValue
  have sameFrame : sourceAfter = (sourceEnv, next) := by
    rw [sourceStep] at sourceAgain
    exact Except.ok.inj sourceAgain
  refine ⟨slot, key, value,
    slots.set slot (.map ((scalar (number keyTy key),
      scalar (number valueTy value)) ::
      encodedEntries.filter (fun pair => pair.1 != scalar (number keyTy key)))),
    located, (by simpa [appended] using segmentEval), ?_, nativeRun, ?_⟩
  · rw [sameFrame]
    exact encodedNext
  · rw [sameFrame]

/-- A successful unguarded write to a bound paged Map consumes the generated
marker read before the ordinary Map insertion operations. Context coherence
keeps the plan's binding and the source runner's binding identical. -/
private theorem source_writeMap_paged_chunk (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List Slot)
    (name : String) (keyTy valueTy : Ty)
    (keyExpr emittedKey : Expr keyTy) (valueExpr emittedValue : Expr valueTy)
    (keyAdmission : ScalarExpression keyExpr) (valueAdmission : ScalarExpression valueExpr)
    (sourceAfter : SourceEffects.Frame) (before plan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : SourceEffects.step ctx
      (.writeMap name keyTy valueTy keyExpr valueExpr)
      (sourceEnv, current) = .ok sourceAfter)
    (candidateKeyAgreement : emittedKey.eval ctx candidateEnv =
      keyExpr.eval ctx sourceEnv)
    (candidateValueAgreement : emittedValue.eval ctx candidateEnv =
      valueExpr.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .map keyTy valueTy)
    (compiled : Impact.appendEffect state
      (.writeMap name keyTy valueTy emittedKey emittedValue) before = .ok plan)
    (bindingIsBound : before.pagedBindings.find?
      (fun binding => binding.pages == name) ≠ none)
    (contextCoherence : before.pagedBindings = ctx.pagedBindings)
    (markerEval :
      (Expr.cast .native
        (.ref ("_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)
        : Expr .native).eval ctx candidateEnv = .ok 0)
    (encoded : encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ slot markerSlot key value nextSlots,
      state.findIdx? (·.name == name) = some slot ∧
      (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx candidateEnv) =
        .ok (GenericStateVM.readCellOps markerSlot
            (field (scalar (GenericStateEncoding.number .bool false))) ++
          GenericStateVM.writeMapOps slot
            (scalar (number keyTy key)) (scalar (number valueTy value))) ∧
      encodeState state sourceAfter.2 = some nextSlots ∧
      run (GenericStateVM.readCellOps markerSlot
          (field (scalar (GenericStateEncoding.number .bool false))) ++
        GenericStateVM.writeMapOps slot
          (scalar (number keyTy key)) (scalar (number valueTy value)))
        ⟨[.vector slots], reads⟩ =
        some ⟨[.vector nextSlots], reads ++
          [field (scalar (GenericStateEncoding.number .bool false))]⟩ ∧
      sourceAfter.1 = sourceEnv := by
  obtain ⟨key, value, _, sourceKey, sourceValue,
    canonicalKey, canonicalValue, _, _⟩ :=
    GenericStateWriteSourceTrace.writeMap_step_values ctx sourceEnv current
      name keyTy valueTy keyExpr valueExpr sourceAfter keyAdmission valueAdmission modulus sourceStep
  have candidateKey : emittedKey.eval ctx candidateEnv = .ok key := by
    rw [candidateKeyAgreement]
    exact sourceKey
  have candidateValue : emittedValue.eval ctx candidateEnv = .ok value := by
    rw [candidateValueAgreement]
    exact sourceValue
  have sourceTargetAllowed :=
    Noctium.runEffectsWithEnv_singleton_writeMap_success_sourceTargetAllowed
      ctx sourceEnv current name keyTy valueTy keyExpr valueExpr
      ⟨sourceAfter.1, sourceAfter.2, by simpa [SourceEffects.step] using sourceStep⟩
  obtain ⟨binding, markerSlot, base, bindingAt, compiledBase, operationsShape,
      _, _, _, _, markerLocated, markerDeclarationEvidence⟩ :=
    GuardedEffectPrefix.appendEffect_writeMap_paged_chunk_with_marker_evidence
      state name keyTy valueTy emittedKey emittedValue before plan bindingIsBound compiled
  obtain ⟨markerDeclaration, markerMember, markerName, markerKind⟩ :=
    markerDeclarationEvidence
  obtain ⟨markerIndexBound, markerIndexEvidence⟩ :=
    List.findIdx?_eq_some_iff_getElem.mp markerLocated
  have markerDeclarationEq : markerDeclaration = state[markerSlot]'markerIndexBound :=
    stateDecl_same_name state distinct markerMember
      (List.getElem_mem markerIndexBound)
      (markerName.trans (beq_iff_eq.mp markerIndexEvidence.1).symm)
  have markerDeclarationAt : state[markerSlot]? = some markerDeclaration := by
    rw [List.getElem?_eq_getElem markerIndexBound, markerDeclarationEq]
  have alignmentNone := GenericStateSchemaSpans.encoded_cell_alignment_none
    state current slots markerSlot markerDeclaration .bool markerDeclarationAt markerKind encoded
  have bindingMember : binding ∈ before.pagedBindings := List.mem_of_find?_eq_some bindingAt
  have contextMember : binding ∈ ctx.pagedBindings := by
    rw [← contextCoherence]
    exact bindingMember
  have pagesName : binding.pages = name :=
    beq_iff_eq.mp (List.find?_some
      (p := fun item : PagedOpaqueBinding => item.pages == name) bindingAt)
  have bindingAllowed := sourceTargetAllowed binding contextMember
  have markerSource : current.cells.lookup binding.marker = some (.bool false) := by
    rcases bindingAllowed.2.2 with pagesNe | markerFalse
    · exact False.elim (pagesNe pagesName.symm)
    · exact markerFalse.1
  let markerCell : Cell := field (scalar (GenericStateEncoding.number .bool false))
  have markerEncoded : encodeDeclaration current markerDeclaration =
      some (.cell markerCell) := by
    simp [GenericStateEncoding.encodeDeclaration, markerKind, alignmentNone,
      markerName, markerSource, GenericStateEncoding.encodeValue, Value.as,
      GenericStateEncoding.number, markerCell]
  have markerAtSlot : slots[markerSlot]? = some (.cell markerCell) := by
    have slotEncoding := GenericStateEncoding.encodeState_slot state current slots markerSlot encoded
    rw [markerDeclarationAt] at slotEncoding
    simp only [Option.bind_some] at slotEncoding
    rw [markerEncoded] at slotEncoding
    exact slotEncoding
  obtain ⟨slot, located, mapSuffixEval⟩ :=
    GenericStateWriteEvaluation.writeMap_candidate_eval state name keyTy valueTy
      emittedKey emittedValue base ctx candidateEnv key value compiledBase modulus
      candidateKey candidateValue canonicalKey canonicalValue
  have markerPrefixName : toString "_noctium_paged_marker_" = "_noctium_paged_marker_" := rfl
  let markerOps : List Impact.Op :=
    [.dup, .index markerSlot false,
      .popeq (.field (.cast .native
        (.ref ("_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)))]
  have markerOpsEval : markerOps.mapM (GenericStateOps.evalOp ctx candidateEnv) =
      .ok (GenericStateVM.readCellOps markerSlot markerCell) := by
    simp [markerOps, markerCell, GenericStateVM.readCellOps,
      GenericStateOps.evalOp, GenericStateOps.evalAligned, markerEval,
      Except.map, Functor.map] <;> rfl
  have actualSuffix : plan.operations.drop before.operations.length =
      markerOps ++ base.operations := by
    rw [operationsShape]
    simp [markerOps, markerPrefixName]
  have allOpsEval : (plan.operations.drop before.operations.length).mapM
      (GenericStateOps.evalOp ctx candidateEnv) =
      .ok (GenericStateVM.readCellOps markerSlot markerCell ++
        GenericStateVM.writeMapOps slot
          (scalar (number keyTy key)) (scalar (number valueTy value))) := by
    rw [actualSuffix, List.mapM_append, markerOpsEval, mapSuffixEval]
    simp [Except.bind, Bind.bind, Except.pure, Pure.pure]
  have declarationAt : state[slot]? = some sourceDeclaration := by
    rw [List.find?_eq_bind_findIdx?_getElem?, located] at declared
    exact declared
  have v2Unbound := Noctium.runEffectsWithEnv_singleton_writeMap_success_v2Unbound
    ctx sourceEnv current name keyTy valueTy keyExpr valueExpr
    ⟨sourceAfter.1, sourceAfter.2, by simpa [SourceEffects.step] using sourceStep⟩
  obtain ⟨next, encodedEntries, sourceAgain, encodedNext, mapRun⟩ :=
    GenericStateSchemaSpans.writeMap_source_step ctx sourceEnv state current
      slots slot sourceDeclaration name keyTy valueTy keyExpr valueExpr key value
      (reads ++ [markerCell]) declarationAt named kind distinct encoded stateBound
      sourceTargetAllowed v2Unbound sourceKey sourceValue canonicalKey canonicalValue
  have sameFrame : sourceAfter = (sourceEnv, next) := by
    rw [sourceStep] at sourceAgain
    exact Except.ok.inj sourceAgain
  have sourceNext : sourceAfter.2 = next := by
    simpa using congrArg Prod.snd sameFrame
  have markerRun := GenericStateVM.readCell_exact slots markerSlot markerCell reads markerAtSlot
  let nextSlots : List Slot := slots.set slot (.map
    ((scalar (number keyTy key), scalar (number valueTy value)) ::
      encodedEntries.filter (fun pair => pair.1 != scalar (number keyTy key))))
  have encodedNextSlots : encodeState state sourceAfter.2 = some nextSlots := by
    rw [sourceNext]
    simpa [nextSlots] using encodedNext
  have nativeRun : run
      (GenericStateVM.readCellOps markerSlot markerCell ++
        GenericStateVM.writeMapOps slot
          (scalar (number keyTy key)) (scalar (number valueTy value)))
      ⟨[.vector slots], reads⟩ =
        some ⟨[.vector nextSlots], reads ++ [markerCell]⟩ := by
    rw [NativeState.run_append, markerRun]
    simpa [nextSlots, markerCell] using mapRun
  refine ⟨slot, markerSlot, key, value,
    nextSlots,
    located, ?_, ?_, nativeRun, ?_⟩
  · simpa [markerCell] using allOpsEval
  · exact encodedNextSlots
  · rw [sameFrame]

/-- A successful source map write drives the actual unguarded key/value
segment and the same encoded VM successor. -/
theorem source_writeMap_native (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (current : LedgerState) (slots : List Slot)
    (name : String) (keyTy valueTy : Ty)
    (keyExpr : Expr keyTy) (valueExpr : Expr valueTy)
    (keyAdmission : ScalarExpression keyExpr) (valueAdmission : ScalarExpression valueExpr)
    (sourceAfter : SourceEffects.Frame) (before plan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : SourceEffects.step ctx
      (.writeMap name keyTy valueTy keyExpr valueExpr)
      (sourceEnv, current) = .ok sourceAfter)
    (candidateKeyAgreement : keyExpr.eval ctx candidateEnv =
      keyExpr.eval ctx sourceEnv)
    (candidateValueAgreement : valueExpr.eval ctx candidateEnv =
      valueExpr.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .map keyTy valueTy)
    (compiled : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy keyExpr valueExpr) none before = .ok plan)
    (contextCoherence : before.pagedBindings = ctx.pagedBindings)
    (markerEval : ∀ binding ∈ ctx.pagedBindings, binding.pages = name →
      (Expr.cast .native
        (.ref ("_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)
        : Expr .native).eval ctx candidateEnv = .ok 0)
    (encoded : encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ (slot : Nat) (key : keyTy.Denote) (value : valueTy.Denote)
      (nextSlots : List Slot) (segment : List NativeState.Op) (nextReads : List Cell),
      state.findIdx? (·.name == name) = some slot ∧
      (plan.operations.drop before.operations.length).mapM
        (GenericStateOps.evalOp ctx candidateEnv) = .ok segment ∧
      encodeState state sourceAfter.2 = some nextSlots ∧
      run segment
        ⟨[.vector slots], reads⟩ =
        some ⟨[.vector nextSlots], nextReads⟩ ∧
      sourceAfter.1 = sourceEnv := by
  obtain ⟨raw, appended, sameOps, _⟩ := GuardedEffectPrefix.appendEffectWithActivity_none_result
    state (.writeMap name keyTy valueTy keyExpr valueExpr) before plan compiled
  rw [sameOps]
  cases pageBinding : before.pagedBindings.find?
      (fun binding => binding.pages == name) with
  | none =>
    have noPagedBinding : before.pagedBindings.find?
        (fun binding => binding.pages == name) = none := pageBinding
    obtain ⟨slot, key, value, nextSlots, evaluated, encodedNext, nativeRun, frame⟩ :=
      source_writeMap_chunk ctx sourceEnv candidateEnv state current slots name keyTy valueTy
        keyExpr keyExpr valueExpr valueExpr keyAdmission valueAdmission sourceAfter before raw reads
        sourceStep candidateKeyAgreement candidateValueAgreement sourceDeclaration declared named kind
        appended noPagedBinding contextCoherence encoded distinct stateBound modulus
    exact ⟨slot, key, value, nextSlots,
      GenericStateVM.writeMapOps slot
        (scalar (number keyTy key)) (scalar (number valueTy value)), reads,
      evaluated, encodedNext, nativeRun, frame⟩
  | some binding =>
    have bindingIsBound : before.pagedBindings.find?
        (fun item => item.pages == name) ≠ none := by
      rw [pageBinding]
      exact Option.some_ne_none _
    have bindingMember : binding ∈ before.pagedBindings :=
      List.mem_of_find?_eq_some pageBinding
    have contextMember : binding ∈ ctx.pagedBindings := by
      rw [← contextCoherence]
      exact bindingMember
    have pagesName : binding.pages = name :=
      beq_iff_eq.mp (List.find?_some
        (p := fun item : PagedOpaqueBinding => item.pages == name) pageBinding)
    have markerEval :
        (Expr.cast .native
          (.ref ("_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)
          : Expr .native).eval ctx candidateEnv = .ok 0 :=
      markerEval binding contextMember pagesName
    obtain ⟨slot, markerSlot, key, value, nextSlots, evaluated, encodedNext,
      nativeRun, frame⟩ :=
      source_writeMap_paged_chunk ctx sourceEnv candidateEnv state current slots name keyTy valueTy
        keyExpr keyExpr valueExpr valueExpr keyAdmission valueAdmission sourceAfter before raw reads sourceStep
        candidateKeyAgreement candidateValueAgreement sourceDeclaration declared named kind
        appended bindingIsBound contextCoherence markerEval encoded distinct stateBound modulus
    exact ⟨slot, key, value, nextSlots,
      GenericStateVM.readCellOps markerSlot
          (field (scalar (GenericStateEncoding.number .bool false))) ++
        GenericStateVM.writeMapOps slot
          (scalar (number keyTy key)) (scalar (number valueTy value)),
      reads ++ [field (scalar (GenericStateEncoding.number .bool false))], evaluated, encodedNext, nativeRun, frame⟩

private theorem singleton_guarded_page_preflight_ok (ctx : EvalContext)
    (condition : Expr .bool) (effect : Effect)
    (safe : GuardedSourceEffects.PagedPageWriteTargetSafe ctx effect) :
    GuardedSourceEffects.guardedPageWritePreflight ctx [some condition]
      [(effect, 0)] = .ok () := by
  apply GuardedSourceEffects.guardedPageWritePreflight_ok_of_targetSafe
  intro item member
  have itemEq : item = (effect, 0) := List.mem_singleton.mp member
  subst item
  intro _
  exact safe

private theorem guarded_step_success_page_write_preflight (ctx : EvalContext)
    (condition : Expr .bool) (effect : Effect) (before after : SourceEffects.Frame)
    (supported : GenericStateCheckedReadTrace.GuardedScalarReadEffect
      (some condition) effect)
    (success : GuardedSourceEffects.step ctx (some condition) effect before = .ok after) :
    GuardedSourceEffects.guardedPageWritePreflight ctx [some condition]
      [(effect, 0)] = .ok () := by
  cases supported with
  | require _ required =>
    exact singleton_guarded_page_preflight_ok ctx condition (.require required)
      (by simp [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget])
  | readCell _ name destination ty =>
    exact singleton_guarded_page_preflight_ok ctx condition
      (.readCell name destination ty)
      (by simp [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget])
  | readMap _ name destination keyTy valueTy key =>
    exact singleton_guarded_page_preflight_ok ctx condition
      (.readMap name destination keyTy valueTy key)
      (by simp [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget])
  | writeCell _ name ty value =>
    have pagesSafe : ctx.pagedBindings.any
        (fun binding => binding.pages == name) = false := by
      cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
      | false => rfl
      | true =>
        obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
        have pageBound : ∃ binding ∈ ctx.pagedBindings,
            binding.pages = name :=
          ⟨binding, member, beq_iff_eq.mp pageMatch⟩
        have failed : GuardedSourceEffects.step ctx (some condition)
            (.writeCell name ty value) before =
            .error "guarded paged OpaqueBytes Map writes unsupported" := by
          change Noctium.runEffectsWithGuardsAndEnv ctx
            [.writeCell name ty value] [some condition] before.1 before.2 =
            .error "guarded paged OpaqueBytes Map writes unsupported"
          simp [Noctium.runEffectsWithGuardsAndEnv, Effect.writeTarget,
            pageBound] <;> rfl
        rw [failed] at success
        cases success
    exact singleton_guarded_page_preflight_ok ctx condition
      (.writeCell name ty value)
      (by simpa [GuardedSourceEffects.PagedPageWriteTargetSafe,
        Effect.writeTarget] using pagesSafe)
  | writeMap _ name keyTy valueTy key value =>
    have pagesSafe : ctx.pagedBindings.any
        (fun binding => binding.pages == name) = false := by
      cases pages : ctx.pagedBindings.any (fun binding => binding.pages == name) with
      | false => rfl
      | true =>
        obtain ⟨binding, member, pageMatch⟩ := List.any_eq_true.mp pages
        have pageBound : ∃ binding ∈ ctx.pagedBindings,
            binding.pages = name :=
          ⟨binding, member, beq_iff_eq.mp pageMatch⟩
        have failed : GuardedSourceEffects.step ctx (some condition)
            (.writeMap name keyTy valueTy key value) before =
            .error "guarded paged OpaqueBytes Map writes unsupported" := by
          change Noctium.runEffectsWithGuardsAndEnv ctx
            [.writeMap name keyTy valueTy key value] [some condition] before.1 before.2 =
            .error "guarded paged OpaqueBytes Map writes unsupported"
          simp [Noctium.runEffectsWithGuardsAndEnv, Effect.writeTarget,
            pageBound] <;> rfl
        rw [failed] at success
        cases success
    exact singleton_guarded_page_preflight_ok ctx condition
      (.writeMap name keyTy valueTy key value)
      (by simpa [GuardedSourceEffects.PagedPageWriteTargetSafe,
        Effect.writeTarget] using pagesSafe)

private theorem guarded_step_active_writeCell_page_safe (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (condition : Expr .bool)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : condition.eval ctx env = .ok true) :
    GuardedSourceEffects.step ctx (some condition) (.writeCell name ty value) (env, state) =
      SourceEffects.step ctx (.writeCell name ty value) (env, state) := by
  change Noctium.runEffectsWithGuardsAndEnv ctx [.writeCell name ty value]
    [some condition] env state = Noctium.runEffectsWithEnv ctx
      [.writeCell name ty value] env state
  exact Noctium.runEffectsWithGuardsAndEnv_singleton_active_writeCell_pagesSafe
    ctx env state name ty value condition pagesSafe v2Unbound active

private theorem guarded_step_active_writeMap_page_safe (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (condition : Expr .bool)
    (pagesSafe : ctx.pagedBindings.any (fun binding => binding.pages == name) = false)
    (v2Unbound : ∀ binding ∈ ctx.pagedBindingsV2,
      binding.names.contains name = false)
    (active : condition.eval ctx env = .ok true) :
    GuardedSourceEffects.step ctx (some condition)
        (.writeMap name keyTy valueTy key value) (env, state) =
      SourceEffects.step ctx (.writeMap name keyTy valueTy key value) (env, state) := by
  change Noctium.runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy key value]
    [some condition] env state = Noctium.runEffectsWithEnv ctx
      [.writeMap name keyTy valueTy key value] env state
  exact Noctium.runEffectsWithGuardsAndEnv_singleton_active_writeMap_pagesSafe
    ctx env state name keyTy valueTy key value condition pagesSafe v2Unbound active

private theorem guarded_write_encoded (ctx : EvalContext) (declarations : List StateDecl)
    (guard : Option (Expr .bool)) (effect : Effect) (before after : SourceEffects.Frame)
    (slots : List Slot) (encoded : encodeState declarations before.2 = some slots)
    (supported : ∀ condition,
      GenericStateCheckedReadTrace.GuardedScalarReadEffect (some condition) effect)
    (active : ∀ condition, guard = some condition → condition.eval ctx before.1 = .ok true →
      GuardedSourceEffects.step ctx (some condition) effect before = SourceEffects.step ctx effect before)
    (inactive : ∀ condition, guard = some condition → condition.eval ctx before.1 = .ok false →
      GuardedSourceEffects.step ctx (some condition) effect before = .ok before)
    (ordinary : SourceEffects.step ctx effect before = .ok after →
      ∃ nextSlots, encodeState declarations after.2 = some nextSlots)
    (success : GuardedSourceEffects.step ctx guard effect before = .ok after) :
    ∃ nextSlots, encodeState declarations after.2 = some nextSlots := by
  cases guard with
  | none => exact ordinary ((GuardedSourceEffects.step_unguarded ctx effect before).symm.trans success)
  | some condition =>
    cases evaluated : condition.eval ctx before.1 with
    | error message =>
      have pageWritePreflight := guarded_step_success_page_write_preflight
        ctx condition effect before after (supported condition) success
      rw [GuardedSourceEffects.step_guard_error ctx condition effect before message
        (supported condition) pageWritePreflight evaluated] at success
      cases success
    | ok selected =>
      cases selected with
      | false =>
        have same := Except.ok.inj ((inactive condition rfl evaluated).symm.trans success)
        rw [← same]
        exact ⟨slots, encoded⟩
      | true => exact ordinary ((active condition rfl evaluated).symm.trans success)

/-- Every successful admitted guarded Cell write preserves encodability of
its actual source successor. -/
theorem guarded_source_writeCell_encoded (ctx : EvalContext) (declarations : List StateDecl)
    (env : EvalEnv) (current : LedgerState) (after : SourceEffects.Frame)
    (name : String) (ty : Ty) (expression : Expr ty) (guard : Option (Expr .bool))
    (slots : List Slot) (encoded : encodeState declarations current = some slots)
    (declaration : StateDecl) (declared : declarations.find? (·.name == name) = some declaration)
    (kind : declaration.kind = .cell ty)
    (distinct : declarations.Pairwise (fun left right => left.name ≠ right.name))
    (slotBound : declarations.length < Field.modulus)
    (admitted : ScalarExpression expression) (modulus : ctx.modulus = Field.modulus)
    (success : GuardedSourceEffects.step ctx guard (.writeCell name ty expression)
      (env, current) = .ok after) :
    ∃ nextSlots, encodeState declarations after.2 = some nextSlots := by
  apply guarded_write_encoded ctx declarations guard (.writeCell name ty expression)
    (env, current) after slots encoded _ _ _ _ success
  · intro condition
    exact .writeCell condition name ty expression
  · intro condition guardEq selected
    subst guard
    have pageWritePreflight := guarded_step_success_page_write_preflight
      ctx condition (.writeCell name ty expression) (env, current) after
      (.writeCell condition name ty expression) success
    have targetSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
      ctx [some condition] [(.writeCell name ty expression, 0)] pageWritePreflight
    have effectSafe := targetSafe (.writeCell name ty expression, 0) (by simp) (by simp)
    have pagesSafe : ctx.pagedBindings.any
        (fun binding => binding.pages == name) = false := by
      simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget] using effectSafe
    have v2Unbound := Noctium.runEffectsWithGuardsAndEnv_singleton_active_writeCell_success_v2Unbound
      ctx env current name ty expression condition selected
      ⟨after.1, after.2, by simpa [GuardedSourceEffects.step] using success⟩
    exact guarded_step_active_writeCell_page_safe ctx env current name ty expression
      condition pagesSafe v2Unbound selected
  · intro condition guardEq selected
    subst guard
    have pageWritePreflight := guarded_step_success_page_write_preflight
      ctx condition (.writeCell name ty expression) (env, current) after
      (.writeCell condition name ty expression) success
    have targetSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
      ctx [some condition] [(.writeCell name ty expression, 0)] pageWritePreflight
    have effectSafe := targetSafe (.writeCell name ty expression, 0) (by simp) (by simp)
    have pagesSafe : ctx.pagedBindings.any
        (fun binding => binding.pages == name) = false := by
      simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget] using effectSafe
    exact GuardedWriteSourceStep.run_inactive_writeCell ctx env current name expression
      pagesSafe condition selected
  · intro actual
    obtain ⟨_, value, _, evaluated, canonical, _⟩ :=
      GenericStateWriteSourceTrace.writeCell_step_value ctx env current name ty expression
        after admitted modulus actual
    obtain ⟨slot, _, indexed⟩ := GenericStateSchemaSpans.find_declaration_slot
      declarations name declaration declared
    have named := beq_iff_eq.mp (List.find?_some (p := fun item : StateDecl => item.name == name) declared)
    have unboundTarget : ∀ binding ∈ ctx.pagedBindings,
        name ≠ binding.marker ∧ name ≠ binding.root ∧ name ≠ binding.pages :=
      Noctium.runEffectsWithEnv_singleton_writeCell_success_unboundTarget
        ctx env current name ty expression
        ⟨after.1, after.2, by simpa [SourceEffects.step] using actual⟩
    have v2Unbound := Noctium.runEffectsWithEnv_singleton_writeCell_success_v2Unbound
      ctx env current name ty expression
      ⟨after.1, after.2, by simpa [SourceEffects.step] using actual⟩
    obtain ⟨next, modeled, nextEncoded, _⟩ := GenericStateSchemaSpans.writeCell_source_step
      ctx env declarations current slots slot declaration name ty expression value []
      indexed named kind distinct encoded slotBound unboundTarget v2Unbound evaluated canonical
    have same := Except.ok.inj (modeled.symm.trans actual)
    rw [← same]
    exact ⟨_, nextEncoded⟩

/-- Every successful admitted guarded Map write preserves encodability of
its actual source successor, including a replacement at an existing key. -/
theorem guarded_source_writeMap_encoded (ctx : EvalContext) (declarations : List StateDecl)
    (env : EvalEnv) (current : LedgerState) (after : SourceEffects.Frame)
    (name : String) (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Option (Expr .bool)) (slots : List Slot)
    (encoded : encodeState declarations current = some slots)
    (declaration : StateDecl) (declared : declarations.find? (·.name == name) = some declaration)
    (kind : declaration.kind = .map keyTy valueTy)
    (distinct : declarations.Pairwise (fun left right => left.name ≠ right.name))
    (slotBound : declarations.length < Field.modulus)
    (keyAdmitted : ScalarExpression key) (valueAdmitted : ScalarExpression value)
    (modulus : ctx.modulus = Field.modulus)
    (success : GuardedSourceEffects.step ctx guard (.writeMap name keyTy valueTy key value)
      (env, current) = .ok after) :
    ∃ nextSlots, encodeState declarations after.2 = some nextSlots := by
  apply guarded_write_encoded ctx declarations guard (.writeMap name keyTy valueTy key value)
    (env, current) after slots encoded _ _ _ _ success
  · intro condition
    exact .writeMap condition name keyTy valueTy key value
  · intro condition guardEq selected
    subst guard
    have pageWritePreflight := guarded_step_success_page_write_preflight
      ctx condition (.writeMap name keyTy valueTy key value) (env, current) after
      (.writeMap condition name keyTy valueTy key value) success
    have targetSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
      ctx [some condition] [(.writeMap name keyTy valueTy key value, 0)] pageWritePreflight
    have effectSafe := targetSafe (.writeMap name keyTy valueTy key value, 0)
      (by simp) (by simp)
    have pagesSafe : ctx.pagedBindings.any
        (fun binding => binding.pages == name) = false := by
      simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget] using effectSafe
    have v2Unbound := Noctium.runEffectsWithGuardsAndEnv_singleton_active_writeMap_success_v2Unbound
      ctx env current name keyTy valueTy key value condition selected
      ⟨after.1, after.2, by simpa [GuardedSourceEffects.step] using success⟩
    exact guarded_step_active_writeMap_page_safe ctx env current name keyTy valueTy key value
      condition pagesSafe v2Unbound selected
  · intro condition guardEq selected
    subst guard
    have pageWritePreflight := guarded_step_success_page_write_preflight
      ctx condition (.writeMap name keyTy valueTy key value) (env, current) after
      (.writeMap condition name keyTy valueTy key value) success
    have targetSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
      ctx [some condition] [(.writeMap name keyTy valueTy key value, 0)] pageWritePreflight
    have effectSafe := targetSafe (.writeMap name keyTy valueTy key value, 0)
      (by simp) (by simp)
    have pagesSafe : ctx.pagedBindings.any
        (fun binding => binding.pages == name) = false := by
      simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget] using effectSafe
    exact GuardedWriteSourceStep.run_inactive_writeMap ctx env current name key value
      condition pagesSafe selected
  · intro actual
    obtain ⟨resolved, evaluated, _, keyEval, valueEval, keyCanonical, valueCanonical, _, _⟩ :=
      GenericStateWriteSourceTrace.writeMap_step_values ctx env current name keyTy valueTy key value
        after keyAdmitted valueAdmitted modulus actual
    obtain ⟨slot, _, indexed⟩ := GenericStateSchemaSpans.find_declaration_slot
      declarations name declaration declared
    have named := beq_iff_eq.mp (List.find?_some (p := fun item : StateDecl => item.name == name) declared)
    have sourceTargetAllowed :=
      Noctium.runEffectsWithEnv_singleton_writeMap_success_sourceTargetAllowed
        ctx env current name keyTy valueTy key value
        ⟨after.1, after.2, by simpa [SourceEffects.step] using actual⟩
    have v2Unbound := Noctium.runEffectsWithEnv_singleton_writeMap_success_v2Unbound
      ctx env current name keyTy valueTy key value
      ⟨after.1, after.2, by simpa [SourceEffects.step] using actual⟩
    obtain ⟨next, _, modeled, nextEncoded, _⟩ := GenericStateSchemaSpans.writeMap_source_step
      ctx env declarations current slots slot declaration name keyTy valueTy key value
      resolved evaluated [] indexed named kind distinct encoded slotBound sourceTargetAllowed v2Unbound
      keyEval valueEval
      keyCanonical valueCanonical
    have same := Except.ok.inj (modeled.symm.trans actual)
    rw [← same]
    exact ⟨_, nextEncoded⟩

/-- A successful guarded Cell write determines the actual emitted chunk and
the same encoded VM successor. A false guard skips operand evaluation. -/
theorem guarded_source_writeCell_converse (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (guard : Option (Expr .bool)) (current : LedgerState) (slots : List Slot)
    (name : String) (ty : Ty) (expression : Expr ty)
    (admission : ScalarExpression expression)
    (sourceAfter : SourceEffects.Frame) (before afterPlan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : GuardedSourceEffects.step ctx guard (.writeCell name ty expression)
      (sourceEnv, current) = .ok sourceAfter)
    (guardAgreement : ∀ condition, guard = some condition →
      condition.eval ctx sourceEnv = condition.eval ctx candidateEnv)
    (candidateAgreement : expression.eval ctx candidateEnv =
      expression.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .cell ty)
    (compiled : Impact.appendEffectWithActivity state
      (.writeCell name ty expression) guard before = .ok afterPlan)
    (encoded : encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ activity segment nextSlots,
      GuardedPlanExecution.evalChunk ctx candidateEnv guard
        (afterPlan.operations.drop before.operations.length) = .ok (activity, segment) ∧
      run segment ⟨[.vector slots], reads⟩ =
        some ⟨[.vector nextSlots], reads⟩ ∧
      encodeState state sourceAfter.2 = some nextSlots ∧
      sourceAfter.1 = sourceEnv := by
  cases guard with
  | none =>
      have unguarded : SourceEffects.step ctx (.writeCell name ty expression)
          (sourceEnv, current) = .ok sourceAfter := by
        rw [GuardedSourceEffects.step_unguarded] at sourceStep
        exact sourceStep
      obtain ⟨slot, value, nextSlots, _, evaluated, encodedNext, nativeRun, frame⟩ :=
        source_writeCell_native ctx sourceEnv candidateEnv state current slots name ty
          expression admission sourceAfter before afterPlan reads unguarded
          candidateAgreement sourceDeclaration declared named kind compiled encoded distinct
          stateBound modulus
      refine ⟨none, GenericStateVM.writeCellOps slot
        (field (scalar (number ty value))), nextSlots, ?_, nativeRun, encodedNext, frame⟩
      have noGuard : (none : Option (Expr .bool)).mapM
          (fun condition => condition.eval ctx candidateEnv) = .ok none := rfl
      rw [GuardedPlanExecution.evalChunk, noGuard]
      rw [evaluated]
      rfl
  | some condition =>
      have guardSame := guardAgreement condition rfl
      have pageWritePreflight := guarded_step_success_page_write_preflight
        ctx condition (.writeCell name ty expression) (sourceEnv, current) sourceAfter
        (.writeCell condition name ty expression) sourceStep
      have targetSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
        ctx [some condition] [(.writeCell name ty expression, 0)] pageWritePreflight
      have effectSafe := targetSafe (.writeCell name ty expression, 0) (by simp) (by simp)
      have pagesSafe : ctx.pagedBindings.any
          (fun binding => binding.pages == name) = false := by
        simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget] using effectSafe
      cases evaluatedGuard : condition.eval ctx sourceEnv with
      | error message =>
          rw [GuardedSourceEffects.step_guard_error ctx condition
            (.writeCell name ty expression) (sourceEnv, current) message
            (.writeCell condition name ty expression) pageWritePreflight evaluatedGuard] at sourceStep
          cases sourceStep
      | ok selected =>
          cases selected with
          | false =>
              have candidateGuard : condition.eval ctx candidateEnv = .ok false := by
                rw [← guardSame]
                exact evaluatedGuard
              have sameFrame : sourceAfter = (sourceEnv, current) := by
                have skipped := GuardedWriteSourceStep.run_inactive_writeCell ctx
                  sourceEnv current name expression pagesSafe condition evaluatedGuard
                exact Except.ok.inj (sourceStep.symm.trans skipped)
              refine ⟨some false, [], slots, ?_, ?_, ?_, ?_⟩
              · have activityEval : (some condition).mapM
                    (fun condition => condition.eval ctx candidateEnv) = .ok (some false) := by
                  simp [candidateGuard] <;> rfl
                rw [GuardedPlanExecution.evalChunk, activityEval]
                rfl
              · rfl
              · simpa [sameFrame] using encoded
              · exact congrArg Prod.fst sameFrame
          | true =>
              have v2Unbound := Noctium.runEffectsWithGuardsAndEnv_singleton_active_writeCell_success_v2Unbound
                ctx sourceEnv current name ty expression condition evaluatedGuard
                ⟨sourceAfter.1, sourceAfter.2,
                  by simpa [GuardedSourceEffects.step] using sourceStep⟩
              have candidateGuard : condition.eval ctx candidateEnv = .ok true := by
                rw [← guardSame]
                exact evaluatedGuard
              have sourceActive := guarded_step_active_writeCell_page_safe
                ctx sourceEnv current name ty expression condition pagesSafe v2Unbound evaluatedGuard
              have unguarded : SourceEffects.step ctx (.writeCell name ty expression)
                  (sourceEnv, current) = .ok sourceAfter := by
                exact sourceActive.symm.trans sourceStep
              obtain ⟨emitted, emittedEval, raw, rawCompiled, sameOperations⟩ :=
                GuardedWriteLowering.active_writeCell_chunk ctx candidateEnv state name ty
                  expression admission condition before afterPlan candidateGuard modulus compiled
              obtain ⟨slot, value, nextSlots, _, evaluated, encodedNext, nativeRun, frame⟩ :=
                source_writeCell_chunk ctx sourceEnv candidateEnv state current slots name ty
                  expression emitted admission sourceAfter before raw reads unguarded
                  (emittedEval.trans candidateAgreement) sourceDeclaration declared named kind
                  rawCompiled encoded distinct stateBound modulus
              refine ⟨some true, GenericStateVM.writeCellOps slot
                (field (scalar (number ty value))), nextSlots, ?_, nativeRun, encodedNext, frame⟩
              have actualSuffix : afterPlan.operations.drop before.operations.length =
                  raw.operations.drop before.operations.length := by
                rw [sameOperations]
              have activityEval : (some condition).mapM
                  (fun condition => condition.eval ctx candidateEnv) = .ok (some true) := by
                simp [candidateGuard] <;> rfl
              rw [GuardedPlanExecution.evalChunk, activityEval]
              rw [actualSuffix, evaluated]
              rfl

/-- A successful guarded Map write determines the actual emitted chunk and
the same encoded VM successor. A false guard skips key and value evaluation. -/
theorem guarded_source_writeMap_converse (ctx : EvalContext)
    (sourceEnv candidateEnv : EvalEnv) (state : List StateDecl)
    (guard : Option (Expr .bool)) (current : LedgerState) (slots : List Slot)
    (name : String) (keyTy valueTy : Ty)
    (keyExpr : Expr keyTy) (valueExpr : Expr valueTy)
    (keyAdmission : ScalarExpression keyExpr) (valueAdmission : ScalarExpression valueExpr)
    (sourceAfter : SourceEffects.Frame) (before afterPlan : Impact.Plan)
    (reads : List Cell)
    (sourceStep : GuardedSourceEffects.step ctx guard
      (.writeMap name keyTy valueTy keyExpr valueExpr) (sourceEnv, current) = .ok sourceAfter)
    (guardAgreement : ∀ condition, guard = some condition →
      condition.eval ctx sourceEnv = condition.eval ctx candidateEnv)
    (candidateKeyAgreement : keyExpr.eval ctx candidateEnv = keyExpr.eval ctx sourceEnv)
    (candidateValueAgreement : valueExpr.eval ctx candidateEnv = valueExpr.eval ctx sourceEnv)
    (sourceDeclaration : StateDecl)
    (declared : state.find? (·.name == name) = some sourceDeclaration)
    (named : sourceDeclaration.name = name)
    (kind : sourceDeclaration.kind = .map keyTy valueTy)
    (compiled : Impact.appendEffectWithActivity state
      (.writeMap name keyTy valueTy keyExpr valueExpr) guard before = .ok afterPlan)
    (contextCoherence : before.pagedBindings = ctx.pagedBindings)
    (markerEval : ∀ binding ∈ ctx.pagedBindings, binding.pages = name →
      (Expr.cast .native
        (.ref ("_noctium_paged_marker_" ++ before.reads.length.repr) : Expr .bool)
        : Expr .native).eval ctx candidateEnv = .ok 0)
    (encoded : encodeState state current = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ activity segment nextSlots nextReads,
      GuardedPlanExecution.evalChunk ctx candidateEnv guard
        (afterPlan.operations.drop before.operations.length) = .ok (activity, segment) ∧
      run segment ⟨[.vector slots], reads⟩ =
        some ⟨[.vector nextSlots], nextReads⟩ ∧
      encodeState state sourceAfter.2 = some nextSlots ∧
      sourceAfter.1 = sourceEnv := by
  cases guard with
  | none =>
      have unguarded : SourceEffects.step ctx
          (.writeMap name keyTy valueTy keyExpr valueExpr)
          (sourceEnv, current) = .ok sourceAfter := by
        rw [GuardedSourceEffects.step_unguarded] at sourceStep
        exact sourceStep
      obtain ⟨slot, key, value, nextSlots, segment, nextReads, _, evaluated,
        encodedNext, nativeRun, frame⟩ :=
        source_writeMap_native ctx sourceEnv candidateEnv state current slots name keyTy valueTy
          keyExpr valueExpr keyAdmission valueAdmission sourceAfter before afterPlan reads
          unguarded candidateKeyAgreement candidateValueAgreement sourceDeclaration declared
          named kind compiled contextCoherence markerEval encoded distinct stateBound modulus
      refine ⟨none, segment, nextSlots, nextReads,
        ?_, nativeRun, encodedNext, frame⟩
      have noGuard : (none : Option (Expr .bool)).mapM
          (fun condition => condition.eval ctx candidateEnv) = .ok none := rfl
      rw [GuardedPlanExecution.evalChunk, noGuard]
      rw [evaluated]
      rfl
  | some condition =>
      have guardSame := guardAgreement condition rfl
      have pageWritePreflight := guarded_step_success_page_write_preflight
        ctx condition (.writeMap name keyTy valueTy keyExpr valueExpr)
        (sourceEnv, current) sourceAfter
        (.writeMap condition name keyTy valueTy keyExpr valueExpr) sourceStep
      have targetSafe := GuardedSourceEffects.guardedPageWritePreflight_ok_implies_targetSafe
        ctx [some condition] [(.writeMap name keyTy valueTy keyExpr valueExpr, 0)]
        pageWritePreflight
      have effectSafe := targetSafe (.writeMap name keyTy valueTy keyExpr valueExpr, 0)
        (by simp) (by simp)
      have pagesSafe : ctx.pagedBindings.any
          (fun binding => binding.pages == name) = false := by
        simpa [GuardedSourceEffects.PagedPageWriteTargetSafe, Effect.writeTarget] using effectSafe
      cases evaluatedGuard : condition.eval ctx sourceEnv with
      | error message =>
          rw [GuardedSourceEffects.step_guard_error ctx condition
            (.writeMap name keyTy valueTy keyExpr valueExpr) (sourceEnv, current) message
            (.writeMap condition name keyTy valueTy keyExpr valueExpr)
            pageWritePreflight evaluatedGuard] at sourceStep
          cases sourceStep
      | ok selected =>
          cases selected with
          | false =>
              have candidateGuard : condition.eval ctx candidateEnv = .ok false := by
                rw [← guardSame]
                exact evaluatedGuard
              have sameFrame : sourceAfter = (sourceEnv, current) := by
                have skipped := GuardedWriteSourceStep.run_inactive_writeMap ctx
                  sourceEnv current name keyExpr valueExpr condition
                  pagesSafe evaluatedGuard
                exact Except.ok.inj (sourceStep.symm.trans skipped)
              refine ⟨some false, [], slots, reads, ?_, ?_, ?_, ?_⟩
              · have activityEval : (some condition).mapM
                    (fun condition => condition.eval ctx candidateEnv) = .ok (some false) := by
                  simp [candidateGuard] <;> rfl
                rw [GuardedPlanExecution.evalChunk, activityEval]
                rfl
              · rfl
              · simpa [sameFrame] using encoded
              · exact congrArg Prod.fst sameFrame
          | true =>
              have v2Unbound := Noctium.runEffectsWithGuardsAndEnv_singleton_active_writeMap_success_v2Unbound
                ctx sourceEnv current name keyTy valueTy keyExpr valueExpr condition evaluatedGuard
                ⟨sourceAfter.1, sourceAfter.2,
                  by simpa [GuardedSourceEffects.step] using sourceStep⟩
              have candidateGuard : condition.eval ctx candidateEnv = .ok true := by
                rw [← guardSame]
                exact evaluatedGuard
              have sourceActive := guarded_step_active_writeMap_page_safe
                ctx sourceEnv current name keyTy valueTy keyExpr valueExpr condition
                pagesSafe v2Unbound evaluatedGuard
              have unguarded : SourceEffects.step ctx
                  (.writeMap name keyTy valueTy keyExpr valueExpr)
                  (sourceEnv, current) = .ok sourceAfter := by
                exact sourceActive.symm.trans sourceStep
              have noPagedBinding : before.pagedBindings.find?
                  (fun binding => binding.pages == name) = none := by
                cases bindingAt : before.pagedBindings.find?
                    (fun binding => binding.pages == name) with
                | none => rfl
                | some binding =>
                  have bindingMember : binding ∈ before.pagedBindings :=
                    List.mem_of_find?_eq_some bindingAt
                  have contextMember : binding ∈ ctx.pagedBindings := by
                    rw [← contextCoherence]
                    exact bindingMember
                  have pagesMatch : (binding.pages == name) = true :=
                    List.find?_some (p := fun item : PagedOpaqueBinding => item.pages == name)
                      bindingAt
                  have noMatch := (List.any_eq_false.mp pagesSafe) binding contextMember
                  exact False.elim (noMatch pagesMatch)
              obtain ⟨emittedKey, emittedValue, keyEval, valueEval, raw, rawCompiled,
                sameOperations⟩ := GuardedWriteLowering.active_writeMap_chunk
                  ctx candidateEnv state name keyTy valueTy keyExpr valueExpr keyAdmission
                  valueAdmission condition before afterPlan candidateGuard modulus compiled
              obtain ⟨slot, key, value, nextSlots, _, evaluated, encodedNext, nativeRun, frame⟩ :=
                source_writeMap_chunk ctx sourceEnv candidateEnv state current slots name keyTy
                  valueTy keyExpr emittedKey valueExpr emittedValue keyAdmission valueAdmission
                  sourceAfter before raw reads unguarded (keyEval.trans candidateKeyAgreement)
                  (valueEval.trans candidateValueAgreement) sourceDeclaration declared named kind
                  rawCompiled noPagedBinding contextCoherence encoded distinct stateBound modulus
              refine ⟨some true, GenericStateVM.writeMapOps slot
                (scalar (number keyTy key)) (scalar (number valueTy value)), nextSlots, reads,
                ?_, nativeRun, encodedNext, frame⟩
              have actualSuffix : afterPlan.operations.drop before.operations.length =
                  raw.operations.drop before.operations.length := by
                rw [sameOperations]
              have activityEval : (some condition).mapM
                  (fun condition => condition.eval ctx candidateEnv) = .ok (some true) := by
                simp [candidateGuard] <;> rfl
              rw [GuardedPlanExecution.evalChunk, activityEval]
              rw [actualSuffix, evaluated]
              rfl

end Noctium.Verification.GenericStateConverseWrite
