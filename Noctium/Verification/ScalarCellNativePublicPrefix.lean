import Noctium.Verification.GenericStateAdmissionPrefix
import Noctium.Verification.GenericStateScalarPrefix
import Noctium.Verification.GenericStateVM
import Noctium.Verification.ScalarCellPublicFields
import Noctium.Verification.ScalarCircuit

namespace Noctium.Verification.ScalarCellNativePublicPrefix

open Backend NativeRelation NativeState ScalarNormalization
open Noctium.Verification.GenericStateOps
open Noctium.Verification.GenericStateScalarPrefix

/-- The actual cells supplied by public scalar circuit inputs, in source
declaration order. -/
def sourcePublicCells (inputs : List Input) (assignment : Assignment) : List Cell :=
  (inputs.filter (·.visibility == .«public»)).map fun input =>
    NativeState.field (assignment ("%input_" ++ input.name))

private def cellPair (cell : Cell) : List NativeState.Op :=
  [.push cell false, .popeq cell]

private def scalarPair (value : Nat) : List NativeState.Op :=
  cellPair (NativeState.field (NativeRelation.scalar value))

private def sourcePublicNumbers (inputs : List Input) (assignment : Assignment) : List Nat :=
  (inputs.filter (·.visibility == .«public»)).map fun input =>
    (assignment ("%input_" ++ input.name)).val

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem publicInputPlan_eval_of_group_fields
    (inputs : List Input) (initial plan : Impact.Plan) (ctx : EvalContext) (env : EvalEnv)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input)
    (initialOperations : initial.operations = [])
    (accepted : Impact.publicInputPlan inputs initial = .ok plan)
    (groupFields : ∀ operation ∈ plan.operations, ∀ group ∈ operation.fieldGroups,
      ∀ field ∈ group, ∃ value, field.eval ctx env = .ok value) :
    ∃ native, GenericStateOps.evalPlan ctx env plan = .ok native := by
  have each : ∀ operation ∈ plan.operations,
      ∃ native, GenericStateOps.evalOp ctx env operation = .ok native := by
    intro operation member
    have source := member
    rw [Impact.publicInputPlan_scalar_operations inputs initial plan accepted compatible,
      initialOperations, List.nil_append] at source
    obtain ⟨input, _, inside⟩ := List.mem_flatMap.mp source
    have evaluates := groupFields operation member operation.fields
    obtain ⟨expression, rfl | rfl⟩ := GenericStateOps.publicInputScalarOperation_shape inside <;>
      obtain ⟨value, evaluated⟩ := evaluates (by simp [Impact.Op.fieldGroups, Impact.Op.fields]) expression
        (by simp [Impact.Op.fields, Impact.Op.fieldGroups, Impact.Aligned.fields])
    · exact ⟨.push (NativeState.field (scalar value)) false, by
        simp [GenericStateOps.evalOp, GenericStateOps.evalAligned, evaluated, Except.map,
          Functor.map]⟩
    · exact ⟨.popeq (NativeState.field (scalar value)), by
        simp [GenericStateOps.evalOp, GenericStateOps.evalAligned, evaluated, Except.map,
          Functor.map]⟩
  unfold GenericStateOps.evalPlan
  generalize plan.operations = operations at each
  induction operations with
  | nil => exact ⟨[], rfl⟩
  | cons operation rest ih =>
    obtain ⟨head, headEval⟩ := each operation (by simp)
    obtain ⟨tail, tailEval⟩ := ih (fun item member => each item (by simp [member]))
    exact ⟨head :: tail, by
      simp [List.mapM_cons, headEval, tailEval, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem publicInputExpression_eval_seed
    (ctx : EvalContext) (circuit : Circuit) (values candidate : EvalEnv)
    (assignment : Assignment) (input : Input)
    (admitted : CanonicalInputs circuit values assignment)
    (lookup : ∀ input ∈ circuit.inputs,
      candidate.lookup input.name = values.lookup input.name)
    (modulus : ctx.modulus = Field.modulus)
    (member : input ∈ circuit.inputs)
    (isPublic : input.visibility = .«public»)
    (compatible : Impact.publicInputScalarCompatible input) :
    ∃ expression ∈ publicInputScalarExpressions input,
      expression.eval ctx candidate = .ok (assignment ("%input_" ++ input.name)).val := by
  cases input with
  | mk name ty visibility span =>
    cases visibility with
    | «private» => cases isPublic
    | «public» =>
      obtain ⟨value, sourceLookup, canonical⟩ := admitted.complete
        ⟨name, ty, .public, span⟩ member
      have candidateLookup : candidate.lookup name = some (Value.pack ty value) := by
        rw [lookup ⟨name, ty, .public, span⟩ member, sourceLookup]
      cases ty with
      | native =>
        have binding := admitted.binding ⟨name, .native, .public, span⟩ member value
          sourceLookup canonical
        have assignedValue : (assignment ("%input_" ++ name)).val = value := by
          change assignment ("%input_" ++ name) = NativeRelation.scalar value at binding
          have h := congrArg Fin.val binding
          simpa [NativeRelation.scalar_no_wrap value canonical.1] using h
        have expressionMember :
            (.ref name : Expr .native) ∈ publicInputScalarExpressions
              ⟨name, .native, .public, span⟩ := by simp [publicInputScalarExpressions]
        have evaluated := GenericStateReadCellEvaluation.canonical_ref_eval
          ctx candidate name .native value
          candidateLookup modulus canonical
        refine ⟨.ref name, expressionMember, ?_⟩
        rw [evaluated, ← assignedValue]
      | bool =>
        have binding := admitted.binding ⟨name, .bool, .public, span⟩ member value
          sourceLookup canonical
        have bound : (if value then 1 else 0) < Field.modulus := by
          cases value <;> decide
        have assignedValue :
            (assignment ("%input_" ++ name)).val = (if value then 1 else 0) := by
          change assignment ("%input_" ++ name) =
            NativeRelation.scalar (if value then 1 else 0) at binding
          have h := congrArg Fin.val binding
          simpa [NativeRelation.scalar_no_wrap _ bound] using h
        have expressionMember :
            (.cast .native (.ref name : Expr .bool) : Expr .native) ∈
              publicInputScalarExpressions ⟨name, .bool, .public, span⟩ := by
          simp [publicInputScalarExpressions]
        have evaluated := GenericStateReadCellEvaluation.readExpression_eval ctx candidate
          name .bool value .bool candidateLookup modulus canonical
        refine ⟨.cast .native (.ref name), expressionMember, ?_⟩
        simpa [GenericStateReadCellEvaluation.readExpression,
          GenericStateEncoding.number, assignedValue] using evaluated
      | uint maximum =>
        have binding := admitted.binding ⟨name, .uint maximum, .public, span⟩ member value
          sourceLookup canonical
        have assignedValue : (assignment ("%input_" ++ name)).val = value := by
          change assignment ("%input_" ++ name) = NativeRelation.scalar value at binding
          have h := congrArg Fin.val binding
          simpa [NativeRelation.scalar_no_wrap value canonical.1] using h
        have expressionMember :
            (.cast .native (.ref name : Expr (.uint maximum)) : Expr .native) ∈
              publicInputScalarExpressions ⟨name, .uint maximum, .public, span⟩ := by
          simp [publicInputScalarExpressions]
        have evaluated := GenericStateReadCellEvaluation.readExpression_eval ctx candidate
          name (.uint maximum) value (.uint maximum canonical.2.1) candidateLookup modulus canonical
        refine ⟨.cast .native (.ref name), expressionMember, ?_⟩
        have exactEval :
            (Expr.cast .native (.ref name : Expr (.uint maximum))).eval ctx candidate =
              .ok (GenericStateEncoding.number (.uint maximum) value) := by
          simpa [GenericStateReadCellEvaluation.readExpression] using evaluated
        rw [exactEval, ← assignedValue]
        rfl
      | bytes length | opaqueBytes | opaqueString | jubjubScalar | jubjubPoint | foreign _ =>
        simp [Impact.publicInputScalarCompatible] at compatible

private theorem publicInputExpressions_eval_source_numbers
    (inputs : List Input) (ctx : EvalContext) (values candidate : EvalEnv)
    (assignment : Assignment) (circuit : Circuit)
    (admitted : CanonicalInputs circuit values assignment)
    (lookup : ∀ input ∈ circuit.inputs,
      candidate.lookup input.name = values.lookup input.name)
    (modulus : ctx.modulus = Field.modulus)
    (members : ∀ input ∈ inputs, input ∈ circuit.inputs)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input) :
    (inputs.flatMap publicInputScalarExpressions).mapM
      (fun expression => expression.eval ctx candidate) =
      .ok (sourcePublicNumbers inputs assignment) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    have inputMember : input ∈ circuit.inputs := members input (by simp)
    have tailMembers : ∀ next ∈ rest, next ∈ circuit.inputs := by
      intro next member
      exact members next (List.mem_cons_of_mem input member)
    have tailCompatible : ∀ next ∈ rest, Impact.publicInputScalarCompatible next := by
      intro next member
      exact compatible next (List.mem_cons_of_mem input member)
    have tailLookup : ∀ next ∈ rest,
        candidate.lookup next.name = values.lookup next.name := by
      intro next member
      exact lookup next (tailMembers next member)
    have tailEval := ih tailMembers tailCompatible
    cases input with
    | mk name ty visibility span =>
      cases visibility with
      | «private» =>
        have privateFilter : (Visibility.private == Visibility.public) = false := by
          decide
        simp [GenericStateScalarPrefix.publicInputScalarExpressions,
          sourcePublicNumbers, privateFilter, tailEval]
      | «public» =>
        have publicFilter : (Visibility.public == Visibility.public) = true := by
          decide
        cases ty with
        | native =>
          have expr := publicInputExpression_eval_seed ctx circuit values candidate
            assignment {name, ty := .native, visibility := .«public», span} admitted lookup modulus
            inputMember rfl (compatible _ (by exact List.mem_cons_self))
          rcases expr with ⟨expression, expressionMember, expressionEval⟩
          simp [GenericStateScalarPrefix.publicInputScalarExpressions] at expressionMember
          subst expression
          simp [sourcePublicNumbers, publicFilter,
            GenericStateScalarPrefix.publicInputScalarExpressions,
            expressionEval, tailEval, Bind.bind, Except.bind, Pure.pure] <;> rfl
        | bool =>
          have expr := publicInputExpression_eval_seed ctx circuit values candidate
            assignment {name, ty := .bool, visibility := .«public», span} admitted lookup modulus
            inputMember rfl (compatible _ (by exact List.mem_cons_self))
          rcases expr with ⟨expression, expressionMember, expressionEval⟩
          simp [GenericStateScalarPrefix.publicInputScalarExpressions] at expressionMember
          subst expression
          simp [sourcePublicNumbers, publicFilter,
            GenericStateScalarPrefix.publicInputScalarExpressions,
            expressionEval, tailEval, Bind.bind, Except.bind, Pure.pure] <;> rfl
        | uint maximum =>
          have expr := publicInputExpression_eval_seed ctx circuit values candidate
            assignment {name, ty := .uint maximum, visibility := .«public», span}
            admitted lookup modulus inputMember (by rfl)
            (compatible _ (by exact List.mem_cons_self))
          rcases expr with ⟨expression, expressionMember, expressionEval⟩
          simp [GenericStateScalarPrefix.publicInputScalarExpressions] at expressionMember
          subst expression
          simp [sourcePublicNumbers, publicFilter,
            GenericStateScalarPrefix.publicInputScalarExpressions,
            expressionEval, tailEval, Bind.bind, Except.bind, Pure.pure] <;> rfl
        | bytes _ | opaqueBytes | opaqueString | jubjubScalar | jubjubPoint | foreign _ =>
          have impossible := compatible _ (by exact List.mem_cons_self)
          simp [Impact.publicInputScalarCompatible] at impossible

/-- Evaluate the accepted native public-input prefix from the exact candidate
environment. Its checked native run preserves the supplied slot stack and
appends precisely the source public input cells in declaration order. -/
theorem run_public_prefix_from_candidate_from
    (entry : Entrypoint) (initial plan : Impact.Plan) (ctx : EvalContext)
    (values candidate : EvalEnv) (assignment : Assignment)
    (stack : List NativeState.Node) (reads : List NativeState.Cell)
    (admitted : CanonicalInputs entry.circuit values assignment)
    (compatible : ∀ input ∈ entry.circuit.inputs, Impact.publicInputScalarCompatible input)
    (initialOperations : initial.operations = [])
    (accepted : Impact.publicInputPlan entry.circuit.inputs initial = .ok plan)
    (lookup : ∀ input ∈ entry.circuit.inputs,
      candidate.lookup input.name = values.lookup input.name)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ native cells sourceNumbers,
      GenericStateOps.evalPlan ctx candidate plan = .ok native ∧
      (entry.circuit.inputs.flatMap publicInputScalarExpressions).mapM
        (fun expression => expression.eval ctx candidate) = .ok sourceNumbers ∧
      native = cells.flatMap cellPair ∧
      cells = sourcePublicCells entry.circuit.inputs assignment ∧
      NativeState.run native ⟨stack, reads⟩ =
        some ⟨stack, reads ++ sourcePublicCells entry.circuit.inputs assignment⟩ := by
  have groupFields := ScalarCellPublicFields.publicInputPlan_group_fields_eval_from
    entry initial plan ctx values candidate assignment admitted compatible
    initialOperations accepted lookup modulus
  obtain ⟨native, evaluated⟩ := publicInputPlan_eval_of_group_fields
    entry.circuit.inputs initial plan ctx candidate compatible initialOperations
    accepted groupFields
  have inputEvaluation := GenericStateScalarPrefix.publicInputPlan_scalar_eval_order_from
    entry.circuit.inputs initial plan ctx candidate native compatible
    initialOperations accepted evaluated
  obtain ⟨sourceNumbers, expressionsEvaluated, scalarShape⟩ := inputEvaluation
  obtain ⟨cells, nativeShape, nativeRun⟩ :=
    GenericStateAdmissionPrefix.public_prefix_run_from entry.circuit.inputs initial plan
      initialOperations ctx candidate native stack reads accepted compatible
      (by simpa only [GenericStateOps.evalPlan] using evaluated)
  have cellsExpected : cells = sourcePublicCells entry.circuit.inputs assignment := by
    have sourceNumbersExact := publicInputExpressions_eval_source_numbers
      entry.circuit.inputs ctx values candidate assignment entry.circuit admitted lookup modulus
      (fun input member => member) compatible
    have sameNumbers : sourceNumbers = sourcePublicNumbers entry.circuit.inputs assignment :=
      Except.ok.inj (expressionsEvaluated.symm.trans sourceNumbersExact)
    have scalarShape' : native = sourceNumbers.flatMap scalarPair := by
      change native = sourceNumbers.flatMap scalarPair at scalarShape
      exact scalarShape
    have expectedShape : native = (sourcePublicNumbers entry.circuit.inputs assignment).flatMap
        scalarPair := by rw [← sameNumbers]; exact scalarShape'
    have expectedShape' := expectedShape
    change native = (sourcePublicNumbers entry.circuit.inputs assignment).flatMap
      (fun value => [.push (NativeState.field (NativeRelation.scalar value)) false,
        .popeq (NativeState.field (NativeRelation.scalar value))]) at expectedShape'
    have exactCellsShape : sourcePublicCells entry.circuit.inputs assignment =
        (sourcePublicNumbers entry.circuit.inputs assignment).map
          (fun value => NativeState.field (NativeRelation.scalar value)) := by
      unfold sourcePublicCells sourcePublicNumbers
      rw [List.map_map]
      apply List.map_congr_left
      intro input member
      congr 1
      apply Fin.ext
      exact (NativeRelation.scalar_no_wrap _
        (assignment ("%input_" ++ input.name)).isLt).symm
    have expectedOps : native = (sourcePublicCells entry.circuit.inputs assignment).flatMap
        cellPair := by
      rw [exactCellsShape, List.flatMap_map]
      exact expectedShape'
    have sameRuns := Option.some.inj (nativeRun.symm.trans
      (by
        rw [expectedOps]
        exact GenericStateVM.run_input_pairs
          (sourcePublicCells entry.circuit.inputs assignment) stack reads))
    have readEq := congrArg NativeState.Machine.reads sameRuns
    exact List.append_cancel_left readEq
  have nativeShape' : native = cells.flatMap cellPair := by
    change native = cells.flatMap (fun cell => [.push cell false, .popeq cell])
    exact nativeShape
  exact ⟨native, cells, sourceNumbers, evaluated, expressionsEvaluated,
    nativeShape', cellsExpected, by simpa [cellsExpected] using nativeRun⟩

/-- Evaluate the accepted empty-start public scalar prefix. -/
theorem run_public_prefix_from_candidate
    (entry : Entrypoint) (plan : Impact.Plan) (ctx : EvalContext)
    (values candidate : EvalEnv) (assignment : Assignment)
    (stack : List NativeState.Node) (reads : List NativeState.Cell)
    (admitted : CanonicalInputs entry.circuit values assignment)
    (compatible : ∀ input ∈ entry.circuit.inputs, Impact.publicInputScalarCompatible input)
    (accepted : Impact.publicInputPlan entry.circuit.inputs {} = .ok plan)
    (lookup : ∀ input ∈ entry.circuit.inputs,
      candidate.lookup input.name = values.lookup input.name)
    (modulus : ctx.modulus = Field.modulus) :
    ∃ native cells sourceNumbers,
      GenericStateOps.evalPlan ctx candidate plan = .ok native ∧
      (entry.circuit.inputs.flatMap publicInputScalarExpressions).mapM
        (fun expression => expression.eval ctx candidate) = .ok sourceNumbers ∧
      native = cells.flatMap cellPair ∧
      cells = sourcePublicCells entry.circuit.inputs assignment ∧
      NativeState.run native ⟨stack, reads⟩ =
        some ⟨stack, reads ++ sourcePublicCells entry.circuit.inputs assignment⟩ := by
  exact run_public_prefix_from_candidate_from entry {} plan ctx values candidate
    assignment stack reads admitted compatible rfl accepted lookup modulus

end Noctium.Verification.ScalarCellNativePublicPrefix
