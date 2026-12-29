import Noctium.Backend.Zkir.ExpressionCapacity
import Noctium.Backend.Zkir.Ledger

namespace Noctium.Backend.Zkir

open Lean
open Internal

/-- Every expression lowering step preserves the capacity of its emitted SSA slots. -/
theorem lowerExpr_preservesOutputCapacityFrame (value : Expr ty) :
    PreservesOutputCapacityFrame (lowerExpr value) :=
  lowering_preservesOutputCapacityFrame.2.1 value

private theorem lowerBytes_preservesOutputCapacityFrame (value : Expr (.bytes length)) :
    PreservesOutputCapacityFrame (lowerBytes value) :=
  lowering_preservesOutputCapacityFrame.2.2.2.2.1 value

private theorem lowerReturnPreflight_frame (output : Output) :
    PreservesOutputCapacityFrame (lowerReturnPreflight output) := by
  apply lowerReturnPreflight_preservesOutputCapacityFrame
  cases output with
  | mk name ty value span =>
    cases ty <;> try exact True.intro
    rename_i length
    cases length
    · exact lowerBytes_preservesOutputCapacityFrame value
    · exact True.intro

/-- The complete standalone body allocates against its actual output definitions. -/
theorem lowerBody_outputCapacityFrame (circuit : Circuit) :
    PreservesOutputCapacityFrame (lowerBody circuit) :=
  lowerBody_preservesOutputCapacityFrame circuit
    (fun condition _ => lowerExpr_preservesOutputCapacityFrame condition)
    (fun output _ => lowerReturnPreflight_frame output)
    (fun _ _ _ _ field _ => lowerExpr_preservesOutputCapacityFrame field)

/-- The complete ledger body allocates against its actual output definitions. -/
theorem lowerEntrypointBody_outputCapacityFrame (entry : Entrypoint) (plan : Impact.Plan) :
    PreservesOutputCapacityFrame (lowerEntrypointBody entry plan) := by
  apply lowerEntrypointBody_preservesOutputCapacityFrame
  · intro condition _
    exact lowerExpr_preservesOutputCapacityFrame condition
  · apply lowerEntrypointAliases_preservesOutputCapacityFrame
    intro output _
    cases output with
    | mk name ty value span =>
      cases ty
      all_goals first
        | exact lowerBytes_preservesOutputCapacityFrame value
        | exact lowering_preservesOutputCapacityFrame.1 value
        | exact lowering_preservesOutputCapacityFrame.2.2.2.2.2.2.2 value
        | exact lowerExpr_preservesOutputCapacityFrame value
  · intro _ _ _ _ guard _
    exact lowerExpr_preservesOutputCapacityFrame guard
  · intro _ _ condition _
    exact lowerExpr_preservesOutputCapacityFrame condition
  · intro condition _
    exact lowerExpr_preservesOutputCapacityFrame condition
  · intro _ _ _ _ field _
    exact lowerExpr_preservesOutputCapacityFrame field
  · intro _ _
    exact lowerExpr_preservesOutputCapacityFrame _
  · intro output _
    exact lowerReturnPreflight_frame output
  · intro _ _ _ _ field _
    exact lowerExpr_preservesOutputCapacityFrame field

/-- The program of one ledger call with these instructions. The ledger always binds the
communications commitment after the binding input, so this program enables it. -/
def ledgerCallProgram (entry : Entrypoint) (instructions : Array Json) : Json :=
  let callInputs := (entry.callArguments.flatMap Native.Input.callArgumentRequirements).map fun input =>
    let ty := match input.ty with | .foreign kind => toJson kind.nativeName | _ => nativeType
    Json.mkObj [("name", toJson input.identifier), ("type", ty)]
  Json.mkObj [
    ("version", Json.mkObj [("major", toJson (4 : Nat)), ("minor", toJson (0 : Nat))]),
    ("inputs", toJson callInputs),
    ("outputs", Json.arr ((entry.returns.flatMap fun output =>
      List.replicate output.nativeReturnFieldCount nativeType).toArray)),
    ("do_communications_commitment", toJson true),
    ("instructions", Json.arr instructions)]

/-- Return the logical plan and checked ledger relation for a pruned entry or a diagnostic. -/
def lowerPrunedEntrypoint (state : List StateDecl) (entry : Entrypoint)
    (rewrites : Rewrites := .disabled) : Except Diagnostic (Impact.Plan × Json) := do
  let plan ← Impact.lower state entry
  let nested ← Impact.nestPlan state entry plan
  let (_, result) := (lowerEntrypointBody entry nested).run {}
  let program := ledgerCallProgram entry ((optimizedRows rewrites result.rows).map Emitted.write)
  let expected ← Native.expectedEntrypoint state entry
  let relation ← validateProduced entry.span (optimizedExpected rewrites expected) program
  pure (plan, relation)

/-- Compile a native ledger transcript relation. Public-input binding includes
all opcode, alignment, key, read-result and write-value fields. The caller must
execute the matching Impact plan, not the standalone circuit artifact. -/
def lowerEntrypoint (state : List StateDecl) (entry : Entrypoint)
    (rewrites : Rewrites := .disabled) : Except Diagnostic Json := do
  let result ← lowerPrunedEntrypoint state (Passes.pruneEntrypoint entry) rewrites
  pure result.2

theorem lowerEntrypoint_validation_and_instructions_with_rewrites
    (state : List StateDecl) (entry : Entrypoint) (rewrites : Rewrites)
    (program : Json) (accepted : lowerEntrypoint state entry rewrites = .ok program) :
    ∃ plan expected, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
      Native.validate (optimizedExpected rewrites expected) program = .ok () ∧
      Native.arrayField program "instructions" = .ok (optimizedInstructions rewrites
        ((lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2.instructions) := by
  simp only [lowerEntrypoint, bind, bind_ok] at accepted
  obtain ⟨⟨resultPlan, relation⟩, lowered, result⟩ := accepted
  cases result
  simp only [lowerPrunedEntrypoint, bind, bind_ok] at lowered
  rcases lowered with ⟨sourcePlan, sourceAccepted, plan, nestAccepted, gate⟩
  cases produced : (lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {} with
  | mk value result =>
    simp only [produced] at gate
    simp only [bind_ok] at gate
    rcases gate with ⟨expected, expectedAccepted, _, producerAccepted, output⟩
    cases output
    obtain ⟨equal, checked⟩ := (validateProduced_ok _ _ _ _).mp producerAccepted
    refine ⟨_, expected, (Impact.lowerLedger_ok _ _ _).mpr ⟨_, sourceAccepted, nestAccepted⟩,
      expectedAccepted, ?_, ?_⟩
    · rw [equal]
      exact checked
    · rw [equal, produced, LowerState.instructions, ← optimizedRows_write]
      rfl

/-- Accepted ledger-call JSON passes producer validation for the pruned
entrypoint and retains the emitted instructions for the exact accepted plan. -/
theorem lowerEntrypoint_validation_and_instructions (state : List StateDecl) (entry : Entrypoint)
    (program : Json) (accepted : lowerEntrypoint state entry = .ok program) :
    ∃ plan expected, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
      Native.validate expected program = .ok () ∧
      Native.arrayField program "instructions" =
        .ok ((lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2.instructions :=
  lowerEntrypoint_validation_and_instructions_with_rewrites state entry .disabled program accepted

/-- Both accepted ledger rewrite modes share the exact Impact plan and source
validation schedule. Comparison reuse acts on the accepted range-and-assertion
instruction vector. -/
theorem lowerEntrypoint_comparison_instructions_reuse_range_instructions
    (state : List StateDecl) (entry : Entrypoint) (rangeProgram comparisonProgram : Json)
    (rangeAccepted : lowerEntrypoint state entry .rangeAndAssertions = .ok rangeProgram)
    (comparisonAccepted : lowerEntrypoint state entry .includingComparisons = .ok comparisonProgram) :
    ∃ plan expected rangeInstructions,
      Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
      Native.validate {expected with assertions := expected.assertions.eraseDups} rangeProgram = .ok () ∧
      Native.validate {expected with assertions := expected.assertions.eraseDups} comparisonProgram = .ok () ∧
      Native.arrayField rangeProgram "instructions" = .ok rangeInstructions ∧
      Native.arrayField comparisonProgram "instructions" =
        .ok (RangeDedup.reuseComparisons rangeInstructions) := by
  obtain ⟨plan, expected, impact, schedule, rangeValid, rangeArray⟩ :=
    lowerEntrypoint_validation_and_instructions_with_rewrites state entry .rangeAndAssertions
      rangeProgram rangeAccepted
  obtain ⟨comparisonPlan, comparisonExpected, comparisonImpact, comparisonSchedule,
      comparisonValid, comparisonArray⟩ :=
    lowerEntrypoint_validation_and_instructions_with_rewrites state entry .includingComparisons
      comparisonProgram comparisonAccepted
  have samePlan := Except.ok.inj (comparisonImpact.symm.trans impact)
  have sameExpected := Except.ok.inj (comparisonSchedule.symm.trans schedule)
  subst comparisonPlan comparisonExpected
  refine ⟨plan, expected, _, impact, schedule, rangeValid, comparisonValid, rangeArray, ?_⟩
  rw [comparisonArray]
  simp only [optimizedInstructions, RangeDedup.reuseComparisons_removeDuplicateAssertions]

/-- Accepted ledger-call JSON retains the exact instruction vector emitted by
the production body over the actual accepted pruned plan. -/
theorem lowerEntrypoint_instructions (state : List StateDecl) (entry : Entrypoint)
    (program : Json) (accepted : lowerEntrypoint state entry = .ok program) :
    ∃ plan, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.arrayField program "instructions" =
        .ok ((lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2.instructions := by
  obtain ⟨plan, _, planAccepted, _, _, instructions⟩ :=
    lowerEntrypoint_validation_and_instructions state entry program accepted
  exact ⟨plan, planAccepted, instructions⟩

/-- If comparison reuse leaves the accepted instructions unchanged, enabling
the pass preserves the complete ledger lowering, including producer validation,
the Impact plan, the JSON header and the communication commitment. -/
theorem lowerPrunedEntrypoint_comparison_fixed
    (state : List StateDecl) (entry : Entrypoint) (plan : Impact.Plan)
    (program : Json) (rows : Array Json)
    (accepted : lowerPrunedEntrypoint state (Passes.pruneEntrypoint entry)
      .rangeAndAssertions = .ok (plan, program))
    (instructions : Native.arrayField program "instructions" = .ok rows)
    (fixed : RangeDedup.reuseComparisons rows = rows) :
    lowerPrunedEntrypoint state (Passes.pruneEntrypoint entry)
      .includingComparisons = .ok (plan, program) := by
  have lifted : lowerEntrypoint state entry .rangeAndAssertions = .ok program := by
    rw [lowerEntrypoint, accepted]
    rfl
  obtain ⟨actual, _, lowered, _, _, emitted⟩ :=
    lowerEntrypoint_validation_and_instructions_with_rewrites state entry
      .rangeAndAssertions program lifted
  have same := Except.ok.inj (instructions.symm.trans emitted)
  subst rows
  cases produced : (lowerEntrypointBody (Passes.pruneEntrypoint entry) actual).run {} with
  | mk value result =>
    simp only [produced, optimizedInstructions,
      RangeDedup.reuseComparisons_removeDuplicateAssertions, LowerState.instructions] at fixed
    rw [← accepted]
    obtain ⟨sourcePlan, sourceAccepted, nestAccepted⟩ := (Impact.lowerLedger_ok _ _ _).mp lowered
    unfold lowerPrunedEntrypoint
    rw [sourceAccepted]
    simp only [bind, Except.bind, nestAccepted, produced, optimizedRows_write,
      optimizedInstructions, fixed]
    rfl

end Noctium.Backend.Zkir
