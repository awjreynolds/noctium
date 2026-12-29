import Noctium.Backend.Zkir.Expression

namespace Noctium.Backend.Zkir

open Lean
open Internal

def bindPublic (values : List String) : LowerM Unit :=
  emit "impact" [("guard", toJson ("0x01" : String)), ("inputs", toJson values)]

/-- The public fixed-byte input prefix used by `lowerBody`, including its
Impact binding. It keeps the original input record and source span. -/
def lowerPublicFixedBytesInputPrefix (input : Input) : LowerM Unit := do
  lowerByteInput input
  match input.ty with
  | .bytes 0 => pure ()
  | .bytes _ => bindPublic input.nativeIdentifiers
  | _ => pure ()

theorem lowerPublicFixedBytesInputPrefix_preservesOutputCapacityFrame
    (name : String) (length : Nat) (span : SourceSpan := {}) :
    PreservesOutputCapacityFrame
      (lowerPublicFixedBytesInputPrefix {name, ty := .bytes length, visibility := .«public», span}) := by
  unfold lowerPublicFixedBytesInputPrefix
  apply bind_preservesOutputCapacityFrame _ _
    (lowerByteInput_fixedBytes_preservesOutputCapacityFrame name length .«public» false span)
  intro _
  by_cases empty : length = 0
  · simpa [empty, bindPublic] using pure_preservesOutputCapacityFrame ()
  · simpa [empty, bindPublic] using
      (emit_preservesOutputCapacityFrame "impact"
        [("guard", toJson ("0x01" : String)),
          ("inputs", toJson (Input.nativeIdentifiers
            {name, ty := .bytes length, visibility := .«public», span}))])

private theorem bindPublicInputs_preservesOutputCapacityFrame (identifiers : List String) :
    PreservesOutputCapacityFrame (do
      for identifier in identifiers do bindPublic [identifier]) := by
  apply forIn_preservesOutputCapacityFrame
  intro identifier _
  apply bind_preservesOutputCapacityFrame _ _
    (emit_preservesOutputCapacityFrame "impact"
      [("guard", toJson ("0x01" : String)), ("inputs", toJson [identifier])])
  intro _
  exact pure_preservesOutputCapacityFrame _

def lowerPublicForeignInputPrefix (input : Input) (kind : Foreign.Kind) : LowerM Unit := do
  lowerByteInput input
  for output in (← encodeForeign kind ("%input_" ++ input.name)) do
    bindPublic [output]

/-- The actual public foreign input prefix accounts for every encoded field
through the output slots of `encode`, including a repeated encoding. -/
theorem lowerPublicForeignInputPrefix_preservesOutputCapacityFrame
    (name : String) (kind : Foreign.Kind) (span : SourceSpan := {}) :
    PreservesOutputCapacityFrame (lowerPublicForeignInputPrefix
      {name, ty := .foreign kind, visibility := .«public», span} kind) := by
  let output := "%input_" ++ name
  unfold lowerPublicForeignInputPrefix
  apply bind_preservesOutputCapacityFrame _ _
  · exact lowerByteInput_preservesOutputCapacityFrame _ false
  · intro _
    apply bind_preservesOutputCapacityFrame _ _
      (encodeForeign_preservesOutputCapacityFrame kind output)
    intro outputs
    exact bindPublicInputs_preservesOutputCapacityFrame outputs

/-- Emit an impact row with the given guard expression and ordered input wires. -/
def bindPublicGuarded (guard : Expr .bool) (values : List String) : LowerM Unit := do
  emit "impact" [("guard", toJson (← lowerExpr guard)), ("inputs", toJson values)]

def lowerCircuitInput (input : Input) : LowerM Unit := do
  if input.visibility == .«public» then
    match input.ty with
    | .bytes _ => lowerPublicFixedBytesInputPrefix input
    | .foreign kind => lowerPublicForeignInputPrefix input kind
    | _ => do
      lowerByteInput input
      for output in input.nativeIdentifiers do bindPublic [output]
  else
    lowerByteInput input

theorem lowerCircuitInput_preservesOutputCapacityFrame (input : Input) :
    PreservesOutputCapacityFrame (lowerCircuitInput input) := by
  cases input with
  | mk name ty visibility span =>
    by_cases publicInput : (visibility == .«public») = true
    · have visibilityIsPublic : visibility = .«public» := by
        cases visibility with
        | «public» => rfl
        | «private» => cases publicInput
      subst visibility
      cases ty with
      | bytes width =>
        simpa [lowerCircuitInput, publicInput] using
          lowerPublicFixedBytesInputPrefix_preservesOutputCapacityFrame name width span
      | foreign kind =>
        simpa [lowerCircuitInput, publicInput] using
          lowerPublicForeignInputPrefix_preservesOutputCapacityFrame name kind span
      | _ =>
        simp only [lowerCircuitInput, publicInput, ite_true]
        apply bind_preservesOutputCapacityFrame _ _
          (lowerByteInput_preservesOutputCapacityFrame _ false)
        intro _
        exact bindPublicInputs_preservesOutputCapacityFrame _
    · simpa [lowerCircuitInput, publicInput] using
        (lowerByteInput_preservesOutputCapacityFrame {name, ty, visibility, span} false)

def lowerCircuitInputs (inputs : List Input) : LowerM Unit := do
  for input in inputs do lowerCircuitInput input

/-- Sizes the entire input prefix of the ordinary circuit lowerer using the
output slots from its emitted instructions. -/
theorem lowerCircuitInputs_preservesOutputCapacityFrame (inputs : List Input) :
    PreservesOutputCapacityFrame (lowerCircuitInputs inputs) := by
  unfold lowerCircuitInputs
  apply forIn_preservesOutputCapacityFrame
  intro input _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerCircuitInput_preservesOutputCapacityFrame input)
  intro _
  exact pure_preservesOutputCapacityFrame _

def lowerConstraints (constraints : List (Expr .bool)) : LowerM Unit := do
  for condition in constraints do
    let value ← lowerExpr condition
    emit "assert" [("cond", toJson value)]

theorem lowerConstraints_preservesOutputCapacityFrame
    (constraints : List (Expr .bool))
    (frames : ∀ condition ∈ constraints, PreservesOutputCapacityFrame (lowerExpr condition)) :
    PreservesOutputCapacityFrame (lowerConstraints constraints) := by
  unfold lowerConstraints
  apply forIn_preservesOutputCapacityFrame_of_mem
  intro condition member _
  apply bind_preservesOutputCapacityFrame _ _ (frames condition member)
  intro result
  apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
  intro _
  exact pure_preservesOutputCapacityFrame _

def lowerReturnPreflight (output : Output) : LowerM Unit :=
  match output with
  | {ty := .bytes 0, value, ..} => discard (lowerBytes value)
  | _ => pure ()

def lowerReturnFieldStep (output : Output) (values : List String) :
    LowerM (ForInStep (List String)) := do
  lowerReturnPreflight output
  match output.nativeReturnFields with
  | .error message => do
    rejectLowering message
    pure (ForInStep.yield values)
  | .ok fields =>
    let values ← forIn fields values fun field accumulator => do
      let value ← lowerExpr field
      pure (ForInStep.yield (accumulator ++ [value]))
    pure (ForInStep.yield values)

def lowerReturnFieldsFrom (outputs : List Output) (values : List String) : LowerM (List String) :=
  forIn outputs values lowerReturnFieldStep

def lowerReturnFields (outputs : List Output) : LowerM (List String) :=
  lowerReturnFieldsFrom outputs []

theorem lowerReturnPreflight_preservesOutputCapacityFrame (output : Output)
    (bytesFrame : match output with
      | {ty := .bytes 0, value, ..} => PreservesOutputCapacityFrame (lowerBytes value)
      | _ => True) :
    PreservesOutputCapacityFrame (lowerReturnPreflight output) := by
  cases output with
  | mk name ty value span =>
    cases ty with
    | bytes length =>
      cases length with
      | zero =>
        have valueFrame : PreservesOutputCapacityFrame (lowerBytes value) := bytesFrame
        intro state
        simp [lowerReturnPreflight, Functor.discard, Functor.mapConst]
        exact valueFrame state
      | succ length =>
        exact pure_preservesOutputCapacityFrame ()
    | _ =>
      exact pure_preservesOutputCapacityFrame ()

theorem lowerReturnFields_preservesOutputCapacityFrame (outputs : List Output)
    (preflight : ∀ output ∈ outputs, PreservesOutputCapacityFrame (lowerReturnPreflight output))
    (fields : ∀ output ∈ outputs, ∀ projections,
      output.nativeReturnFields = .ok projections → ∀ field ∈ projections,
        PreservesOutputCapacityFrame (lowerExpr field)) :
    PreservesOutputCapacityFrame (lowerReturnFields outputs) := by
  unfold lowerReturnFields lowerReturnFieldsFrom
  apply forIn_preservesOutputCapacityFrame_of_mem
  intro output member values
  unfold lowerReturnFieldStep
  apply bind_preservesOutputCapacityFrame _ _ (preflight output member)
  intro _
  cases projections : output.nativeReturnFields with
  | error message =>
    simp only
    exact rejectThenPure_preservesOutputCapacityFrame message (ForInStep.yield values)
  | ok projectionsList =>
    simp only
    apply bind_preservesOutputCapacityFrame
    · apply forIn_preservesOutputCapacityFrame_of_mem
      intro field fieldMember accumulator
      apply bind_preservesOutputCapacityFrame _ _
        (fields output member projectionsList projections field fieldMember)
      intro value
      exact pure_preservesOutputCapacityFrame (ForInStep.yield (accumulator ++ [value]))
    · intro returned
      exact pure_preservesOutputCapacityFrame (ForInStep.yield returned)

def lowerBody (c : Circuit) : LowerM Unit := do
  lowerCircuitInputs c.inputs
  lowerConstraints c.constraints
  let outputs ← lowerReturnFields c.outputs
  if !outputs.isEmpty then bindPublic outputs
  emit "output" [("vals", toJson outputs)]

/-- Compose the actual standalone circuit stages. The expression premises
apply to the circuit's constraints and to its emitted return projections. -/
theorem lowerBody_preservesOutputCapacityFrame (c : Circuit)
    (constraints : ∀ condition ∈ c.constraints, PreservesOutputCapacityFrame (lowerExpr condition))
    (preflight : ∀ output ∈ c.outputs, PreservesOutputCapacityFrame (lowerReturnPreflight output))
    (fields : ∀ output ∈ c.outputs, ∀ projections,
      output.nativeReturnFields = .ok projections → ∀ field ∈ projections,
        PreservesOutputCapacityFrame (lowerExpr field)) :
    PreservesOutputCapacityFrame (lowerBody c) := by
  unfold lowerBody
  apply bind_preservesOutputCapacityFrame _ _ (lowerCircuitInputs_preservesOutputCapacityFrame _)
  intro _
  apply bind_preservesOutputCapacityFrame _ _ (lowerConstraints_preservesOutputCapacityFrame _ constraints)
  intro _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerReturnFields_preservesOutputCapacityFrame _ preflight fields)
  intro outputs
  split
  · apply bind_preservesOutputCapacityFrame _ _
      (emit_preservesOutputCapacityFrame "impact"
        [("guard", toJson ("0x01" : String)), ("inputs", toJson outputs)])
    intro _
    exact emit_preservesOutputCapacityFrame _ _
  · exact emit_preservesOutputCapacityFrame _ _

private def loweringCapabilities : Capabilities :=
  { poseidon2 := true, persistentHash32 := true,
    persistentHashVector32 := true, persistentHashNative := true,
    bytes32Conversions := true, sha512 := true, keccak256 := true, typedBoolean := true, hashToCurve := true, foreignValues := true, foreignArithmetic := true, foreignByteConversions := true, jubjub := true }

def lowerCircuit (c : Circuit) (rewrites : Rewrites := .disabled) : Except Diagnostic Json := do
  Disclosure.circuit c
  let c := Passes.pruneCircuit c
  c.validate loweringCapabilities
  for condition in c.constraints do
    match checkConstants condition with
    | .error message => throw {span := c.span, message}
    | .ok _ => pure ()
  for output in c.outputs do
    match checkConstants output.value with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()
  let (_, result) := (lowerBody c).run {}
  let program := Json.mkObj [
    ("version", Json.mkObj [("major", toJson (4 : Nat)), ("minor", toJson (0 : Nat))]),
    ("inputs", Json.arr #[]),
    ("outputs", Json.arr ((c.outputs.flatMap fun output =>
      List.replicate output.nativeReturnFieldCount nativeType).toArray)),
    ("do_communications_commitment", toJson false),
    ("instructions", Json.arr (optimizedInstructions rewrites result.instructions))]
  let expected ← Native.expectedCircuit c
  validateProduced c.span (optimizedExpected rewrites expected) program

/-- Successful lowering necessarily passes the existing mandatory validation
against the independently reconstructed statement of the actual pruned source. -/
theorem lowerCircuit_validated (circuit : Circuit) (program : Json)
    (accepted : lowerCircuit circuit = .ok program) :
    ∃ expected, Native.expectedCircuit (Passes.pruneCircuit circuit) = .ok expected ∧
      Native.validate expected program = .ok () := by
  simp only [lowerCircuit, bind, bind_ok] at accepted
  rcases accepted with ⟨_, disclosure, _, validation, _, constants, _, outputConstants, gate⟩
  cases produced : (lowerBody (Passes.pruneCircuit circuit)).run {} with
  | mk value state =>
    simp only [produced] at gate
    rw [bind_ok] at gate
    rcases gate with ⟨expected, expectedAccepted, producerAccepted⟩
    obtain ⟨equal, checked⟩ := (validateProduced_ok _ _ _ _).mp producerAccepted
    exact ⟨expected, expectedAccepted, by rw [equal]; exact checked⟩

private theorem lowerCircuit_instructions_with_rewrites (circuit : Circuit) (rewrites : Rewrites)
    (program : Json) (accepted : lowerCircuit circuit rewrites = .ok program) :
    Native.arrayField program "instructions" = .ok
      (optimizedInstructions rewrites
        ((lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions) := by
  cases rewrites <;> simp only [lowerCircuit, bind, bind_ok] at accepted
  all_goals
    rcases accepted with ⟨_, disclosure, _, validation, _, constants, _, outputConstants, gate⟩
    cases produced : (lowerBody (Passes.pruneCircuit circuit)).run {} with
    | mk value state =>
      simp only [produced] at gate
      rw [bind_ok] at gate
      rcases gate with ⟨expected, expectedAccepted, producerAccepted⟩
      obtain ⟨equal, checked⟩ := (validateProduced_ok _ _ _ _).mp producerAccepted
      rw [equal]
      rfl

/-- Relate the accepted JSON instruction vector to the actual lowerBody run. -/
theorem lowerCircuit_instructions (circuit : Circuit) (program : Json)
    (accepted : lowerCircuit circuit = .ok program) :
    Native.arrayField program "instructions" =
      .ok ((lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions := by
  exact lowerCircuit_instructions_with_rewrites circuit .disabled program accepted

/-- Both accepted rewrite modes consume the same pruned lowerBody vector. The
comparison-enabled result adds comparison reuse after range deduplication. -/
theorem lowerCircuit_comparison_pipeline
    (circuit : Circuit) (rangeProgram comparisonProgram : Json)
    (rangeAccepted : lowerCircuit circuit .rangeAndAssertions = .ok rangeProgram)
    (comparisonAccepted : lowerCircuit circuit .includingComparisons = .ok comparisonProgram) :
    let raw := ((lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions
    Native.arrayField rangeProgram "instructions" =
        .ok (RangeDedup.removeDuplicateAssertions (RangeDedup.run raw)) ∧
      Native.arrayField comparisonProgram "instructions" =
        .ok (RangeDedup.removeDuplicateAssertions (RangeDedup.reuseComparisons
          (RangeDedup.run raw))) := by
  constructor
  · simpa [optimizedInstructions] using
      (lowerCircuit_instructions_with_rewrites circuit .rangeAndAssertions rangeProgram
        rangeAccepted)
  · simpa [optimizedInstructions] using
      (lowerCircuit_instructions_with_rewrites circuit .includingComparisons comparisonProgram
        comparisonAccepted)

set_option maxHeartbeats 600000 in
/-- The comparison-enabled accepted vector is the exact comparison rewrite of
the accepted range-and-assertion vector for the same source circuit. -/
theorem lowerCircuit_comparison_instructions_reuse_range_instructions
    (circuit : Circuit) (rangeProgram comparisonProgram : Json)
    (rangeAccepted : lowerCircuit circuit .rangeAndAssertions = .ok rangeProgram)
    (comparisonAccepted : lowerCircuit circuit .includingComparisons = .ok comparisonProgram) :
    ∃ rangeInstructions,
      Native.arrayField rangeProgram "instructions" = .ok rangeInstructions ∧
      Native.arrayField comparisonProgram "instructions" =
        .ok (RangeDedup.reuseComparisons rangeInstructions) := by
  obtain ⟨rangeInstructions, comparisonInstructions⟩ :=
    lowerCircuit_comparison_pipeline circuit rangeProgram comparisonProgram
      rangeAccepted comparisonAccepted
  refine ⟨RangeDedup.removeDuplicateAssertions
    (RangeDedup.run ((lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions),
    rangeInstructions, ?_⟩
  rw [comparisonInstructions]
  change Except.ok (RangeDedup.removeDuplicateAssertions (RangeDedup.reuseComparisons
    (RangeDedup.run ((lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions))) =
      Except.ok (RangeDedup.reuseComparisons (RangeDedup.removeDuplicateAssertions
        (RangeDedup.run ((lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions)))
  congr 1
  exact (RangeDedup.reuseComparisons_removeDuplicateAssertions
    (RangeDedup.run ((lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions)).symm

end Noctium.Backend.Zkir
