import Noctium.Backend.NativeProducer.InputSeeding
import Noctium.Backend.NativeProducer.OutputDefinitions

namespace Noctium.Backend.Native

open Lean

private def expectedTerms (expected : Expected) : List Term :=
  expected.returns ++ expected.assertions ++ expected.groups.flatten ++
    expected.groupGuards ++ expected.bounds.map Prod.fst ++
    (expected.inputs ++ expected.rawInputs).filterMap (·.activityGuard)

/-- The indexed loop used by `validate`, kept named so its successful trace can
be consumed by producer-side resource proofs. -/
def validateInstructionLoop (expected : Expected) (items : List (Json × Nat))
    (initial : State) : Except String State :=
  forIn items initial fun (instruction, index) state =>
    match validateInstruction expected state instruction with
    | .ok next => pure (.yield next)
    | .error message => do
      throw s!"native instruction {index}: {message}"
      pure (.yield state)

theorem validateInstructionLoop_prefixInvariant {expected : Expected}
    {items : List (Json × Nat)} {initial final : State} (property : State → Prop)
    (initialProperty : property initial)
    (preserved : ∀ {state next instruction}, property state →
      validateInstruction expected state instruction = .ok next → property next)
    (accepted : validateInstructionLoop expected items initial = .ok final) :
    property final ∧ ∀ instruction index, (instruction, index) ∈ items →
      ∃ state next, property state ∧
        validateInstruction expected state instruction = .ok next ∧ property next := by
  induction items generalizing initial final with
  | nil =>
    have finalEq : final = initial := by
      have initialEq : initial = final := by
        injection accepted
      exact initialEq.symm
    subst final
    constructor
    · exact initialProperty
    · simp
  | cons head tail ih =>
    rw [validateInstructionLoop, List.forIn_cons] at accepted
    cases checked : validateInstruction expected initial head.1 with
    | error message => simp [checked, Bind.bind, Except.bind] at accepted
    | ok next =>
      simp only [checked, bind_pure_comp] at accepted
      have nextProperty := preserved initialProperty checked
      obtain ⟨finalProperty, tailVisits⟩ := ih nextProperty accepted
      constructor
      · exact finalProperty
      · intro instruction index member
        have member' : (instruction, index) = head ∨ (instruction, index) ∈ tail := by
          simpa only [List.mem_cons] using member
        rcases member' with headMember | tailMember
        · have instructionEq : instruction = head.1 := congrArg Prod.fst headMember
          subst instruction
          exact ⟨initial, next, initialProperty, checked, nextProperty⟩
        · exact tailVisits instruction index tailMember

theorem validateInstructionLoop_checks {expected : Expected}
    {items : List (Json × Nat)} {initial final : State}
    (accepted : validateInstructionLoop expected items initial = .ok final) :
    ∀ instruction ∈ items.map Prod.fst, ∃ state next,
      validateInstruction expected state instruction = .ok next := by
  intro instruction member
  obtain ⟨⟨raw, index⟩, indexedMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, visits⟩ := validateInstructionLoop_prefixInvariant
    (expected := expected) (items := items) (initial := initial) (final := final)
    (property := fun _ => True) True.intro
    (by intro state next instruction _ _; trivial) accepted
  obtain ⟨state, next, _, checked, _⟩ := visits raw index indexedMember
  exact ⟨state, next, checked⟩

private theorem zipIdx_values {α : Type} (items : List α) (offset : Nat) :
    (items.zipIdx offset).map Prod.fst = items := by
  induction items generalizing offset with
  | nil => rfl
  | cons head tail ih => simp only [List.zipIdx_cons, List.map_cons, ih]

def opcode (instruction : Json) : String :=
  (stringField instruction "op").toOption.getD ""

def finalOutputShape (instructions : List Json) : Bool :=
  !instructions.isEmpty && (instructions.map opcode).count "output" == 1 &&
    (instructions.getLast?.map opcode).getD "" == "output"

def requireFinalOutput (instructions : List Json) : Except String Unit :=
  ensure (finalOutputShape instructions) "native program requires exactly one final Output"

def sourceMaximum : Ty → Nat
  | .native => Field.modulus - 1
  | .bool => 1
  | .uint maximum => maximum
  | .bytes _ => 0
  | .opaqueBytes => Field.modulus - 1
  | .opaqueString => Field.modulus - 1
  | .jubjubScalar => Jubjub.scalarOrder - 1
  | .jubjubPoint | .foreign _ => 0

def checkBound (state : State) (term : Term) (maximum : Nat) : Except String Unit := do
  let bounded := match term with
    | .constant value => value ≤ maximum
    | _ => state.definitions.any fun (_, fact) => fact.term == term && fact.maximum ≤ maximum
  ensure bounded "typed source range/Boolean requirement is absent from native constraints"

/-- Check the same exact relation as `checkBound` for all source bounds in one
canonical arena. This avoids repeatedly traversing a large shared term DAG. -/
def checkBounds (state : State) (bounds : List (Term × Nat)) : Except String Unit :=
  ensure (Term.boundsCovered
    (state.definitions.map fun (_, fact) => (fact.term, fact.maximum)) bounds)
    "typed source range/Boolean requirement is absent from native constraints"

/-- Validate the source type and required constraints for a bound input. -/
def checkInputRequirement (state : State) (input : InputRequirement) : Except String Unit := do
  ensure (!input.ty.isBytes) "Bytes32 must be expanded into UInt8 native inputs"
  match input.ty with
  | .foreign kind => do
    let value ← operand state input.identifier
    ensure (value.valueType == .foreign kind) "foreign input lost its source type"
    requireForeignValid value
  | _ => do
    let maximum := if input.canonicalJubjubScalar then Jubjub.scalarOrder - 1
      else sourceMaximum input.ty
    checkBound state (.input input.identifier) maximum
  if input.canonicalJubjubScalar then
    ensure (state.canonicalScalarInputs.contains input.identifier)
      "typed JubjubScalar input lacks its canonical reduce/encode equality bridge"

/-- Reject a missing input, activity group or assertion required by the supplied statement. -/
def validate (expected : Expected) (program : Json) : Except String Unit := do
  ensureGraphBudget (expectedTerms expected)
  ensure (expected.groupGuards.isEmpty || expected.groupGuards.length == expected.groups.length)
    "source activity guard schedule length mismatch"
  fields program ["version", "inputs", "outputs", "do_communications_commitment", "instructions"]
  let version ← program.getObjVal? "version"
  fields version ["major", "minor"]
  ensure ((← natField version "major") == 4 && (← natField version "minor") == 0)
    "unsupported native producer IR version"
  let instructions ← arrayField program "instructions"
  ensure (instructions.size ≤ maxInstructions &&
    expected.rawInputs.length + expected.inputs.length ≤ maxInputs &&
    expected.returns.length ≤ 256 && expected.groups.length ≤ maxInstructions &&
    expected.assertions.length ≤ maxInstructions)
    "native producer resource limit exceeded"
  let rawInputs ← arrayField program "inputs"
  ensure (rawInputs.size == expected.rawInputs.length)
    "native raw call input header count mismatch"
  let rawNames := expected.rawInputs.map (·.identifier)
  let instructionNames := expected.inputs.map (·.identifier)
  ensure ((rawNames ++ instructionNames).eraseDups.length == rawNames.length + instructionNames.length)
    "native raw and instruction input names collide"
  let mut state ← seedRawInputs expected rawInputs
  let returns ← arrayField program "outputs"
  ensure (returns.size == expected.returns.length) "native output header count mismatch"
  for output in returns do nativeType output
  ensure ((← (← program.getObjVal? "do_communications_commitment").getBool?) ==
    (expected.mode == .ledgerCall)) "native communication commitment policy mismatch"
  requireFinalOutput instructions.toList
  state ← validateInstructionLoop expected instructions.toList.zipIdx state
  ensureGraphBudget (expectedTerms expected ++ state.definitions.map (·.2.term))
  ensure (state.inputCount == expected.inputs.length) "missing native transcript input"
  ensure (state.groupCount == expected.groups.length) "missing native transcript activity group"
  ensure (state.assertionCount == expected.assertions.length) "missing or reordered typed source assertion"
  for input in expected.rawInputs ++ expected.inputs do
    checkInputRequirement state input
  for pair in state.requiredCoordinateEqualities do
    ensure (state.establishedCoordinateEqualities.contains pair)
      "Jubjub FromCoordinates lacks exact Native x/y roundtrip constraints"
  checkBounds state expected.bounds
  pure ()

/-- Producer admission bounds the row count and the output slots separately.
A row may define several names, up to the validated vector limit. -/
theorem validate_instruction_and_output_bounds {expected : Expected} {program : Json}
    (accepted : validate expected program = .ok ()) :
    ∃ instructions : Array Json,
      arrayField program "instructions" = .ok instructions ∧
      instructions.size ≤ maxInstructions ∧
      outputDefinitionsInInstructions instructions.toList ≤ instructions.size * maxVectorLength := by
  unfold validate at accepted
  simp only [nBindOk] at accepted
  rcases accepted with ⟨initialGraph, initialGraphParsed, guardValue, guardParsed, programFields, programFieldsParsed,
    versionJson, versionParsed, versionFields, versionFieldsParsed,
    major, majorParsed, minor, minorParsed, versionCheck, versionCheckParsed,
    instructions, parsedInstructions, resources, resourceParsed,
    rawInputs, rawInputsParsed, rawInputCount, rawInputCountParsed,
    inputNames, inputNamesParsed, seedState, seedStateParsed,
    returns, returnsParsed, returnCount, returnCountParsed,
    outputTypes, outputTypesParsed,
    commitmentJson, commitmentParsed, commitment, commitmentParsedBool,
    commitmentCheck, commitmentCheckParsed, finalOutput, finalOutputParsed,
    finalState, instructionTrace, graphBudget, graphBudgetParsed,
    inputCount, inputCountParsed, groupCount, groupCountParsed,
    assertionCount, assertionCountParsed,
    inputChecks, inputChecksParsed, coordinateChecks, coordinateChecksParsed,
    boundChecks, boundChecksParsed, _⟩
  have checks := validateInstructionLoop_checks instructionTrace
  have instructionChecks : ∀ instruction ∈ instructions.toList,
      ∃ state next, validateInstruction expected state instruction = .ok next := by
    simpa only [zipIdx_values] using checks
  have resourcesBool := nEnsureOk.mp resourceParsed
  have resources1 := (Bool.and_eq_true_iff.mp resourcesBool).1
  have resources2 := (Bool.and_eq_true_iff.mp resources1).1
  have resources3 := (Bool.and_eq_true_iff.mp resources2).1
  have instructionCapBool := (Bool.and_eq_true_iff.mp resources3).1
  have instructionCap := of_decide_eq_true instructionCapBool
  have total := validatedInstructions_output_definitions_bound instructionChecks
  exact ⟨instructions, parsedInstructions, instructionCap, by simpa using total⟩

theorem validate_output_definitions_by_instruction_count {expected : Expected} {program : Json}
    (accepted : validate expected program = .ok ()) :
    ∃ instructions : Array Json,
      arrayField program "instructions" = .ok instructions ∧
      outputDefinitionsInInstructions instructions.toList ≤ maxInstructions * maxVectorLength := by
  obtain ⟨instructions, parsed, rows, outputs⟩ := validate_instruction_and_output_bounds accepted
  exact ⟨instructions, parsed, Nat.le_trans outputs (Nat.mul_le_mul_right maxVectorLength rows)⟩

theorem final_output_required (instructions : List Json) :
    requireFinalOutput instructions = .ok () ↔ finalOutputShape instructions = true := by
  simp [requireFinalOutput, ensure]
  cases finalOutputShape instructions <;> simp
  rfl

theorem established_boolean_range (fact : Fact) (value : Nat)
    (hmax : fact.maximum ≤ 1) (hvalue : value ≤ fact.maximum) : value = 0 ∨ value = 1 := by omega

theorem require_boolean_iff (fact : Fact) :
    requireBoolean fact = .ok () ↔ fact.maximum ≤ 1 := by
  simp [requireBoolean, ensure]
  split <;> simp_all
  rfl

end Noctium.Backend.Native
