import Noctium.Verification.RangeDedupProducer
import Noctium.Verification.NativeInputOrdinal
import Noctium.Verification.RangeDedupComparisonMeaning
import Noctium.Verification.RangeDedupAssertMeaning
import Noctium.Verification.RangeDedupWholeTrace
import Noctium.Verification.RangeDedupKernel
import Noctium.Verification.ScalarValidationNativeDefinitions
import Noctium.Verification.ScalarValidationHashMeaning
import Noctium.Verification.ScalarValidationOutputMeaning
import Noctium.Verification.ScalarValidationProjectionComparison
import Noctium.Verification.ScalarValidationOpcodeProfile
import Noctium.Verification.GuardedImpactObservation

namespace Noctium.Verification.RangeDedupAcceptedArray

open Lean Backend.Native NativeRelation NativeRelationJson
open Noctium.Backend.RangeDedup
open Noctium.Verification.RangeDedup
open Noctium.Verification.RangeDedupProducer
open Noctium.Verification.NativeInputOrdinal
open Noctium.Verification.RangeDedupAssertMeaning (CheckedAssertions)
open Noctium.Verification.ScalarValidationMeaning
open Noctium.Verification.ScalarValidationArithmeticLoop
open Noctium.Verification.ScalarValidationNativeLoop
open Noctium.Verification.ScalarValidationNativeDefinitions
open Noctium.Verification.ScalarValidationHashMeaning
open Noctium.Verification.ScalarValidationOutputMeaning
open Noctium.Verification.ScalarValidationProjection
open Noctium.Verification.ScalarValidationProjectionComparison
open Noctium.Verification.ScalarNormalization
open Noctium.Verification.GuardedImpactObservation

/-- Observe one source-declared Impact group at its producer cursor. The raw
group remains in `Expected.groups`; activity affects only its public payload. -/
def expectedImpactObservationAt (hash : Hash) (inputs : Assignment)
    (expected : Backend.Native.Expected) (ordinal : Nat) : Option Observation := do
  let guard ← ScalarValidationOutputMeaning.sourceImpactGuard expected
    {groupCount := ordinal}
  let group ← expected.groups[ordinal]?
  sourceObservation hash inputs guard group

/-- Public payloads for a contiguous part of the source Impact schedule.
Inactive groups retain their width and contain zero fields. -/
def expectedImpactPayloadsFrom (hash : Hash) (inputs : Assignment)
    (expected : Backend.Native.Expected) (ordinal : Nat) : Nat → Option (List (List Scalar))
  | 0 => some []
  | count + 1 => do
      let observation ← expectedImpactObservationAt hash inputs expected ordinal
      let rest ← expectedImpactPayloadsFrom hash inputs expected (ordinal + 1) count
      pure (observation.payload :: rest)

def expectedImpactPayloads (hash : Hash) (inputs : Assignment)
    (expected : Backend.Native.Expected) : Option (List (List Scalar)) :=
  expectedImpactPayloadsFrom hash inputs expected 0 expected.groups.length

theorem expectedImpactPayloadsFrom_congr (hash : Hash) (inputs : Assignment)
    {left right : Backend.Native.Expected}
    (sameGroups : left.groups = right.groups)
    (sameGuards : left.groupGuards = right.groupGuards) :
    ∀ ordinal count,
      expectedImpactPayloadsFrom hash inputs left ordinal count =
        expectedImpactPayloadsFrom hash inputs right ordinal count := by
  have sameObservation : ∀ ordinal,
      expectedImpactObservationAt hash inputs left ordinal =
        expectedImpactObservationAt hash inputs right ordinal := by
    intro ordinal
    unfold expectedImpactObservationAt
    simp [ScalarValidationOutputMeaning.sourceImpactGuard, sameGroups, sameGuards]
  intro ordinal count
  induction count generalizing ordinal with
  | zero => rfl
  | succ count ih =>
    simp only [expectedImpactPayloadsFrom, sameObservation, ih]

theorem expectedImpactPayloads_congr (hash : Hash) (inputs : Assignment)
    {left right : Backend.Native.Expected}
    (sameGroups : left.groups = right.groups)
    (sameGuards : left.groupGuards = right.groupGuards) :
    expectedImpactPayloads hash inputs left = expectedImpactPayloads hash inputs right := by
  unfold expectedImpactPayloads
  rw [sameGroups]
  exact expectedImpactPayloadsFrom_congr hash inputs sameGroups sameGuards 0 right.groups.length

private theorem mapM_of_map_some {α β : Type} (f : α → Option β)
    {items : List α} {values : List β}
    (matched : items.map f = values.map some) : items.mapM f = some values := by
  induction items generalizing values with
  | nil => cases values <;> simp_all
  | cons head tail ih =>
    cases values with
    | nil => simp at matched
    | cons value rest =>
      simp only [List.map_cons, List.cons.injEq] at matched
      simp [List.mapM_cons, matched.1, ih matched.2]

private theorem expectedImpactPayloadsFrom_allActive
    (hash : Hash) (inputs : Assignment) (expected : Backend.Native.Expected)
    (guardsEmpty : expected.groupGuards = []) :
    ∀ {ordinal count payloads}, ordinal + count = expected.groups.length →
      (expected.groups.drop ordinal).map
        (fun group => group.map (interpret hash inputs)) =
          payloads.map (List.map some) →
      expectedImpactPayloadsFrom hash inputs expected ordinal count = some payloads := by
  intro ordinal count
  induction count generalizing ordinal with
  | zero =>
    intro payloads range meaning
    have ordinalEq : ordinal = expected.groups.length := by omega
    have emptySuffix : expected.groups.drop ordinal = [] := by
      rw [ordinalEq]
      exact List.drop_length
    cases payloads with
    | nil => simp [expectedImpactPayloadsFrom]
    | cons payload rest => simp [emptySuffix] at meaning
  | succ count ih =>
    intro payloads range meaning
    have ordinalLt : ordinal < expected.groups.length := by omega
    cases suffix : expected.groups.drop ordinal with
    | nil =>
      have suffixLength : (expected.groups.drop ordinal).length = 0 := by simp [suffix]
      simp [List.length_drop] at suffixLength
      omega
    | cons group rest =>
      have groupSelected : expected.groups[ordinal]? = some group := by
        have headSelected : (expected.groups.drop ordinal)[0]? = some group := by
          simp [suffix]
        simpa only [List.getElem?_drop, Nat.add_zero] using headSelected
      have guardSelected : sourceImpactGuard expected {groupCount := ordinal} =
          some (.constant 1) := by
        simp [ScalarValidationOutputMeaning.sourceImpactGuard, guardsEmpty]
      have meaningSplit :
          group.map (interpret hash inputs) ::
            rest.map (fun item => item.map (interpret hash inputs)) =
          payloads.map (List.map some) := by
        simpa [suffix] using meaning
      cases payloads with
      | nil => simp at meaningSplit
      | cons payload payloadTail =>
        simp only [List.map_cons, List.cons.injEq] at meaningSplit
        obtain ⟨headMeaning, tailMeaning⟩ := meaningSplit
        have payloadValues := mapM_of_map_some (interpret hash inputs) headMeaning
        have sourceHead : expectedImpactObservationAt hash inputs expected ordinal =
            some ⟨true, payload⟩ := by
          unfold expectedImpactObservationAt
          rw [guardSelected, groupSelected]
          simp [sourceObservation, payloadValues, ScalarNormalization.interpret, observeImpact]
        have suffixTail : expected.groups.drop (ordinal + 1) = rest := by
          have tailEq := congrArg List.tail suffix
          simpa [List.tail_drop] using tailEq
        have restResult := ih (ordinal := ordinal + 1) (payloads := payloadTail)
          (by omega) (by simpa [suffixTail] using tailMeaning)
        simp [expectedImpactPayloadsFrom, sourceHead, restResult]

theorem expectedImpactPayloads_allActive
    (hash : Hash) (inputs : Assignment) (expected : Backend.Native.Expected)
    (payloads : List (List Scalar))
    (guardsEmpty : expected.groupGuards = [])
    (meaning : expected.groups.map (fun group => group.map (interpret hash inputs)) =
      payloads.map (List.map some)) :
    expectedImpactPayloads hash inputs expected = some payloads := by
  unfold expectedImpactPayloads
  apply expectedImpactPayloadsFrom_allActive hash inputs expected guardsEmpty
  · simp
  · simpa using meaning

/-- The bounded producer trace class used below permits arbitrary ordering of
native input/arithmetic steps, comparisons, assertions, Impact groups, and a checked output.
Other producer opcodes need their own state-meaning step before they enter this
induction. -/
inductive AcceptedMeaningStep (hash : Hash) (witness : Assignment) (raw : Json) : Prop where
  | native (steps : NativeStepHolds hash witness raw) : AcceptedMeaningStep hash witness raw
  | boolean {value : Operand}
      (opcode : Backend.Native.stringField raw "op" = .ok "constrain_to_boolean")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.boolean value))
      (holds : Instruction.Holds hash witness (.boolean value)) :
      AcceptedMeaningStep hash witness raw
  | bits {value : Operand} {width : Nat}
      (opcode : Backend.Native.stringField raw "op" = .ok "constrain_bits")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.bits value width))
      (holds : Instruction.Holds hash witness (.bits value width)) :
      AcceptedMeaningStep hash witness raw
  | lessThan {left right : Operand} {width : Nat} {output : String}
      (opcode : Backend.Native.stringField raw "op" = .ok "less_than")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.lessThan left right width output))
      (holds : Instruction.Holds hash witness (.lessThan left right width output)) :
      AcceptedMeaningStep hash witness raw
  | assertion {condition : Operand}
      (opcode : Backend.Native.stringField raw "op" = .ok "assert")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.assert condition))
      (holds : Instruction.Holds hash witness (.assert condition)) :
      AcceptedMeaningStep hash witness raw
  | constrainEq {left right : Operand}
      (opcode : Backend.Native.stringField raw "op" = .ok "constrain_eq")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.equal left right))
      (holds : Instruction.Holds hash witness (.equal left right)) :
      AcceptedMeaningStep hash witness raw
  | testEq {left right : Operand} {output : String}
      (opcode : Backend.Native.stringField raw "op" = .ok "test_eq")
      (decoded : NativeRelationJson.decodeInstruction raw =
        .ok (.testEq left right output))
      (holds : Instruction.Holds hash witness (.testEq left right output)) :
      AcceptedMeaningStep hash witness raw
  | logicalNot {value : Operand} {output : String}
      (opcode : Backend.Native.stringField raw "op" = .ok "not")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.not value output))
      (holds : Instruction.Holds hash witness (.not value output)) :
      AcceptedMeaningStep hash witness raw
  | transientHash {values : List Operand} {output : String}
      (opcode : Backend.Native.stringField raw "op" = .ok "transient_hash")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.hash values output))
      (holds : Instruction.Holds hash witness (.hash values output)) :
      AcceptedMeaningStep hash witness raw
  | nativeSelect {condition yes no : Operand} {output : String}
      (opcode : Backend.Native.stringField raw "op" = .ok "cond_select")
      (decoded : NativeRelationJson.decodeInstruction raw =
        .ok (.select condition yes no output))
      (holds : Instruction.Holds hash witness (.select condition yes no output)) :
      AcceptedMeaningStep hash witness raw
  | copy {source : Operand} {destination : String}
      (opcode : Backend.Native.stringField raw "op" = .ok "copy")
      (decoded : NativeRelationJson.decodeInstruction raw =
        .ok (.equal source (.reference destination)))
      (holds : Instruction.Holds hash witness
        (.equal source (.reference destination))) :
      AcceptedMeaningStep hash witness raw
  | impact {guard : Operand} {values : List Operand}
      (opcode : Backend.Native.stringField raw "op" = .ok "impact")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.impact guard values)) :
      AcceptedMeaningStep hash witness raw
  | guardedImpact {guard : Operand} {values : List Operand}
      (opcode : Backend.Native.stringField raw "op" = .ok "impact")
      (decodedGuard : NativeRelationJson.decodeOperandField raw "guard" = .ok guard)
      (decodedPayload : (do NativeRelationJson.decodeOperands (← raw.getObjVal? "inputs")) =
        .ok values) :
      AcceptedMeaningStep hash witness raw
  | output {values : List Operand}
      (opcode : Backend.Native.stringField raw "op" = .ok "output")
      (decoded : NativeRelationJson.decodeInstruction raw = .ok (.output values)) :
      AcceptedMeaningStep hash witness raw

private theorem decodedLessThanFields {raw : Json} {left right : Operand}
    {width : Nat} {output : String}
    (opcode : Backend.Native.stringField raw "op" = .ok "less_than")
    (decoded : NativeRelationJson.decodeInstruction raw =
      .ok (.lessThan left right width output)) :
    NativeRelationJson.decodeOperandField raw "a" = .ok left ∧
      NativeRelationJson.decodeOperandField raw "b" = .ok right ∧
      NativeRelationJson.naturalField raw "bits" = .ok width := by
  unfold NativeRelationJson.decodeInstruction at decoded
  simp only [ScalarValidationMeaning.bind_ok,
    ScalarValidationOutputMeaning.nativeJson_stringField_eq] at decoded
  rcases decoded with ⟨opcodeName, opcodeParsed, body⟩
  have opcodeEq : opcodeName = "less_than" := Except.ok.inj (opcodeParsed.symm.trans opcode)
  subst opcodeName
  simp only [ScalarValidationMeaning.bind_ok] at body
  rcases body with ⟨_, _, body⟩
  rcases body with ⟨_, bitsParsed, body⟩
  rcases body with ⟨_, _, body⟩
  rcases body with ⟨_, leftParsed, body⟩
  rcases body with ⟨_, rightParsed, body⟩
  rcases body with ⟨_, _, body⟩
  rcases body with ⟨_, _, result⟩
  simp only [Pure.pure, Except.pure] at result
  have resultEq := Except.ok.inj result
  injection resultEq with leftEq rightEq widthEq outputEq
  subst left right width output
  exact ⟨leftParsed, rightParsed, bitsParsed⟩

private theorem decodedTestEqFields {raw : Json} {left right : Operand} {output : String}
    (opcode : Backend.Native.stringField raw "op" = .ok "test_eq")
    (decoded : NativeRelationJson.decodeInstruction raw =
      .ok (.testEq left right output)) :
    NativeRelationJson.decodeOperandField raw "a" = .ok left ∧
      NativeRelationJson.decodeOperandField raw "b" = .ok right ∧
      Backend.Native.stringField raw "output" = .ok output := by
  unfold NativeRelationJson.decodeInstruction at decoded
  simp only [ScalarValidationMeaning.bind_ok,
    ScalarValidationOutputMeaning.nativeJson_stringField_eq] at decoded
  rcases decoded with ⟨opcodeName, opcodeParsed, body⟩
  have opcodeEq : opcodeName = "test_eq" :=
    Except.ok.inj (opcodeParsed.symm.trans opcode)
  subst opcodeName
  simp only [ScalarValidationMeaning.bind_ok] at body
  rcases body with ⟨_, _, leftName, leftParsed, rightName, rightParsed,
    outputName, outputParsed, _, _, result⟩
  simp only [Pure.pure, Except.pure] at result
  have resultEq := Except.ok.inj result
  injection resultEq with leftEq rightEq outputEq
  subst left right output
  exact ⟨leftParsed, rightParsed, outputParsed⟩

private theorem decodedBooleanField {raw : Json} {value : Operand}
    (opcode : Backend.Native.stringField raw "op" = .ok "constrain_to_boolean")
    (decoded : NativeRelationJson.decodeInstruction raw = .ok (.boolean value)) :
    NativeRelationJson.decodeOperandField raw "val" = .ok value := by
  simp [NativeRelationJson.decodeInstruction,
    ScalarValidationOutputMeaning.nativeJson_stringField_eq, opcode,
    ScalarValidationMeaning.bind_ok, ScalarValidationOutputMeaning.map_ok] at decoded
  rcases decoded with ⟨_, valueParsed⟩
  exact valueParsed

private theorem decodedBitsFields {raw : Json} {value : Operand} {width : Nat}
    (opcode : Backend.Native.stringField raw "op" = .ok "constrain_bits")
    (decoded : NativeRelationJson.decodeInstruction raw = .ok (.bits value width)) :
    NativeRelationJson.decodeOperandField raw "val" = .ok value ∧
      NativeRelationJson.naturalField raw "bits" = .ok width := by
  simp [NativeRelationJson.decodeInstruction,
    ScalarValidationOutputMeaning.nativeJson_stringField_eq, opcode,
    ScalarValidationMeaning.bind_ok, ScalarValidationOutputMeaning.map_ok] at decoded
  rcases decoded with ⟨_, foundWidth, widthParsed, _, foundValue, valueParsed, result⟩
  rcases result with ⟨valueEq, widthEq⟩
  cases valueEq
  cases widthEq
  exact ⟨valueParsed, widthParsed⟩

private theorem decodedImpactFields {raw : Json} {guard : Operand} {values : List Operand}
    (opcode : Backend.Native.stringField raw "op" = .ok "impact")
    (decoded : NativeRelationJson.decodeInstruction raw = .ok (.impact guard values)) :
    NativeRelationJson.decodeOperandField raw "guard" = .ok guard ∧
      (do NativeRelationJson.decodeOperands (← raw.getObjVal? "inputs")) = .ok values := by
  simp [NativeRelationJson.decodeInstruction,
    ScalarValidationOutputMeaning.nativeJson_stringField_eq, opcode,
    ScalarValidationMeaning.bind_ok] at decoded
  rcases decoded with ⟨_, found, foundParsed, body⟩
  cases found with
  | immediate active =>
    simp only [ScalarValidationMeaning.bind_ok] at body
    rcases body with ⟨guardChecked, body⟩
    rcases body with ⟨inputJson, inputsParsed, body⟩
    rcases body with ⟨inputJsonParsed, body⟩
    obtain ⟨decodedValues, valuesDecoded, payloadEq⟩ :=
      ScalarValidationOutputMeaning.map_ok.mp body
    injection payloadEq with guardEq valuesEq
    cases guardEq
    cases valuesEq
    refine ⟨foundParsed, ?_⟩
    simp only [inputJsonParsed, valuesDecoded, Bind.bind, Except.bind]
  | reference name =>
    simp only [Bind.bind, Except.bind] at body
    simp at body

private theorem observed_payload_is_masked {guard : Scalar} {values : List Scalar}
    {observation : Observation}
    (accepted : observeImpact guard values = some observation) :
    (if guard = one then values else List.replicate values.length zero) =
      observation.payload := by
  by_cases active : guard = one
  · simp [observeImpact, active] at accepted
    cases accepted
    simp [active]
  · by_cases inactive : guard = zero
    · simp [observeImpact, inactive, zero_ne_one] at accepted
      cases accepted
      simp [inactive, zero_ne_one]
    · simp [observeImpact, active, inactive] at accepted

private theorem reference_not_immediate {text : String}
    (reference : text.startsWith "%" = true) : text.startsWith "0x" = false := by
  have prefixed : ['%'] <+: text.toList := by simpa using reference
  rcases prefixed with ⟨tail, equal⟩
  apply String.startsWith_string_eq_false_iff.mpr
  rw [← equal]
  simp

private theorem decodedReference {raw : Json} {name text : String} {value : Operand}
    (textParsed : Backend.Native.stringField raw name = .ok text)
    (decoded : NativeRelationJson.decodeOperandField raw name = .ok value)
    (reference : text.startsWith "%" = true) : value = .reference text := by
  unfold Backend.Native.stringField at textParsed
  unfold NativeRelationJson.decodeOperandField at decoded
  simp only [ScalarValidationMeaning.bind_ok] at textParsed decoded
  rcases textParsed with ⟨json, jsonParsed, textParsed⟩
  rcases decoded with ⟨same, sameParsed, decoded⟩
  rw [jsonParsed] at sameParsed
  cases sameParsed
  unfold NativeRelationJson.decodeOperand at decoded
  simp only [ScalarValidationMeaning.bind_ok] at decoded
  rcases decoded with ⟨sameText, sameTextParsed, decoded⟩
  rw [textParsed] at sameTextParsed
  cases sameTextParsed
  simp only [reference_not_immediate reference, Bool.false_eq_true, ↓reduceIte,
    ScalarValidationMeaning.bind_ok] at decoded
  rcases decoded with ⟨_, _, result⟩
  cases result
  rfl

/-- The accepted producer loop's per-item bounds become concrete bounds for
each decoded comparison under that occurrence's checked prefix meaning. This
works for every list member, including repeated pairs separated by other
instructions. -/
theorem accepted_lessThan_witnessBounds
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {state next : Backend.Native.State}
    {raw : Json} {left right : Operand} {width : Nat} {output : String}
    (meaning : StateMeaning hash inputs witness state)
    (opcode : Backend.Native.stringField raw "op" = .ok "less_than")
    (decoded : NativeRelationJson.decodeInstruction raw =
      .ok (.lessThan left right width output))
    (accepted : Backend.Native.validateInstruction expected state raw = .ok next) :
    (left.read witness).val < 2 ^ width ∧ (right.read witness).val < 2 ^ width := by
  obtain ⟨_, _, _, producerWidth, _, _, leftAccepted, rightAccepted, widthAccepted,
    leftMaximum, rightMaximum, _, _⟩ :=
    RangeDedupComparisonMeaning.acceptedLessThanDefinition opcode accepted
  have fields := decodedLessThanFields opcode decoded
  have widthEq := Noctium.Verification.ScalarParserAgreement.natField_naturalField_agree raw "bits"
    producerWidth width (by
      unfold Backend.Native.width at widthAccepted
      simp only [ScalarValidationMeaning.bind_ok] at widthAccepted
      rcases widthAccepted with ⟨found, fieldParsed, _, equal⟩
      have same : found = producerWidth := Except.ok.inj equal.2
      rw [← same]
      exact fieldParsed) fields.2.2
  have leftMeaning := argument_decoded_meaning meaning leftAccepted fields.1
  have rightMeaning := argument_decoded_meaning meaning rightAccepted fields.2.1
  constructor
  · exact Nat.lt_of_le_of_lt leftMeaning.bound (by simpa [widthEq] using leftMaximum)
  · exact Nat.lt_of_le_of_lt rightMeaning.bound (by simpa [widthEq] using rightMaximum)

/-- An accepted guarded public ledger input preserves both the scalar meaning
invariant and the native-definition typing invariant used by the comparison
trace proof. This is the guarded-input step needed before widening its loop
schema beyond unconditional transcript inputs. -/
theorem accepted_guarded_public_input_preserves
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {state next : Backend.Native.State} {raw : Json} {requirement : InputRequirement}
    {guardTerm : Backend.Native.Term}
    (meaning : StateMeaning hash inputs witness state)
    (definitions : NativeDefinitions state)
    (selected : expected.inputs[state.inputCount]? = some requirement)
    (nonforeignInput : requirement.ty.isForeign = false)
    (guarded : requirement.activityGuard = some guardTerm)
    (inputAgreement : witness requirement.identifier = inputs requirement.identifier)
    (opcode : Backend.Native.stringField raw "op" = .ok "public_input")
    (accepted : Backend.Native.validateInstruction expected state raw = .ok next) :
    StateMeaning hash inputs witness next ∧ NativeDefinitions next := by
  exact ⟨guarded_public_input_step_meaning meaning selected nonforeignInput guarded
      inputAgreement opcode accepted,
    guarded_public_input_nativeDefinitions_step definitions selected nonforeignInput guarded
      opcode accepted⟩

/-- Every accepted meaning step preserves source meaning, native definitions,
and the checked assertion prefix. -/
theorem acceptedMeaningStep_preserves
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {state next : Backend.Native.State} {raw : Json}
    (meaning : StateMeaning hash inputs witness state)
    (definitions : NativeDefinitions state)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (step : AcceptedMeaningStep hash witness raw)
    (accepted : Backend.Native.validateInstruction expected state raw = .ok next) :
    StateMeaning hash inputs witness next ∧ NativeDefinitions next ∧
      (CheckedAssertions hash inputs expected state.assertionCount →
        CheckedAssertions hash inputs expected next.assertionCount) := by
  have preservePrefix (count : next.assertionCount = state.assertionCount)
      (prior : CheckedAssertions hash inputs expected state.assertionCount) :
      CheckedAssertions hash inputs expected next.assertionCount := by
    rwa [count]
  cases step with
  | native nativeStep =>
    cases nativeStep with
    | publicInput opcode =>
      obtain ⟨requirement, selected⟩ := accepted_input_requirement_selected
        (visibility := .«public») (by simpa [inputOpcode] using opcode) accepted
      have member : requirement ∈ expected.inputs := List.mem_of_getElem? selected
      have nonforeignInput := inputSchema requirement member
      have agreement := inputAgreement requirement member
      have assertionCount := accepted_input_row_assertion_count_unchanged
        (visibility := .«public») selected nonforeignInput
        (by simpa [inputOpcode] using opcode) accepted
      cases guarded : requirement.activityGuard with
      | none =>
        exact ⟨public_input_step_meaning meaning selected nonforeignInput guarded agreement
            opcode accepted,
          input_nativeDefinitions_step (visibility := .«public») definitions selected nonforeignInput
            guarded (by simpa [inputOpcode] using opcode) accepted,
          preservePrefix assertionCount⟩
      | some guardTerm =>
        exact ⟨guarded_public_input_step_meaning meaning selected nonforeignInput guarded
            agreement opcode accepted,
          guarded_public_input_nativeDefinitions_step definitions selected nonforeignInput
            guarded (by simpa [inputOpcode] using opcode) accepted,
          preservePrefix assertionCount⟩
    | privateInput opcode =>
      obtain ⟨requirement, selected⟩ := accepted_input_requirement_selected
        (visibility := .«private») (by simpa [inputOpcode] using opcode) accepted
      have member : requirement ∈ expected.inputs := List.mem_of_getElem? selected
      have nonforeignInput := inputSchema requirement member
      have unguarded := accepted_private_input_unguarded selected
        (by simpa [inputOpcode] using opcode) accepted
      have agreement := inputAgreement requirement member
      exact ⟨private_input_step_meaning meaning selected nonforeignInput unguarded agreement
          opcode accepted,
        input_nativeDefinitions_step (visibility := .«private») definitions selected nonforeignInput
          unguarded (by simpa [inputOpcode] using opcode) accepted,
        preservePrefix (accepted_input_row_assertion_count_unchanged
          (visibility := .private) selected nonforeignInput
          (by simpa [inputOpcode] using opcode) accepted)⟩
    | arithmetic arithmeticStep =>
      cases arithmeticStep with
      | add _ _ _ opcode decoded holds =>
        obtain ⟨nextMeaning, nextDefinitions⟩ :=
          accepted_native_add_step_meaning meaning definitions opcode accepted decoded holds
        obtain ⟨_, _, _, _, _, _, _, _, defined⟩ :=
          accepted_add_components definitions opcode accepted
        exact ⟨nextMeaning, nextDefinitions, preservePrefix (defineResult_assertionCount defined)⟩
      | mul _ _ _ opcode decoded holds =>
        obtain ⟨nextMeaning, nextDefinitions⟩ :=
          accepted_native_mul_step_meaning meaning definitions opcode accepted decoded holds
        obtain ⟨_, _, _, _, _, _, _, _, defined⟩ :=
          accepted_mul_components definitions opcode accepted
        exact ⟨nextMeaning, nextDefinitions, preservePrefix (defineResult_assertionCount defined)⟩
      | neg _ _ opcode decoded holds =>
        obtain ⟨nextMeaning, nextDefinitions⟩ :=
          accepted_native_neg_step_meaning meaning definitions opcode accepted decoded holds
        obtain ⟨_, _, _, _, _, defined⟩ :=
          accepted_neg_components definitions opcode accepted
        exact ⟨nextMeaning, nextDefinitions, preservePrefix (defineResult_assertionCount defined)⟩
  | boolean opcode decoded holds =>
    unfold Backend.Native.validateInstruction at accepted
    simp only [ScalarValidationMeaning.bind_ok] at accepted
    rcases accepted with ⟨opcodeName, opcodeParsed, descriptor, descriptorParsed,
      registry, fieldsParsed, accepted⟩
    have opcodeEq : opcodeName = "constrain_to_boolean" :=
      Except.ok.inj (opcodeParsed.symm.trans opcode)
    subst opcodeName
    simp at accepted
    simp only [ScalarValidationMeaning.bind_ok] at accepted
    rcases accepted with ⟨text, textParsed, refined⟩
    have valueParsed := decodedBooleanField opcode decoded
    have bounded : text.startsWith "%" = true → (witness text).val ≤ 1 := by
      intro reference
      have valueEq := decodedReference textParsed valueParsed reference
      rw [valueEq] at holds
      change witness text = zero ∨ witness text = one at holds
      rcases holds with equal | equal
      · have valueBound : (witness text).val = 0 := by
          simpa [zero] using congrArg (fun value : Scalar => value.val) equal
        omega
      · have valueBound : (witness text).val = 1 := by
          simpa [one] using congrArg (fun value : Scalar => value.val) equal
        omega
    exact ⟨RangeDedupAssertMeaning.refineMeaning meaning bounded refined,
      refine_nativeDefinitions definitions refined,
      preservePrefix (refine_assertionCount refined)⟩
  | @bits value bitsWidth opcode decoded holds =>
    unfold Backend.Native.validateInstruction at accepted
    simp only [ScalarValidationMeaning.bind_ok] at accepted
    rcases accepted with ⟨opcodeName, opcodeParsed, descriptor, descriptorParsed,
      registry, fieldsParsed, accepted⟩
    have opcodeEq : opcodeName = "constrain_bits" :=
      Except.ok.inj (opcodeParsed.symm.trans opcode)
    subst opcodeName
    simp at accepted
    simp only [ScalarValidationMeaning.bind_ok] at accepted
    rcases accepted with ⟨text, textParsed, producerWidth, widthParsed, refined⟩
    have fields := decodedBitsFields opcode decoded
    have widthAgreement := ScalarParserAgreement.natField_naturalField_agree raw "bits"
      producerWidth bitsWidth (by
        unfold Backend.Native.width at widthParsed
        simp only [ScalarValidationMeaning.bind_ok] at widthParsed
        rcases widthParsed with ⟨found, fieldParsed, _, _, result⟩
        cases result
        exact fieldParsed) fields.2
    have bounded : text.startsWith "%" = true →
        (witness text).val ≤ 2 ^ producerWidth - 1 := by
      intro reference
      have valueEq := decodedReference textParsed fields.1 reference
      rw [valueEq] at holds
      have valueBound := NativeRelation.range_constraint_bound hash witness
        (.reference text) bitsWidth holds
      simpa [Operand.read, widthAgreement] using valueBound
    exact ⟨RangeDedupAssertMeaning.refineMeaning meaning bounded refined,
      refine_nativeDefinitions definitions refined,
      preservePrefix (refine_assertionCount refined)⟩
  | lessThan opcode decoded holds =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, defined⟩ :=
      RangeDedupComparisonMeaning.acceptedLessThanDefinition opcode accepted
    exact ⟨RangeDedupComparisonMeaning.lessThanStepMeaning meaning opcode decoded holds accepted,
      accepted_lessThan_nativeDefinitions definitions opcode accepted,
      preservePrefix (defineResult_assertionCount defined)⟩
  | assertion opcode decoded holds =>
    exact ⟨RangeDedupAssertMeaning.assertStepMeaning meaning opcode decoded holds accepted,
      accepted_assert_nativeDefinitions definitions opcode accepted,
      fun prior => (RangeDedupAssertMeaning.assertStep_preservesCheckedAssertions
        meaning prior opcode decoded holds accepted).2⟩
  | @copy source destination opcode decoded holds =>
    obtain ⟨sourceFact, sourceAccepted, sourceNative, defined⟩ :=
      accepted_copy_components definitions opcode accepted
    have typed := defineResult_nativeDefinitions definitions (by exact sourceNative) defined
    have fields := NativeRelationJson.decodeInstruction_copyOperandFields opcode decoded
    have sourceMeaning := argument_decoded_meaning meaning sourceAccepted fields.1
    have sourceDestinationEqual : source.read witness = witness destination := by
      exact holds
    have destinationMeaning : FactMeaning hash inputs witness
        {sourceFact with term := copyTerm sourceFact.term} (witness destination) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← sourceDestinationEqual]
        simpa using sourceMeaning.term
      · rw [← sourceDestinationEqual]
        exact sourceMeaning.bound
      · intro identifier exclusive asserted nonzero
        apply sourceMeaning.comparison identifier exclusive asserted
        change source.read witness ≠ zero
        rw [sourceDestinationEqual]
        exact nonzero
    have outputMeaning : ∀ identifier,
        Backend.Native.stringField raw "output" = .ok identifier →
        FactMeaning hash inputs witness
          {sourceFact with term := copyTerm sourceFact.term} (witness identifier) := by
      intro identifier parsed
      have same : identifier = destination := Except.ok.inj (parsed.symm.trans fields.2)
      subst identifier
      exact destinationMeaning
    exact ⟨defineResult_meaning meaning outputMeaning defined, typed,
      preservePrefix (defineResult_assertionCount defined)⟩
  | @constrainEq left right opcode decoded holds =>
    unfold Backend.Native.validateInstruction at accepted
    simp only [ScalarValidationMeaning.bind_ok] at accepted
    rcases accepted with ⟨opcodeName, opcodeParsed, descriptor, descriptorParsed,
      registry, fieldsParsed, accepted⟩
    have opcodeEq : opcodeName = "constrain_eq" :=
      Except.ok.inj (opcodeParsed.symm.trans opcode)
    subst opcodeName
    simp at accepted
    simp only [ScalarValidationMeaning.bind_ok] at accepted
    rcases accepted with ⟨leftText, leftTextParsed, rightText, rightTextParsed,
      leftFact, leftAccepted, rightFact, rightAccepted, _, transition⟩
    have leftArgument : Backend.Native.argument state raw "a" = .ok leftFact := by
      unfold Backend.Native.argument
      rw [leftTextParsed]
      exact leftAccepted
    have rightArgument : Backend.Native.argument state raw "b" = .ok rightFact := by
      unfold Backend.Native.argument
      rw [rightTextParsed]
      exact rightAccepted
    have leftNative := argument_native_of_state definitions leftArgument
    have rightNative := argument_native_of_state definitions rightArgument
    have fields := decodedConstrainEqOperands opcode decoded
    have leftMeaning := argument_decoded_meaning meaning leftArgument fields.1
    have rightMeaning := argument_decoded_meaning meaning rightArgument fields.2
    have readsEqual : left.read witness = right.read witness := holds
    have sameType : (leftFact.valueType == rightFact.valueType) = true := by
      rw [leftNative, rightNative]
      decide
    have nativeType : (leftFact.valueType == Backend.Native.NativeValueType.native) = true := by
      rw [leftNative]
      decide
    rw [sameType, nativeType] at transition
    simp [Backend.Native.ensure] at transition
    rcases transition with ⟨_, transition⟩
    simp only [ScalarValidationMeaning.bind_ok] at transition
    rcases transition with ⟨middle, leftRefined, transition⟩
    cases rightRefined : Backend.Native.refine middle rightText
        (min leftFact.maximum rightFact.maximum) with
    | error message =>
      simp [rightRefined, Except.map, Functor.map] at transition
    | ok afterRight =>
      simp [rightRefined, Except.map, Functor.map] at transition
      have finalStateEq := transition
      have definitionsEq : next.definitions = afterRight.definitions := by
        have projected := congrArg (fun value : Backend.Native.State => value.definitions) finalStateEq
        simpa using projected.symm
      have afterLeftMeaning : StateMeaning hash inputs witness middle := by
        have boundedLeft : leftText.startsWith "%" = true →
            (witness leftText).val ≤ min leftFact.maximum rightFact.maximum := by
          intro reference
          have leftReference := decodedReference leftTextParsed fields.1 reference
          have rightBound : (left.read witness).val ≤ rightFact.maximum := by
            calc
              (left.read witness).val = (right.read witness).val := by
                exact congrArg (fun value : Scalar => value.val) readsEqual
              _ ≤ rightFact.maximum := rightMeaning.bound
          have leftBound : (witness leftText).val ≤ leftFact.maximum := by
            simpa [leftReference, Operand.read] using leftMeaning.bound
          have rightBoundAtText : (witness leftText).val ≤ rightFact.maximum := by
            simpa [leftReference, Operand.read] using rightBound
          exact Nat.le_min.mpr ⟨leftBound, rightBoundAtText⟩
        exact RangeDedupAssertMeaning.refineMeaning meaning boundedLeft leftRefined
      have afterLeftDefinitions : NativeDefinitions middle :=
        refine_nativeDefinitions definitions leftRefined
      have afterRightMeaning : StateMeaning hash inputs witness afterRight := by
        have boundedRight : rightText.startsWith "%" = true →
            (witness rightText).val ≤ min leftFact.maximum rightFact.maximum := by
          intro reference
          have rightReference := decodedReference rightTextParsed fields.2 reference
          have leftBound : (right.read witness).val ≤ leftFact.maximum := by
            calc
              (right.read witness).val = (left.read witness).val := by
                exact congrArg (fun value : Scalar => value.val) readsEqual.symm
              _ ≤ leftFact.maximum := leftMeaning.bound
          have rightBound : (witness rightText).val ≤ rightFact.maximum := by
            simpa [rightReference, Operand.read] using rightMeaning.bound
          have leftBoundAtText : (witness rightText).val ≤ leftFact.maximum := by
            simpa [rightReference, Operand.read] using leftBound
          exact Nat.le_min.mpr ⟨leftBoundAtText, rightBound⟩
        exact RangeDedupAssertMeaning.refineMeaning afterLeftMeaning boundedRight rightRefined
      have afterRightDefinitions : NativeDefinitions afterRight :=
        refine_nativeDefinitions afterLeftDefinitions rightRefined
      have finalMeaning : StateMeaning hash inputs witness next := by
        intro identifier fact member
        have sameMember : (identifier, fact) ∈ afterRight.definitions := by
          simpa [definitionsEq] using member
        exact afterRightMeaning identifier fact sameMember
      have finalDefinitions : NativeDefinitions next := by
        intro identifier fact member
        have sameMember : (identifier, fact) ∈ afterRight.definitions := by
          simpa [definitionsEq] using member
        exact afterRightDefinitions identifier fact sameMember
      have countEq : next.assertionCount = afterRight.assertionCount := by
        simpa using (congrArg Backend.Native.State.assertionCount finalStateEq).symm
      exact ⟨finalMeaning, finalDefinitions, preservePrefix
        (countEq.trans ((refine_assertionCount rightRefined).trans
          (refine_assertionCount leftRefined)))⟩
  | @testEq left right output opcode decoded holds =>
    obtain ⟨leftFact, rightFact, fact, leftAccepted, rightAccepted,
      leftNative, rightNative, combined, defined⟩ :=
      accepted_testEq_components definitions opcode accepted
    have fields := decodedTestEqFields opcode decoded
    have leftMeaning := argument_decoded_meaning meaning leftAccepted fields.1
    have rightMeaning := argument_decoded_meaning meaning rightAccepted fields.2.1
    have holdsEquation : witness output =
        bit (decide (left.read witness = right.read witness)) := by
      simpa [Instruction.Holds] using holds
    have resultMeaning :
        interpret hash inputs (.binary "test_eq" leftFact.term rightFact.term) =
          some (witness output) := by
      simp [interpret, leftMeaning.term, rightMeaning.term, holdsEquation]
    have resultBound : (witness output).val ≤ 1 := by
      rw [holdsEquation]
      rcases bit_canonical (decide (left.read witness = right.read witness)) with zeroValue | oneValue
      · rw [zeroValue]
        omega
      · rw [oneValue]
        omega
    have factMeaning : FactMeaning hash inputs witness fact (witness output) :=
      combine_meaning combined resultMeaning resultBound
    have outputMeaning : ∀ identifier,
        Backend.Native.stringField raw "output" = .ok identifier →
        FactMeaning hash inputs witness fact (witness identifier) := by
      intro identifier parsed
      have same : identifier = output := Except.ok.inj (parsed.symm.trans fields.2.2)
      subst identifier
      exact factMeaning
    have meaningNext := defineResult_meaning meaning outputMeaning defined
    have factNative := combine_native combined
    have definitionsNext := defineResult_nativeDefinitions definitions factNative defined
    exact ⟨meaningNext, definitionsNext, preservePrefix (defineResult_assertionCount defined)⟩
  | @logicalNot value output opcode decoded holds =>
    obtain ⟨factInput, fact, valueAccepted, valueNative, booleanBound,
      combined, defined⟩ := accepted_not_components definitions opcode accepted
    have fields := decoded_not_argument opcode decoded
    have valueMeaning := argument_decoded_meaning meaning valueAccepted fields.1
    have booleanEvidence : value.read witness = zero ∨ value.read witness = one := by
      rcases holds.1 with isZero | isOne
      · exact Or.inl isZero
      · exact Or.inr isOne
    have resultMeaning :
        interpret hash inputs (.unary "not" factInput.term) = some (witness output) := by
      have termMeaning : interpret hash inputs factInput.term = some (value.read witness) := by
        simp only [valueMeaning.term]
      rw [interpret_not, termMeaning]
      cases booleanEvidence with
      | inl isZero => simp [isZero, holds.2, bit]
      | inr isOne => simp [isOne, holds.2, bit]
    have resultBound : (witness output).val ≤ 1 := by
      rw [holds.2]
      cases booleanEvidence with
      | inl isZero => simp [isZero, one]
      | inr isOne => simp [isOne, zero, one]
    have factMeaning : FactMeaning hash inputs witness fact (witness output) :=
      combine_meaning combined resultMeaning resultBound
    have meaningNext := defineResult_meaning meaning (by
      intro identifier parsed
      have same : identifier = output := Except.ok.inj (parsed.symm.trans fields.2)
      subst identifier
      exact factMeaning) defined
    have factNative := combine_native combined
    have definitionsNext := defineResult_nativeDefinitions definitions factNative defined
    exact ⟨meaningNext, definitionsNext, preservePrefix (defineResult_assertionCount defined)⟩
  | transientHash opcode decoded holds =>
    obtain ⟨nextMeaning, nextDefinitions⟩ :=
      accepted_hash_step_meaning meaning definitions opcode decoded holds accepted
    obtain ⟨_, _, _, _, _, defined⟩ := accepted_hash_definition opcode accepted
    exact ⟨nextMeaning, nextDefinitions, preservePrefix (defineResult_assertionCount defined)⟩
  | @nativeSelect condition yes no output opcode decoded holds =>
    obtain ⟨conditionFact, yesFact, noFact, fact, conditionAccepted,
      yesAccepted, noAccepted, _conditionNative, _yesNative, _noNative, _conditionBound,
      combined, defined⟩ := accepted_native_select_components definitions opcode accepted
    have fields := decoded_select_arguments opcode decoded
    have conditionMeaning := argument_decoded_meaning meaning conditionAccepted fields.1
    have yesMeaning := argument_decoded_meaning meaning yesAccepted fields.2.1
    have noMeaning := argument_decoded_meaning meaning noAccepted fields.2.2.1
    have conditionIsBoolean : condition.read witness = zero ∨ condition.read witness = one :=
      holds.1
    have selectedResultMeaning :
        interpret hash inputs (.select conditionFact.term yesFact.term noFact.term) =
          some (witness output) := by
      cases conditionIsBoolean with
      | inl isZero =>
        have isNotOne : condition.read witness ≠ one := by
          intro equal
          exact zero_ne_one (isZero.symm.trans equal)
        simp [interpret, conditionMeaning.term, yesMeaning.term, noMeaning.term,
          isNotOne, holds.2]
      | inr isOne =>
        simp [interpret, conditionMeaning.term, yesMeaning.term, noMeaning.term,
          isOne, holds.2]
    have conditionSupported :
        ∃ value, interpret hash inputs conditionFact.term = some value :=
      ⟨condition.read witness, conditionMeaning.term⟩
    have selectTermMeaning := ScalarTermMeaning.interpret_selectTerm hash inputs
      conditionFact.term yesFact.term noFact.term conditionSupported
    have resultMeaning :
        interpret hash inputs (Backend.Native.selectTerm conditionFact.term yesFact.term noFact.term) =
          some (witness output) := by
      exact selectTermMeaning.trans selectedResultMeaning
    have resultBound : (witness output).val ≤ max yesFact.maximum noFact.maximum := by
      rw [holds.2]
      split
      · exact Nat.le_trans yesMeaning.bound (Nat.le_max_left _ _)
      · exact Nat.le_trans noMeaning.bound (Nat.le_max_right _ _)
    have factMeaning : FactMeaning hash inputs witness fact (witness output) :=
      combine_meaning combined resultMeaning resultBound
    have meaningNext := defineResult_meaning meaning (by
      intro identifier parsed
      have same : identifier = output := Except.ok.inj (parsed.symm.trans fields.2.2.2)
      subst identifier
      exact factMeaning) defined
    have factNative := combine_native combined
    have definitionsNext := defineResult_nativeDefinitions definitions factNative defined
    exact ⟨meaningNext, definitionsNext, preservePrefix (defineResult_assertionCount defined)⟩
  | impact opcode _ =>
    rw [accepted_impact_state opcode accepted]
    exact ⟨meaning, definitions, id⟩
  | guardedImpact opcode _ _ =>
    rw [accepted_impact_state opcode accepted]
    exact ⟨meaning, definitions, id⟩
  | output opcode decoded =>
    have outputMeaning := accepted_output_meaning meaning accepted opcode decoded
    rw [outputMeaning.1]
    exact ⟨meaning, definitions, id⟩

def impactOpcodeRow (raw : Json) : Bool :=
  match Backend.Native.stringField raw "op" with
  | .ok opcode => opcode == "impact"
  | .error _ => false

def inputOpcodeRow (raw : Json) : Bool :=
  match Backend.Native.stringField raw "op" with
  | .ok opcode =>
    opcode == inputOpcode .«public» || opcode == inputOpcode .private
  | .error _ => false

/-- Count Impact opcodes in a producer prefix. This count is tied to the
accepted raw rows by `accepted_loop_groupCount_at_steps` below. -/
def impactOpcodeCount : List Json → Nat
  | [] => 0
  | raw :: rest => (if impactOpcodeRow raw then 1 else 0) + impactOpcodeCount rest

theorem impactOpcodeCount_append (left right : List Json) :
    impactOpcodeCount (left ++ right) = impactOpcodeCount left + impactOpcodeCount right := by
  induction left with
  | nil => simp [impactOpcodeCount]
  | cons raw rest ih =>
    simp [impactOpcodeCount, ih, Nat.add_assoc]

/-- Each row in the accepted mixed meaning class changes the Impact group
ordinal exactly when its producer opcode is `impact`. Public guarded reads
use the active source-bound input validator fact, and selects use the native
definition insertion fact. -/
theorem acceptedMeaningStep_groupCount_step
    {hash : Hash} {witness : Assignment} {expected : Backend.Native.Expected}
    {state next : Backend.Native.State} {raw : Json}
    (definitions : NativeDefinitions state)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (step : AcceptedMeaningStep hash witness raw)
    (accepted : Backend.Native.validateInstruction expected state raw = .ok next) :
    next.groupCount = state.groupCount + (if impactOpcodeRow raw then 1 else 0) := by
  cases step with
  | native nativeStep =>
    cases nativeStep with
    | publicInput opcode =>
      obtain ⟨requirement, selected⟩ := accepted_input_requirement_selected
        (visibility := .«public») (by simpa [inputOpcode] using opcode) accepted
      have member : requirement ∈ expected.inputs := List.mem_of_getElem? selected
      have nonforeign := inputSchema requirement member
      cases guarded : requirement.activityGuard with
      | none =>
        rw [accepted_input_groupCount (visibility := .«public») selected nonforeign guarded
          (by simpa [inputOpcode] using opcode) accepted]
        simp [impactOpcodeRow, opcode]
      | some guardTerm =>
        rw [accepted_guarded_public_input_groupCount selected nonforeign guarded
          (by simpa [inputOpcode] using opcode) accepted]
        simp [impactOpcodeRow, opcode]
    | privateInput opcode =>
      obtain ⟨requirement, selected⟩ := accepted_input_requirement_selected
        (visibility := .private) (by simpa [inputOpcode] using opcode) accepted
      have member : requirement ∈ expected.inputs := List.mem_of_getElem? selected
      have nonforeign := inputSchema requirement member
      have unguarded := accepted_private_input_unguarded selected
        (by simpa [inputOpcode] using opcode) accepted
      rw [accepted_input_groupCount (visibility := .private) selected nonforeign unguarded
        (by simpa [inputOpcode] using opcode) accepted]
      simp [impactOpcodeRow, opcode]
    | arithmetic arithmeticStep =>
      cases arithmeticStep with
      | add _ _ _ opcode _ _ =>
        rw [(accepted_add_counters definitions opcode accepted).1]
        simp [impactOpcodeRow, opcode]
      | mul _ _ _ opcode _ _ =>
        rw [(accepted_mul_counters definitions opcode accepted).1]
        simp [impactOpcodeRow, opcode]
      | neg _ _ opcode _ _ =>
        rw [(accepted_neg_counters definitions opcode accepted).1]
        simp [impactOpcodeRow, opcode]
  | @boolean _ opcode _ _ =>
    rw [(accepted_constrainBoolean_counters opcode accepted).1]
    simp [impactOpcodeRow, opcode]
  | @bits _ _ opcode _ _ =>
    rw [(accepted_constrainBits_counters opcode accepted).1]
    simp [impactOpcodeRow, opcode]
  | @lessThan _ _ _ _ opcode _ _ =>
    rw [(accepted_lessThan_counters opcode accepted).1]
    simp [impactOpcodeRow, opcode]
  | @assertion _ opcode _ _ =>
    rw [(accepted_assert_counters opcode accepted).1]
    simp [impactOpcodeRow, opcode]
  | @constrainEq _ _ opcode _ _ =>
    rw [(accepted_constrainEq_counters definitions opcode accepted).1]
    simp [impactOpcodeRow, opcode]
  | @testEq _ _ _ opcode _ _ =>
    rw [(accepted_testEq_counters definitions opcode accepted).1]
    simp [impactOpcodeRow, opcode]
  | @logicalNot _ _ opcode _ _ =>
    obtain ⟨_, _, _, _, _, _, defined⟩ :=
      accepted_not_components definitions opcode accepted
    rw [defineResult_groupCount defined]
    simp [impactOpcodeRow, opcode]
  | transientHash opcode _ _ =>
    obtain ⟨_, _, _, _, _, defined⟩ := accepted_hash_definition opcode accepted
    rw [defineResult_groupCount defined]
    simp [impactOpcodeRow, opcode]
  | @nativeSelect _ _ _ _ opcode _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, defined⟩ :=
      accepted_native_select_components definitions opcode accepted
    rw [defineResult_groupCount defined]
    simp [impactOpcodeRow, opcode]
  | @copy _ _ opcode _ _ =>
    rw [accepted_copy_groupCount definitions opcode accepted]
    simp [impactOpcodeRow, opcode]
  | @impact _ _ opcode _ =>
    rw [accepted_impact_state opcode accepted]
    simp [impactOpcodeRow, opcode]
  | @guardedImpact _ _ opcode _ _ =>
    rw [accepted_impact_state opcode accepted]
    simp [impactOpcodeRow, opcode]
  | @output _ opcode _ =>
    rw [(accepted_output_counters opcode accepted).1]
    simp [impactOpcodeRow, opcode]

/-- Each row in the accepted mixed meaning class advances the live native
input cursor exactly when the producer dispatches a public or private input. -/
theorem acceptedMeaningStep_inputCount_step
    {hash : Hash} {witness : Assignment} {expected : Backend.Native.Expected}
    {state next : Backend.Native.State} {raw : Json}
    (definitions : NativeDefinitions state)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (step : AcceptedMeaningStep hash witness raw)
    (accepted : Backend.Native.validateInstruction expected state raw = .ok next) :
    next.inputCount = state.inputCount + (if inputOpcodeRow raw then 1 else 0) := by
  cases step with
  | native nativeStep =>
    cases nativeStep with
    | publicInput opcode =>
      obtain ⟨_, _, inputCount⟩ := accepted_input_row_step
        (visibility := .«public») inputSchema
        (by simpa [inputOpcode] using opcode) accepted
      rw [inputCount]
      simp [inputOpcodeRow, inputOpcode, opcode]
    | privateInput opcode =>
      obtain ⟨_, _, inputCount⟩ := accepted_input_row_step
        (visibility := .private) inputSchema
        (by simpa [inputOpcode] using opcode) accepted
      rw [inputCount]
      simp [inputOpcodeRow, inputOpcode, opcode]
    | arithmetic arithmeticStep =>
      cases arithmeticStep with
      | add _ _ _ opcode _ _ =>
        rw [(accepted_add_counters definitions opcode accepted).2]
        simp [inputOpcodeRow, opcode, inputOpcode]
      | mul _ _ _ opcode _ _ =>
        rw [(accepted_mul_counters definitions opcode accepted).2]
        simp [inputOpcodeRow, opcode, inputOpcode]
      | neg _ _ opcode _ _ =>
        rw [(accepted_neg_counters definitions opcode accepted).2]
        simp [inputOpcodeRow, opcode, inputOpcode]
  | @boolean _ opcode _ _ =>
    rw [(accepted_constrainBoolean_counters opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @bits _ _ opcode _ _ =>
    rw [(accepted_constrainBits_counters opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @lessThan _ _ _ _ opcode _ _ =>
    rw [(accepted_lessThan_counters opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @assertion _ opcode _ _ =>
    rw [(accepted_assert_counters opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @constrainEq _ _ opcode _ _ =>
    rw [(accepted_constrainEq_counters definitions opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @testEq _ _ _ opcode _ _ =>
    rw [(accepted_testEq_counters definitions opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @logicalNot _ _ opcode _ _ =>
    obtain ⟨_, _, _, _, _, _, defined⟩ :=
      accepted_not_components definitions opcode accepted
    rw [(defineResult_counters defined).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | transientHash opcode _ _ =>
    obtain ⟨_, _, _, _, _, defined⟩ := accepted_hash_definition opcode accepted
    rw [(defineResult_counters defined).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @nativeSelect _ _ _ _ opcode _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, defined⟩ :=
      accepted_native_select_components definitions opcode accepted
    rw [(defineResult_counters defined).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @copy _ _ opcode _ _ =>
    rw [(accepted_copy_counters definitions opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @impact _ _ opcode _ =>
    rw [accepted_impact_inputCount opcode accepted]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @guardedImpact _ _ opcode _ _ =>
    rw [accepted_impact_inputCount opcode accepted]
    simp [inputOpcodeRow, opcode, inputOpcode]
  | @output _ opcode _ =>
    rw [(accepted_output_counters opcode accepted).2]
    simp [inputOpcodeRow, opcode, inputOpcode]

/-- The active producer fold's group cursor equals its incoming ordinal plus
the number of accepted Impact rows in the prefix. -/
theorem accepted_loop_groupCount_at_steps
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {items : List (Json × Nat)} {initial final : Backend.Native.State}
    (initialMeaning : StateMeaning hash inputs witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (steps : ∀ item ∈ items, AcceptedMeaningStep hash witness item.1)
    (accepted : Backend.Native.validateInstructionLoop expected items initial = .ok final) :
    final.groupCount = initial.groupCount + impactOpcodeCount (items.map Prod.fst) := by
  induction items generalizing initial final with
  | nil =>
    have initialEq : initial = final := by injection accepted
    subst final
    simp [impactOpcodeCount]
  | cons head tail ih =>
    rw [Backend.Native.validateInstructionLoop, List.forIn_cons] at accepted
    cases checked : Backend.Native.validateInstruction expected initial head.1 with
    | error message => simp [checked, Bind.bind, Except.bind] at accepted
    | ok next =>
      simp only [checked, bind_pure_comp] at accepted
      have countStep := acceptedMeaningStep_groupCount_step initialDefinitions inputSchema
        (steps head (by simp)) checked
      have after := acceptedMeaningStep_preserves initialMeaning initialDefinitions
        inputSchema inputAgreement (steps head (by simp)) checked
      have tailCount := ih after.1 after.2.1
        (fun item member => steps item (List.mem_cons_of_mem _ member)) accepted
      rw [tailCount, countStep]
      simp [impactOpcodeCount]
      omega

/-- Thread producer meaning through the actual accepted instruction trace.
The established scalar assertions at the initial cursor extend to the final
cursor, while every row retains its before and after meaning. -/
theorem accepted_loop_meaning_assertions_at_steps
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {items : List (Json × Nat)} {initial final : Backend.Native.State}
    (initialMeaning : StateMeaning hash inputs witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (steps : ∀ item ∈ items, AcceptedMeaningStep hash witness item.1)
    (accepted : Backend.Native.validateInstructionLoop expected items initial = .ok final) :
    StateMeaning hash inputs witness final ∧ NativeDefinitions final ∧
      (CheckedAssertions hash inputs expected initial.assertionCount →
        CheckedAssertions hash inputs expected final.assertionCount) ∧
      ∀ raw index, (raw, index) ∈ items →
        ∃ state next, StateMeaning hash inputs witness state ∧ NativeDefinitions state ∧
          Backend.Native.validateInstruction expected state raw = .ok next ∧
          StateMeaning hash inputs witness next ∧ NativeDefinitions next := by
  induction items generalizing initial final with
  | nil =>
    have initialEq : initial = final := by injection accepted
    subst final
    exact ⟨initialMeaning, initialDefinitions, id, by simp⟩
  | cons head tail ih =>
    rw [Backend.Native.validateInstructionLoop, List.forIn_cons] at accepted
    cases checked : Backend.Native.validateInstruction expected initial head.1 with
    | error message => simp [checked, Bind.bind, Except.bind] at accepted
    | ok next =>
      simp only [checked, bind_pure_comp] at accepted
      have after := acceptedMeaningStep_preserves initialMeaning initialDefinitions
        inputSchema inputAgreement (steps head (by simp)) checked
      obtain ⟨finalMeaning, finalDefinitions, tailAssertions, tailVisits⟩ :=
        ih after.1 after.2.1
          (fun item member => steps item (List.mem_cons_of_mem _ member)) accepted
      refine ⟨finalMeaning, finalDefinitions, tailAssertions ∘ after.2.2, ?_⟩
      intro raw index member
      have headOrTail : (raw, index) = head ∨ (raw, index) ∈ tail := by
        simpa only [List.mem_cons] using member
      rcases headOrTail with headMember | tailMember
      · have rawEq : raw = head.1 := congrArg Prod.fst headMember
        have indexEq : index = head.2 := congrArg Prod.snd headMember
        subst raw
        subst index
        exact ⟨initial, next, initialMeaning, initialDefinitions, checked,
          after.1, after.2.1⟩
      · exact tailVisits raw index tailMember

/-- Thread producer meaning through any accepted indexed trace in the declared
step class and retain the invariant at every instruction pre-state. This lets
separate comparisons use their actual checked prefix definitions even when
other supported instructions occur between them. -/
theorem accepted_loop_meaning_at_steps
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {items : List (Json × Nat)} {initial final : Backend.Native.State}
    (initialMeaning : StateMeaning hash inputs witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (steps : ∀ item ∈ items, AcceptedMeaningStep hash witness item.1)
    (accepted : Backend.Native.validateInstructionLoop expected items initial = .ok final) :
    StateMeaning hash inputs witness final ∧ NativeDefinitions final ∧
      ∀ raw index, (raw, index) ∈ items →
        ∃ state next, StateMeaning hash inputs witness state ∧ NativeDefinitions state ∧
          Backend.Native.validateInstruction expected state raw = .ok next ∧
          StateMeaning hash inputs witness next ∧ NativeDefinitions next := by
  obtain ⟨meaning, definitions, _, visits⟩ := accepted_loop_meaning_assertions_at_steps
    initialMeaning initialDefinitions inputSchema inputAgreement steps accepted
  exact ⟨meaning, definitions, visits⟩

/-- The completed validator has consumed the entire assertion schedule.
For a satisfying trace, every scheduled term evaluates to true under the
source inputs whenever the incoming assertion prefix has already been proved. -/
theorem accepted_driver_assertion_schedule
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {program : Json} {instructions rawInputs : Array Json}
    {seed final : Backend.Native.State}
    (driver : NativeValidationDriverFacts expected program instructions rawInputs seed final)
    (initialMeaning : StateMeaning hash inputs witness seed)
    (initialDefinitions : NativeDefinitions seed)
    (inputSchema : ∀ requirement ∈ expected.inputs, requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (steps : ∀ item ∈ instructions.toList.zipIdx, AcceptedMeaningStep hash witness item.1)
    (initialAssertions : CheckedAssertions hash inputs expected seed.assertionCount) :
    ∀ term ∈ expected.assertions, interpret hash inputs term = some one := by
  obtain ⟨_, _, preserveAssertions, _⟩ := accepted_loop_meaning_assertions_at_steps
    initialMeaning initialDefinitions inputSchema inputAgreement steps driver.instructionTrace
  have checked := preserveAssertions initialAssertions
  simpa only [driver.assertionCount, CheckedAssertions, List.take_length] using checked

/-- Add scalar projection facts at every position of the actual indexed
producer fold, reusing meaning and Native typing for all existing steps. -/
theorem accepted_loop_projection_at_steps
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {items : List (Json × Nat)} {initial final : Backend.Native.State}
    (initialMeaning : StateMeaning hash inputs witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs, requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (steps : ∀ item ∈ items, AcceptedMeaningStep hash witness item.1)
    (accepted : Backend.Native.validateInstructionLoop expected items initial = .ok final) :
    StateScalarProjection hash inputs witness final ∧
      ∀ raw index, (raw, index) ∈ items →
        ∃ state next, StateScalarProjection hash inputs witness state ∧
          Backend.Native.validateInstruction expected state raw = .ok next ∧
          StateScalarProjection hash inputs witness next := by
  obtain ⟨finalMeaning, finalDefinitions, visits⟩ := accepted_loop_meaning_at_steps
    initialMeaning initialDefinitions inputSchema inputAgreement steps accepted
  have finalProjection := stateScalarProjection_of_meaning_and_nativeDefinitions
    finalMeaning finalDefinitions
  refine ⟨finalProjection, ?_⟩
  intro raw index member
  obtain ⟨state, next, beforeMeaning, beforeDefinitions, checked, afterMeaning,
    afterDefinitions⟩ := visits raw index member
  have beforeProjection := stateScalarProjection_of_meaning_and_nativeDefinitions
    beforeMeaning beforeDefinitions
  have afterProjection := stateScalarProjection_of_meaning_and_nativeDefinitions
    afterMeaning afterDefinitions
  cases step : steps (raw, index) member with
  | lessThan opcode decoded holds =>
    exact ⟨state, next, beforeProjection, checked,
      accepted_lessThan_projection_step beforeProjection opcode checked decoded holds⟩
  | testEq opcode decoded holds =>
    have leftSupported : ∀ {fact}, Backend.Native.argument state raw "a" = .ok fact →
        FactScalarType fact.valueType := by
      intro fact argumentAccepted
      have native := argument_native_of_state beforeDefinitions argumentAccepted
      rw [native]
      exact .native
    exact ⟨state, next, beforeProjection, checked,
      accepted_testEq_projection_step beforeProjection leftSupported opcode checked decoded holds⟩
  | _ => exact ⟨state, next, beforeProjection, checked, afterProjection⟩

private theorem foldObservation_copyJson (source destination : String) :
    Noctium.Verification.RangeDedupWholeTrace.foldObservation
        (comparisonCopyJson source destination) =
      [.comparisonOutput destination] := by
  have noKey : comparison? (comparisonCopyJson source destination) = none := rfl
  rw [Noctium.Verification.RangeDedupWholeTrace.foldObservation, noKey,
    comparisonCopyJson_decodes]

/-- Compose the exact whole-array pass with accepted producer meaning for
arbitrary traces in `AcceptedMeaningStep`, including any number of comparisons
interleaved with inputs, arithmetic, assertions, and outputs. The existing
all-witness fold theorem still requires `ComparisonBitChecks`; this result also
returns scalar projections before and after every accepted equality or order
comparison, plus producer-derived bounds at each comparison for the chosen
assignment. -/
theorem acceptedArrayWholeFold
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {source : Array Json} {original : List Instruction}
    {initial final : Backend.Native.State}
    (initialMeaning : StateMeaning hash inputs witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (steps : ∀ item ∈ source.toList.zipIdx, AcceptedMeaningStep hash witness item.1)
    (decoded : source.toList.mapM decodeInstruction = .ok original)
    (ranges : ComparisonBitChecks original)
    (accepted : Backend.Native.validateInstructionLoop expected source.toList.zipIdx
      initial = .ok final) :
    ∃ optimized,
      (reuseComparisons source).toList.mapM decodeInstruction = .ok optimized ∧
      optimized.filter stableOutsideComparisons = original.filter stableOutsideComparisons ∧
      (∀ candidateHash candidateWitness,
        (∀ instruction ∈ optimized, Instruction.Holds candidateHash candidateWitness instruction) ↔
        (∀ instruction ∈ original, Instruction.Holds candidateHash candidateWitness instruction)) ∧
      (reuseComparisons source).toList.flatMap
          Noctium.Verification.RangeDedupWholeTrace.foldObservation =
        source.toList.flatMap Noctium.Verification.RangeDedupWholeTrace.foldObservation ∧
      StateMeaning hash inputs witness final ∧ NativeDefinitions final ∧
      (StateScalarProjection hash inputs witness final ∧
        (∀ raw index, (raw, index) ∈ source.toList.zipIdx →
          ∃ state next, StateScalarProjection hash inputs witness state ∧
            Backend.Native.validateInstruction expected state raw = .ok next ∧
            StateScalarProjection hash inputs witness next)) ∧
      (∀ raw index, (raw, index) ∈ source.toList.zipIdx →
        ∀ left right width output,
          Backend.Native.stringField raw "op" = .ok "less_than" →
          NativeRelationJson.decodeInstruction raw =
            .ok (.lessThan left right width output) →
          (left.read witness).val < 2 ^ width ∧ (right.read witness).val < 2 ^ width) ∧
      (∀ raw index, (raw, index) ∈ source.toList.zipIdx →
        ∀ values, Backend.Native.stringField raw "op" = .ok "output" →
          NativeRelationJson.decodeInstruction raw = .ok (.output values) →
          expected.returns.map (interpret hash inputs) =
            (values.map (·.read witness)).map some) := by
  obtain ⟨optimized, optimizedDecoded, stable, equivalent⟩ :=
    reuseComparisons_preserves_decoded source original decoded ranges
  have observations := Backend.RangeDedup.reuseComparisons_preserves_observations
    source Noctium.Verification.RangeDedupWholeTrace.foldObservation (by
      intro earlier earlierMember later laterMember key first output earlierKey laterKey
      rw [foldObservation_copyJson first output]
      simp [Noctium.Verification.RangeDedupWholeTrace.foldObservation, laterKey])
  have projected := accepted_loop_projection_at_steps initialMeaning
    initialDefinitions inputSchema inputAgreement steps accepted
  obtain ⟨finalMeaning, finalDefinitions, visits⟩ := accepted_loop_meaning_at_steps
    initialMeaning initialDefinitions inputSchema inputAgreement steps accepted
  refine ⟨optimized, optimizedDecoded, stable, equivalent, observations,
    finalMeaning, finalDefinitions, projected, ?_, ?_⟩
  · intro raw index member left right width output opcode decodedComparison
    obtain ⟨state, next, before, _, checked, _, _⟩ := visits raw index member
    exact accepted_lessThan_witnessBounds before opcode decodedComparison checked
  · intro raw index member values opcode decodedOutput
    obtain ⟨state, next, before, _, checked, _, _⟩ := visits raw index member
    exact (accepted_output_meaning before checked opcode decodedOutput).2

private theorem acceptedLoopCut {expected : Backend.Native.Expected}
    {prelude rest : List (Json × Nat)} {item : Json × Nat}
    {initial final : Backend.Native.State}
    (accepted : Backend.Native.validateInstructionLoop expected (prelude ++ item :: rest)
      initial = .ok final) :
    ∃ before after,
      Backend.Native.validateInstructionLoop expected prelude initial = .ok before ∧
      Backend.Native.validateInstruction expected before item.1 = .ok after := by
  induction prelude generalizing initial with
  | nil =>
    rw [List.nil_append, Backend.Native.validateInstructionLoop, List.forIn_cons] at accepted
    cases checked : Backend.Native.validateInstruction expected initial item.1 with
    | error message => simp [checked, Bind.bind, Except.bind] at accepted
    | ok after => exact ⟨initial, after, rfl, checked⟩
  | cons head tail ih =>
    rw [List.cons_append, Backend.Native.validateInstructionLoop, List.forIn_cons] at accepted
    cases checked : Backend.Native.validateInstruction expected initial head.1 with
    | error message => simp [checked, Bind.bind, Except.bind] at accepted
    | ok next =>
      simp only [checked, bind_pure_comp] at accepted
      obtain ⟨before, after, prefixChecked, itemChecked⟩ := ih accepted
      refine ⟨before, after, ?_, itemChecked⟩
      rw [Backend.Native.validateInstructionLoop, List.forIn_cons]
      simp only [checked, bind_pure_comp]
      exact prefixChecked

/-- Tie the meaning at the end of a proved prefix to the next row of the
actual accepted producer trace. No relation premise is needed for that row
or the remaining suffix. -/
theorem accepted_prefix_meaning
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {source : Array Json} {initial final : Backend.Native.State}
    {prelude rest : List Json} {raw : Json}
    (initialMeaning : StateMeaning hash inputs witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs, requirement.ty.isForeign = false)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (steps : ∀ item ∈ prelude.zipIdx, AcceptedMeaningStep hash witness item.1)
    (accepted : Backend.Native.validateInstructionLoop expected source.toList.zipIdx
      initial = .ok final)
    (split : source.toList = prelude ++ raw :: rest) :
    ∃ before after,
      Backend.Native.validateInstructionLoop expected prelude.zipIdx initial = .ok before ∧
      Backend.Native.validateInstruction expected before raw = .ok after ∧
      StateMeaning hash inputs witness before ∧ NativeDefinitions before := by
  rw [split, List.zipIdx_append, List.zipIdx_cons] at accepted
  obtain ⟨before, after, checkedPrefix, checkedRow⟩ := acceptedLoopCut accepted
  have ⟨meaning, definitions, _⟩ := accepted_loop_meaning_at_steps initialMeaning
    initialDefinitions inputSchema inputAgreement steps checkedPrefix
  exact ⟨before, after, checkedPrefix, checkedRow, meaning, definitions⟩

/-- An instruction is in the producer meaning proof's supported step class
when its decoded relation supplies the corresponding step premise. -/
def SupportsMeaning (raw : Json) : Prop :=
  ∀ hash witness,
    (∀ instruction, decodeInstruction raw = .ok instruction →
      Instruction.Holds hash witness instruction) →
    AcceptedMeaningStep hash witness raw

/-- An accepted private input row has the producer-selected, unguarded native
input shape and supplies the corresponding meaning-step classification. The
input opcode itself is not decoded as a ZKIR relation, so this case uses the
producer's input selector and descriptor checks instead of claiming a relation
meaning for the input row. -/
theorem acceptedPrivateInputSupportsMeaning
    {hash : Hash} {witness : Assignment} {expected : Backend.Native.Expected}
    {items : List (Json × Nat)} {initial final : Backend.Native.State}
    {raw : Json} {index : Nat}
    (accepted : Backend.Native.validateInstructionLoop expected items initial = .ok final)
    (member : (raw, index) ∈ items)
    (opcode : Backend.Native.stringField raw "op" = .ok "private_input")
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false ∧ requirement.activityGuard = none) :
    ∃ state next requirement,
      Backend.Native.validateInstruction expected state raw = .ok next ∧
      expected.inputs[state.inputCount]? = some requirement ∧
      requirement.ty.isForeign = false ∧ requirement.activityGuard = none ∧
      SupportsMeaning raw := by
  have _ := hash
  have _ := witness
  obtain ⟨state, next, checked⟩ :=
    RangeDedupProducer.validateInstructionLoop_step accepted member
  obtain ⟨requirement, selected⟩ := accepted_input_requirement_selected
    (visibility := .«private») (by simpa [inputOpcode] using opcode) checked
  have unguarded := accepted_private_input_unguarded selected opcode checked
  have inputMember : requirement ∈ expected.inputs := List.mem_of_getElem? selected
  have ⟨nonforeign, _⟩ := inputSchema requirement inputMember
  exact ⟨state, next, requirement, checked, selected, nonforeign, unguarded,
    fun _hash _witness _holds => .native (.privateInput opcode)⟩

/-- An accepted public input row selects one concrete nonforeign requirement
from the producer's live input slot and supplies its meaning-step
classification. Public rows can be guarded, so this theorem does not impose
the private-input unguardedness rule. -/
theorem acceptedPublicInputSupportsMeaning
    {hash : Hash} {witness : Assignment} {expected : Backend.Native.Expected}
    {items : List (Json × Nat)} {initial final : Backend.Native.State}
    {raw : Json} {index : Nat}
    (accepted : Backend.Native.validateInstructionLoop expected items initial = .ok final)
    (member : (raw, index) ∈ items)
    (opcode : Backend.Native.stringField raw "op" = .ok "public_input")
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false) :
    ∃ state next requirement,
      Backend.Native.validateInstruction expected state raw = .ok next ∧
      expected.inputs[state.inputCount]? = some requirement ∧
      requirement.ty.isForeign = false ∧ SupportsMeaning raw := by
  have _ := hash
  have _ := witness
  obtain ⟨state, next, checked⟩ :=
    RangeDedupProducer.validateInstructionLoop_step accepted member
  obtain ⟨requirement, selected⟩ := accepted_input_requirement_selected
    (visibility := .«public») (by simpa [inputOpcode] using opcode) checked
  have inputMember : requirement ∈ expected.inputs := List.mem_of_getElem? selected
  have nonforeign := inputSchema requirement inputMember
  exact ⟨state, next, requirement, checked, selected, nonforeign,
    fun _hash _witness _holds => .native (.publicInput opcode)⟩

/-- The existing strict scalar decoder trace directly supplies meaning-step
support for its admitted opcode fragment. This covers inputs, native arithmetic,
bit and comparison checks, assertions, equality variants, Impact, and Output. -/
theorem nativeDefinitionStep_supportsMeaning {raw : Json} {instruction : Instruction}
    (step : NativeDefinitionStep raw instruction) : SupportsMeaning raw := by
  intro hash witness holds
  cases step with
  | mk supported decoded =>
    cases supported with
    | publicInput _ opcode => exact .native (.publicInput opcode)
    | privateInput _ opcode => exact .native (.privateInput opcode)
    | add a b output opcode =>
      exact .native (.arithmetic (.add a b output opcode decoded (holds _ decoded)))
    | mul a b output opcode =>
      exact .native (.arithmetic (.mul a b output opcode decoded (holds _ decoded)))
    | neg a output opcode =>
      exact .native (.arithmetic (.neg a output opcode decoded (holds _ decoded)))
    | bits value width opcode => exact .bits opcode decoded (holds _ decoded)
    | boolean value opcode => exact .boolean opcode decoded (holds _ decoded)
    | lessThan a b width output opcode =>
      exact .lessThan opcode decoded (holds _ decoded)
    | assertion condition opcode => exact .assertion opcode decoded (holds _ decoded)
    | testEq a b output opcode => exact .testEq opcode decoded (holds _ decoded)
    | hash values output opcode => exact .transientHash opcode decoded (holds _ decoded)
    | not value output opcode => exact .logicalNot opcode decoded (holds _ decoded)
    | select condition yes no output opcode => exact .nativeSelect opcode decoded (holds _ decoded)
    | copy source destination opcode => exact .copy opcode decoded (holds _ decoded)
    | impact guard inputs opcode => exact .impact opcode decoded
    | output values opcode => exact .output opcode decoded
    | constrainEq a b opcode => exact .constrainEq opcode decoded (holds _ decoded)

/-- Across the accepted strict scalar decoder trace, the source observation
prefix grows by each decoded Impact payload in order. The initial producer
typing invariant and unguarded input schema enable the exact cursor proof. -/
theorem acceptedProfileOrderedImpactPayloads
    {hash : Hash} {inputs witness : Assignment} {expected : Backend.Native.Expected}
    {items : List (Json × Nat)} {instructions : List Instruction}
    {initial final : Backend.Native.State}
    (trace : NativeDefinitionTrace items instructions)
    (initialMeaning : StateMeaning hash inputs witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs, requirement.ty.isForeign = false)
    (inputGuards : ∀ requirement ∈ expected.inputs, requirement.activityGuard = none)
    (inputAgreement : ∀ requirement ∈ expected.inputs,
      witness requirement.identifier = inputs requirement.identifier)
    (holds : ∀ instruction ∈ instructions, Instruction.Holds hash witness instruction)
    (accepted : Backend.Native.validateInstructionLoop expected items initial = .ok final) :
    expectedImpactPayloadsFrom hash inputs expected initial.groupCount
      (impactOpcodeCount (items.map Prod.fst)) =
        some ((Program.mk instructions 0 false).groups witness) := by
  induction trace generalizing initial final with
  | nil =>
    have same : initial = final := by injection accepted
    subst final
    simp [expectedImpactPayloadsFrom, impactOpcodeCount, Program.groups]
  | @cons raw index instruction rest restInstructions row tail ih =>
    rw [Backend.Native.validateInstructionLoop, List.forIn_cons] at accepted
    cases checked : Backend.Native.validateInstruction expected initial raw with
    | error message => simp [checked, Bind.bind, Except.bind] at accepted
    | ok next =>
      simp only [checked, bind_pure_comp] at accepted
      have step := nativeDefinitionStep_supportsMeaning row hash witness (by
        intro decodedInstruction decoded
        have same := Except.ok.inj (decoded.symm.trans row.decoded)
        subst decodedInstruction
        exact holds instruction (by simp))
      have ⟨nextMeaning, nextDefinitions, _⟩ :=
        acceptedMeaningStep_preserves initialMeaning initialDefinitions inputSchema
          inputAgreement step checked
      have count := accepted_supportedScalarOpcode_groupCount_step
        initialDefinitions inputSchema inputGuards row.supported checked
      cases instruction with
      | impact guard values =>
        have opcode : Backend.Native.stringField raw "op" = .ok "impact" := by
          cases row.supported
          assumption
        have decodedFields := decodedImpactFields opcode row.decoded
        obtain ⟨guardTerm, group, observation, selectedGuard, selectedGroup,
          nextShape, observedSource, observedRow, _⟩ :=
          accepted_impact_observation initialMeaning checked opcode
            decodedFields.1 decodedFields.2
        have nextOrdinal : next.groupCount = initial.groupCount + 1 :=
          congrArg Backend.Native.State.groupCount nextShape
        have sourceHead : expectedImpactObservationAt hash inputs expected
            initial.groupCount = some observation := by
          change (sourceImpactGuard expected initial).bind
            (fun sourceGuard => (expected.groups[initial.groupCount]?).bind
              (fun sourceGroup => sourceObservation hash inputs sourceGuard sourceGroup)) = _
          simp only [selectedGuard, selectedGroup, Option.bind]
          exact observedSource
        have rowPayload := observed_payload_is_masked observedRow
        have countShape :
            impactOpcodeCount (((raw, index) :: rest).map Prod.fst) =
              impactOpcodeCount (rest.map Prod.fst) + 1 := by
          simp [impactOpcodeCount, impactOpcodeRow, opcode, Nat.add_comm]
        have tailResult := ih nextMeaning nextDefinitions
          (fun instruction member => holds instruction (List.mem_cons_of_mem _ member)) accepted
        rw [nextOrdinal] at tailResult
        rw [countShape]
        simp only [expectedImpactPayloadsFrom, sourceHead, tailResult,
          Bind.bind, Option.bind, Pure.pure]
        simp only [Program.groups, List.filterMap_cons]
        rw [← rowPayload]
        simp only [List.length_map]
      | _ =>
        have same : next.groupCount = initial.groupCount := by
          simpa [impactGroupIncrement] using count
        have tailResult := ih nextMeaning nextDefinitions
          (fun instruction member => holds instruction (List.mem_cons_of_mem _ member)) accepted
        rw [same] at tailResult
        have notImpact : impactOpcodeRow raw = false := by
          cases row.supported <;> simp_all [impactOpcodeRow]
        simp [impactOpcodeCount, notImpact,
          Program.groups] at tailResult ⊢
        exact tailResult

/-- Lift the row result across the existing strict decoded producer trace. -/
theorem nativeDefinitionTrace_supportsMeaning {items : List (Json × Nat)}
    {instructions : List Instruction} (trace : NativeDefinitionTrace items instructions) :
    ∀ item ∈ items, SupportsMeaning item.1 := by
  induction trace with
  | nil => simp
  | @cons raw index instruction rest restInstructions step tail ih =>
    intro item member
    rcases List.mem_cons.mp member with same | member
    · cases same
      exact nativeDefinitionStep_supportsMeaning step
    · exact ih item member

/-- A decoded producer trace plus satisfaction of each decoded instruction
supplies the AcceptedMeaningStep premise used by the accepted-state loop. -/
theorem nativeDefinitionTrace_acceptedMeaningSteps
    {hash : Hash} {witness : Assignment} {items : List (Json × Nat)}
    {instructions : List Instruction}
    (trace : NativeDefinitionTrace items instructions)
    (holds : ∀ instruction ∈ instructions, Instruction.Holds hash witness instruction) :
    ∀ item ∈ items, AcceptedMeaningStep hash witness item.1 := by
  induction trace with
  | nil => simp
  | @cons raw index instruction rest restInstructions head tail ih =>
    intro item member
    rcases List.mem_cons.mp member with same | member
    · cases same
      have support := nativeDefinitionStep_supportsMeaning head hash witness (by
        intro decodedInstruction decoded
        have decodedEq := Except.ok.inj (decoded.symm.trans head.decoded)
        subst decodedInstruction
        exact holds instruction (by simp))
      exact support
    · exact ih (fun instruction member =>
        holds instruction (List.mem_cons_of_mem _ member)) item member

/-- A decoded trace passing the exact scalar opcode profile supplies the
accepted meaning-step premise without a separately authored opcode trace. -/
theorem checkedScalarOpcodeProfile_acceptedMeaningSteps
    {hash : Hash} {witness : Assignment} {items : List (Json × Nat)}
    {instructions : List Instruction}
    (decoded : (items.map Prod.fst).mapM NativeRelationJson.decodeInstruction = .ok instructions)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile items instructions = true)
    (holds : ∀ instruction ∈ instructions, Instruction.Holds hash witness instruction) :
    ∀ item ∈ items, AcceptedMeaningStep hash witness item.1 := by
  exact nativeDefinitionTrace_acceptedMeaningSteps
    (ScalarValidationOpcodeProfile.NativeDefinitionTrace.ofDecodedCheckedProfile decoded profile)
    holds

/-- Convert the indexed trace premise into the unindexed per-row premise used
by accepted-array comparison bounds. -/
theorem nativeDefinitionTrace_arraySupportsMeaning (source : Array Json)
    {instructions : List Instruction}
    (trace : NativeDefinitionTrace (source.toList.zipIdx) instructions) :
    ∀ raw ∈ source.toList, SupportsMeaning raw := by
  intro raw member
  have mapped : raw ∈ (source.toList.zipIdx).map Prod.fst := by
    rw [List.zipIdx_map_fst]
    exact member
  obtain ⟨pair, pairMember, pairEq⟩ := List.mem_map.mp mapped
  cases pair with
  | mk row index =>
    have rowEq : row = raw := by simpa using pairEq
    subst row
    simpa using nativeDefinitionTrace_supportsMeaning trace (raw, index) pairMember

/-- An exact decoded vector passing the current strict scalar opcode gate has
the per-row support premise needed by the accepted-array comparison proof. -/
theorem supportsMeaning_of_checkedScalarOpcodeProfile (source : Array Json)
    {instructions : List Instruction}
    (decoded : source.toList.mapM decodeInstruction = .ok instructions)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      (source.toList.zipIdx) instructions = true) :
    ∀ raw ∈ source.toList, SupportsMeaning raw := by
  have indexedDecoded :
      ((source.toList.zipIdx).map Prod.fst).mapM decodeInstruction = .ok instructions := by
    rw [List.zipIdx_map_fst]
    exact decoded
  exact nativeDefinitionTrace_arraySupportsMeaning source
    (ScalarValidationOpcodeProfile.NativeDefinitionTrace.ofDecodedCheckedProfile
      indexedDecoded profile)

theorem supportsMeaning_impact {raw : Json} {guard : Operand} {values : List Operand}
    (opcode : Backend.Native.stringField raw "op" = .ok "impact")
    (decoded : NativeRelationJson.decodeInstruction raw = .ok (.impact guard values)) :
    SupportsMeaning raw :=
  fun _ _ _ => .impact opcode decoded

/-- Bounds for one accepted comparison follow from satisfaction of its
original prefix. No condition on the comparison result or suffix is needed. -/
theorem acceptedComparisonBoundsFromPrefix
    {hash : Hash} {witness : Assignment} {expected : Backend.Native.Expected}
    {source : Array Json} {initial final : Backend.Native.State}
    (initialMeaning : StateMeaning hash witness witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (steps : ∀ raw ∈ source.toList, SupportsMeaning raw)
    (accepted : Backend.Native.validateInstructionLoop expected source.toList.zipIdx
      initial = .ok final)
    {prelude rest : List Json} {raw : Json} {left right : Operand}
    {width : Nat} {output : String}
    (split : source.toList = prelude ++ raw :: rest)
    (prefixHolds : ∀ item ∈ prelude, ∀ instruction,
      decodeInstruction item = .ok instruction → Instruction.Holds hash witness instruction)
    (opcode : NativeRelationJson.stringField raw "op" = .ok "less_than")
    (decoded : decodeInstruction raw = .ok (.lessThan left right width output)) :
    (left.read witness).val < 2 ^ width ∧ (right.read witness).val < 2 ^ width := by
  have prefixSteps : ∀ item ∈ prelude.zipIdx, AcceptedMeaningStep hash witness item.1 := by
    intro item indexed
    have member : item.1 ∈ prelude := by
      rw [← List.zipIdx_map_fst 0 prelude]
      exact List.mem_map_of_mem indexed
    have sourceMember : item.1 ∈ source.toList := by
      rw [split]
      exact List.mem_append_left _ member
    exact steps item.1 sourceMember hash witness (prefixHolds item.1 member)
  obtain ⟨_, _, _, checkedComparison, beforeMeaning, _⟩ := accepted_prefix_meaning
    initialMeaning initialDefinitions inputSchema (fun _ _ => rfl) prefixSteps accepted split
  exact accepted_lessThan_witnessBounds beforeMeaning
    (by simpa only [ScalarValidationOutputMeaning.nativeJson_stringField_eq] using opcode)
    decoded checkedComparison

/-- The exact comparison rewrite preserves satisfaction for every assignment on
an accepted array in the stated producer step class. Each rewrite uses bounds
from the original prefix as the pass advances. -/
theorem acceptedArrayReusePreserves
    {expected : Backend.Native.Expected} {source : Array Json}
    {original : List Instruction} {initial final : Backend.Native.State}
    (initialMeaning : ∀ hash witness, StateMeaning hash witness witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (steps : ∀ raw ∈ source.toList, SupportsMeaning raw)
    (decoded : source.toList.mapM decodeInstruction = .ok original)
    (accepted : Backend.Native.validateInstructionLoop expected source.toList.zipIdx
      initial = .ok final) :
    ∃ optimized,
      (reuseComparisons source).toList.mapM decodeInstruction = .ok optimized ∧
      optimized.filter stableOutsideComparisons = original.filter stableOutsideComparisons ∧
      ∀ hash witness,
        (∀ instruction ∈ optimized, Instruction.Holds hash witness instruction) ↔
        (∀ instruction ∈ original, Instruction.Holds hash witness instruction) := by
  apply reuseComparisons_preserves_decoded_of_prefix_ranges source original decoded
  intro hash witness prelude raw rest left right width output split prefixHolds opcode comparison
  exact acceptedComparisonBoundsFromPrefix (initialMeaning hash witness) initialDefinitions
    inputSchema steps accepted split prefixHolds opcode comparison

/-- The accepted producer prefix also preserves the full kernel interface,
including ordered inputs, Impact groups and returns. -/
theorem acceptedArrayReusePreservesKernel
    {expected : Backend.Native.Expected} {source : Array Json}
    {initial final : Backend.Native.State} {left right : Program}
    (initialMeaning : ∀ hash witness, StateMeaning hash witness witness initial)
    (initialDefinitions : NativeDefinitions initial)
    (inputSchema : ∀ requirement ∈ expected.inputs,
      requirement.ty.isForeign = false)
    (steps : ∀ raw ∈ source.toList, SupportsMeaning raw)
    (sourceDecoded : source.toList.mapM decodeInstruction = .ok left.instructions)
    (runDecoded : (reuseComparisons source).toList.mapM decodeInstruction = .ok right.instructions)
    (accepted : Backend.Native.validateInstructionLoop expected source.toList.zipIdx
      initial = .ok final) :
    ∀ hash streams witness groups returns,
      (Satisfies hash left streams witness groups returns ↔
        Satisfies hash right streams witness groups returns) := by
  obtain ⟨optimized, optimizedDecoded, stable, holds⟩ :=
    acceptedArrayReusePreserves initialMeaning initialDefinitions inputSchema steps
      sourceDecoded accepted
  have equality : optimized = right.instructions :=
    Except.ok.inj (optimizedDecoded.symm.trans runDecoded)
  apply RangeDedupKernel.comparisonRewrite_preserves_kernel left right
  · rw [← equality]
    exact stable.symm
  · intro hash witness
    simpa only [equality] using (holds hash witness).symm

end Noctium.Verification.RangeDedupAcceptedArray
