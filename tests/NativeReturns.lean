import Noctium.Frontend
import Noctium.Verification.GenericStateCircuitParts
import Noctium.Verification.RangeDedupAcceptedArray
import Noctium.Verification.ScalarCallHeaderProjection
import Noctium.Verification.ScalarCallInstructionProjection
import Noctium.Verification.ScalarValidationProjection
import Noctium.Verification.ScalarValidationRawSeedMeaning

open scoped Noctium

noctium_circuit returnInput where
  private amount : Native
  public enabled : Bool
end

noctium_contract NativeReturns where
  cell balance : Native
  counter count
  entry readValues uses returnInput where
    read balance as currentBalance
    read count as currentCount
    return balanceValue : Native := currentBalance
    return countValue : UInt 64 := currentCount
    return enabledValue : Bool := enabled
  end
  entry advance uses returnInput arguments [amount] where
    read balance as beforeBalance
    write balance := disclose(add(beforeBalance, amount))
    increment count by 1
    read balance as afterBalance
    read count as afterCount
    return balanceValue : Native := afterBalance
    return countValue : UInt 64 := afterCount
    return enabledValue : Bool := enabled
  end
end

private def nativeReturnsEntry (name : String) : Noctium.Entrypoint :=
  match NativeReturns.entrypoints.find? (·.name == name) with
  | some found => found
  | none => {name := "missing", circuit := {name := "missing"}}

private def nativeReturnsPrivateLeak : Noctium.Entrypoint :=
  let ep := nativeReturnsEntry "readValues"
  let leaked : Noctium.Output :=
    {name := "leaked", ty := .native,
      value := (.ref "amount" : Noctium.Expr .native)}
  {ep with returns := [leaked]}

#guard match Noctium.Disclosure.entrypoint
    nativeReturnsPrivateLeak with
  | .error message => message.message.startsWith "undisclosed private parameter 'amount' at tests/NativeReturns.lean:" &&
      message.message.endsWith " reaches public entrypoint return 'leaked'; use disclose(...) for the released value"
  | .ok _ => Bool.false

private def callArgumentSchema (names : List String) (visibility : Noctium.Visibility := .private)
    (ty : Noctium.Ty := .native) : Except Noctium.Diagnostic Unit :=
  ({name := "arguments", circuit := {name := "arguments", inputs := [
      {name := "value", ty, visibility}]}, callInputs := names} : Noctium.Entrypoint).validate
    Noctium.Capabilities.crypto []

#guard (callArgumentSchema ["value"]).isOk
#guard match (callArgumentSchema ["missing"]) with
  | .error message => message.message == "unknown circuit call argument 'missing'"
  | .ok _ => _root_.Bool.false
#guard match (callArgumentSchema ["value", "value"]) with
  | .error message => message.message == "duplicate native call argument"
  | .ok _ => _root_.Bool.false
#guard match (callArgumentSchema ["value"] .public) with
  | .error message => message.message == "call argument 'value' must be a private circuit input"
  | .ok _ => _root_.Bool.false
#guard (callArgumentSchema ["value"] .private (.uint 7)).isOk

namespace NativeReturnsProof

open Noctium Noctium.Backend Noctium.Verification
open NativeRelation ScalarValidationMeaning ScalarValidationProjection
open ScalarValidationArithmeticLoop (NativeDefinitions)

private instance : Noctium.Verification.FlatRoot NativeReturns.state := ⟨by decide⟩

private def advance := nativeReturnsEntry "advance"

#guard (Zkir.lowerEntrypoint NativeReturns.state advance).isOk

/-- The actual advance call seeds the ledger validator with its source amount
before any transcript instruction. The witness uses the same argument, and
raw header seeding leaves the Impact group cursor at zero. -/
theorem acceptedAdvanceSeedMeaning
    {hash : Hash} {inputs assignment : Assignment} {program : Lean.Json}
    (lowered : Zkir.lowerEntrypoint NativeReturns.state advance = .ok program)
    (amountAgrees : assignment "%input_amount" = inputs "%input_amount") :
    ∃ expected instructions rawInputs seed final,
      Native.expectedEntrypoint NativeReturns.state (Passes.pruneEntrypoint advance) =
        .ok expected ∧
      expected.rawInputs = [{identifier := "%input_amount", visibility := .private, ty := .native}] ∧
      NativeValidationDriverFacts expected program instructions rawInputs seed final ∧
      seed.groupCount = 0 ∧
      StateMeaning hash inputs assignment seed ∧ NativeDefinitions seed := by
  obtain ⟨_, expected, _, schedule, validated, _⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions NativeReturns.state advance program lowered
  have ordered : expected.rawInputs =
      [{identifier := "%input_amount", visibility := .private, ty := .native}] :=
    GenericStateCircuitParts.expectedEntrypoint_rawInputs NativeReturns.state
      (Passes.pruneEntrypoint advance) expected schedule
  obtain ⟨instructions, rawInputs, seed, final, driver⟩ := validate_driver_result validated
  have nativeHeader : ∀ requirement ∈ expected.rawInputs, requirement.ty.isForeign = Bool.false := by
    intro requirement inHeader
    rw [ordered] at inHeader
    rw [List.mem_singleton.mp inHeader]
    rfl
  refine ⟨expected, instructions, rawInputs, seed, final, schedule, ordered, driver,
    ScalarValidationRawSeedMeaning.seedRawInputs_groupCount nativeHeader driver.seededRawInputs, ?_⟩
  apply ScalarValidationRawSeedMeaning.seedRawInputs_meaning_and_nativeDefinitions
    nativeHeader _ driver.seededRawInputs
  intro requirement inHeader
  rw [ordered] at inHeader
  rw [List.mem_singleton.mp inHeader]
  exact amountAgrees

/-- An accepted decoded call for the actual advance entrypoint carries its
source-declared raw input names in order. -/
theorem advanceCallHeaderArguments
    {program : Lean.Json} {call : NativeRelationJson.ScalarCall}
    (lowered : Zkir.lowerEntrypoint NativeReturns.state advance = .ok program)
    (decoded : NativeRelationJson.decodeScalarCall program = .ok call) :
    call.arguments = ["%input_amount"] := by
  obtain ⟨_, expected, _, schedule, validated, _⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions NativeReturns.state advance program lowered
  have ordered : expected.rawInputs =
      [{identifier := "%input_amount", visibility := .private, ty := .native}] :=
    GenericStateCircuitParts.expectedEntrypoint_rawInputs NativeReturns.state
      (Passes.pruneEntrypoint advance) expected schedule
  have headerNames := ScalarCallHeaderProjection.validate_decodeScalarCall_header_names
    validated decoded
  simpa [ordered] using headerNames

/-- The decoded scalar-call body uses the exact independently parsed rows
from the accepted NativeReturns entrypoint artifact. -/
theorem advanceCallBodyMatchesNativeRows
    {program : Lean.Json} {call : NativeRelationJson.ScalarCall}
    (lowered : Zkir.lowerEntrypoint NativeReturns.state advance = .ok program)
    (decoded : NativeRelationJson.decodeScalarCall program = .ok call) :
    ∃ plan instructions,
      Impact.lower NativeReturns.state (Passes.pruneEntrypoint advance) = .ok plan ∧
      Native.arrayField program "instructions" = .ok instructions ∧
      instructions =
        ((Zkir.lowerEntrypointBody (Passes.pruneEntrypoint advance) plan).run {}).2.instructions ∧
      instructions.toList.mapM NativeRelationJson.decodeInstruction = .ok call.body.instructions := by
  obtain ⟨plan, _, instructions, impactAccepted, _, _, parsed, bodyRows, decodedRows⟩ :=
    ScalarCallInstructionProjection.lowerEntrypoint_decodeScalarCall_instructionProjection
      lowered decoded
  exact ⟨plan, instructions, FlatRoot.lowered impactAccepted, parsed, bodyRows, decodedRows⟩

/-- Carry the actual seeded argument meaning through every accepted decoded
instruction in the scalar profile, for any assignment satisfying those rows. -/
theorem acceptedAdvanceTraceMeaning
    {hash : Hash} {inputs assignment : Assignment} {program : Lean.Json}
    {call : NativeRelationJson.ScalarCall}
    (lowered : Zkir.lowerEntrypoint NativeReturns.state advance = .ok program)
    (amountAgrees : assignment "%input_amount" = inputs "%input_amount")
    (decoded : NativeRelationJson.decodeScalarCall program = .ok call)
    (profile : ∀ rows, Native.arrayField program "instructions" = .ok rows →
      ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile rows.toList.zipIdx
        call.body.instructions = Bool.true)
    (nativeInputs : ∀ expected,
      Native.expectedEntrypoint NativeReturns.state (Passes.pruneEntrypoint advance) = .ok expected →
      ∀ requirement ∈ expected.inputs, requirement.ty.isForeign = Bool.false)
    (agreement : ∀ expected,
      Native.expectedEntrypoint NativeReturns.state (Passes.pruneEntrypoint advance) = .ok expected →
      ∀ requirement ∈ expected.inputs, assignment requirement.identifier = inputs requirement.identifier)
    (holds : ∀ instruction ∈ call.body.instructions, Instruction.Holds hash assignment instruction) :
    ∃ expected rows rawInputs seed final,
      NativeValidationDriverFacts expected program rows rawInputs seed final ∧
      StateMeaning hash inputs assignment final ∧ NativeDefinitions final := by
  obtain ⟨expected, exactRows, rawInputs, seed, final, schedule, _, driver, _, initialMeaning,
    initialDefinitions⟩ := acceptedAdvanceSeedMeaning (hash := hash) lowered amountAgrees
  obtain ⟨_, _, rows, _, _, _, parsed, _, decodedRows⟩ :=
    ScalarCallInstructionProjection.lowerEntrypoint_decodeScalarCall_instructionProjection
      lowered decoded
  have sameRows := Except.ok.inj (driver.instructionsParsed.symm.trans parsed)
  subst exactRows
  have indexedDecoded : (rows.toList.zipIdx.map Prod.fst).mapM
      NativeRelationJson.decodeInstruction = .ok call.body.instructions := by
    simpa [List.zipIdx_map_fst] using decodedRows
  have steps := RangeDedupAcceptedArray.checkedScalarOpcodeProfile_acceptedMeaningSteps
    indexedDecoded (profile rows parsed) holds
  obtain ⟨meaning, definitions, _⟩ :=
    RangeDedupAcceptedArray.accepted_loop_meaning_at_steps initialMeaning initialDefinitions
      (nativeInputs expected schedule) (agreement expected schedule) steps driver.instructionTrace
  exact ⟨expected, rows, rawInputs, seed, final, driver, meaning, definitions⟩

private def advanceCallChecksScalarProfile : Except String _root_.Bool := do
  let artifact ← (Zkir.lowerEntrypoint NativeReturns.state advance).mapError (·.message)
  let call ← NativeRelationJson.decodeScalarCall artifact
  let rows ← Native.arrayField artifact "instructions"
  let decodedRows ← rows.toList.mapM NativeRelationJson.decodeInstruction
  return call.arguments == ["%input_amount"] && decodedRows == call.body.instructions &&
    ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile rows.toList.zipIdx decodedRows

#guard advanceCallChecksScalarProfile.toOption == some Bool.true

end NativeReturnsProof
