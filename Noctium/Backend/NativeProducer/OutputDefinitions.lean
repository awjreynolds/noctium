import Noctium.Backend.NativeProducer.Instruction

namespace Noctium.Backend.Native

open Lean

/-- Count the names declared by one checked Native instruction. -/
def outputDefinitionsInInstruction (instruction : Json) : Nat :=
  match stringField instruction "op" with
  | .ok "encode" | .ok "bytes_into_natives" | .ok "into_coordinates" =>
    (arrayField instruction "outputs").toOption.map Array.size |>.getD 0
  | _ => if (stringField instruction "output").isOk then 1 else 0

def outputDefinitionsInInstructions : List Json → Nat
  | [] => 0
  | instruction :: tail =>
    outputDefinitionsInInstruction instruction + outputDefinitionsInInstructions tail

private theorem bytesChunkCount_le_maxVectorLength {length : Nat}
    (lengthBound : length ≤ Noctium.maxByteSequenceOperationLength) :
    bytesChunkCount length ≤ maxVectorLength := by
  unfold Noctium.maxByteSequenceOperationLength at lengthBound
  unfold bytesChunkCount maxVectorLength
  omega

private theorem foreignEncodedFieldCount_le_maxVectorLength (kind : Foreign.Kind) :
    kind.encodedFieldCount ≤ maxVectorLength := by
  cases kind with
  | base curve => cases curve <;> decide
  | scalar curve => cases curve <;> decide
  | point curve => cases curve <;> decide

private theorem defineByteChunks_output_bound
    {state next : State} {input : Fact} {length : Nat} {outputs : Array Json}
    (accepted : defineByteChunks state input length outputs = .ok next) :
    outputs.size ≤ maxVectorLength := by
  unfold defineByteChunks at accepted
  rcases nBindOk.mp accepted with ⟨_, rangeOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨_, countOk, _⟩
  have range := nEnsureOk.mp rangeOk
  have lengthBool := (Bool.and_eq_true_iff.mp range).2
  have lengthBound := of_decide_eq_true lengthBool
  have countBool := nEnsureOk.mp countOk
  have countEq : outputs.size = bytesChunkCount length := eq_of_beq countBool
  rw [countEq]
  exact bytesChunkCount_le_maxVectorLength lengthBound

theorem into_coordinates_output_definitions_eq_two
    {expected : Expected} {state next : State} {instruction : Json}
    (opcode : stringField instruction "op" = .ok "into_coordinates")
    (accepted : validateInstruction expected state instruction = .ok next) :
    outputDefinitionsInInstruction instruction = 2 := by
  unfold validateInstruction at accepted
  rcases nBindOk.mp accepted with ⟨parsedOpcode, parsedOpcodeOk, accepted⟩
  have parsedOpcodeEq : parsedOpcode = "into_coordinates" := by
    have h := parsedOpcodeOk.symm.trans opcode
    injection h
  subst parsedOpcode
  rcases nBindOk.mp accepted with ⟨descriptor, descriptorOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨_, fieldsOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨point, pointOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨outputs, outputsOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨proofUnit, sizeOk, _⟩
  cases proofUnit
  have sizeTrue := nEnsureOk.mp sizeOk
  have outputsSize : outputs.size = 2 := eq_of_beq sizeTrue
  have count : outputDefinitionsInInstruction instruction = outputs.size := by
    simp [outputDefinitionsInInstruction, opcode, outputsOk, Except.toOption]
  rw [count, outputsSize]

theorem into_coordinates_output_definitions_bound
    {expected : Expected} {state next : State} {instruction : Json}
    (opcode : stringField instruction "op" = .ok "into_coordinates")
    (accepted : validateInstruction expected state instruction = .ok next) :
    outputDefinitionsInInstruction instruction ≤ maxVectorLength := by
  rw [into_coordinates_output_definitions_eq_two opcode accepted]
  decide

theorem bytes_into_natives_output_definitions_bound
    {expected : Expected} {state next : State} {instruction : Json}
    (opcode : stringField instruction "op" = .ok "bytes_into_natives")
    (accepted : validateInstruction expected state instruction = .ok next) :
    outputDefinitionsInInstruction instruction ≤ maxVectorLength := by
  unfold validateInstruction at accepted
  rcases nBindOk.mp accepted with ⟨parsedOpcode, parsedOpcodeOk, accepted⟩
  have parsedOpcodeEq : parsedOpcode = "bytes_into_natives" := by
    injection (parsedOpcodeOk.symm.trans opcode)
  subst parsedOpcode
  rcases nBindOk.mp accepted with ⟨descriptor, descriptorOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨_, fieldsOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨bytes, bytesOk, accepted⟩
  cases lengthResult : byteLength? bytes.valueType with
  | none => simp [lengthResult] at accepted
  | some length =>
    simp only [lengthResult] at accepted
    rcases nBindOk.mp accepted with ⟨outputs, outputsOk, accepted⟩
    have outputsBound := defineByteChunks_output_bound accepted
    have count : outputDefinitionsInInstruction instruction = outputs.size := by
      simp [outputDefinitionsInInstruction, opcode, outputsOk, Except.toOption]
    rw [count]
    exact outputsBound

theorem encode_output_definitions_bound
    {expected : Expected} {state next : State} {instruction : Json}
    (opcode : stringField instruction "op" = .ok "encode")
    (accepted : validateInstruction expected state instruction = .ok next) :
    outputDefinitionsInInstruction instruction ≤ maxVectorLength := by
  unfold validateInstruction at accepted
  rcases nBindOk.mp accepted with ⟨parsedOpcode, parsedOpcodeOk, accepted⟩
  have parsedOpcodeEq : parsedOpcode = "encode" := by
    injection (parsedOpcodeOk.symm.trans opcode)
  subst parsedOpcode
  rcases nBindOk.mp accepted with ⟨descriptor, descriptorOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨_, fieldsOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨input, inputOk, accepted⟩
  rcases nBindOk.mp accepted with ⟨outputs, outputsOk, accepted⟩
  have count : outputDefinitionsInInstruction instruction = outputs.size := by
    simp [outputDefinitionsInInstruction, opcode, outputsOk, Except.toOption]
  cases valueType : input.valueType with
  | foreign kind =>
    simp [valueType] at accepted
    rcases nBindOk.mp accepted with ⟨_, validOk, accepted⟩
    rcases nBindOk.mp accepted with ⟨_, sizeOk, _⟩
    have sizeEq := eq_of_beq (nEnsureOk.mp sizeOk)
    rw [count, sizeEq]
    exact foreignEncodedFieldCount_le_maxVectorLength kind
  | bytes32 =>
    simp [valueType, byteLength?] at accepted
    rw [count]
    exact defineByteChunks_output_bound accepted
  | bytes length =>
    simp [valueType, byteLength?] at accepted
    rw [count]
    exact defineByteChunks_output_bound accepted
  | bool =>
    simp [valueType, byteLength?] at accepted
    rcases nBindOk.mp accepted with ⟨_, sizeOk, _⟩
    have sizeEq : outputs.size = 1 := eq_of_beq (nEnsureOk.mp sizeOk)
    rw [count, sizeEq]
    decide
  | jubjubScalar =>
    simp [valueType, byteLength?] at accepted
    rcases nBindOk.mp accepted with ⟨_, sizeOk, _⟩
    have sizeEq : outputs.size = 1 := eq_of_beq (nEnsureOk.mp sizeOk)
    rw [count, sizeEq]
    decide
  | byte =>
    simp [valueType, byteLength?] at accepted
    rcases nBindOk.mp accepted with ⟨_, sizeOk, _⟩
    have sizeEq : outputs.size = 1 := eq_of_beq (nEnsureOk.mp sizeOk)
    rw [count, sizeEq]
    decide
  | native => simp [valueType, byteLength?, Bind.bind, Except.bind] at accepted; contradiction
  | jubjubPoint => simp [valueType, byteLength?, Bind.bind, Except.bind] at accepted; contradiction

theorem validateInstruction_output_definitions_bound
    {expected : Expected} {state next : State} {instruction : Json}
    (accepted : validateInstruction expected state instruction = .ok next) :
    outputDefinitionsInInstruction instruction ≤ maxVectorLength := by
  cases parsedOpcode : stringField instruction "op" with
  | error error =>
    cases parsedOutput : stringField instruction "output" with
    | error _ => simp [outputDefinitionsInInstruction, parsedOpcode, parsedOutput,
        Except.isOk, Except.toBool] <;> decide
    | ok _ => simp [outputDefinitionsInInstruction, parsedOpcode, parsedOutput,
        Except.isOk, Except.toBool] <;> decide
  | ok opcode =>
    by_cases encode : opcode = "encode"
    · have opcodeOk : stringField instruction "op" = .ok "encode" := by
        rw [parsedOpcode, encode]
      exact encode_output_definitions_bound opcodeOk accepted
    · by_cases bytes : opcode = "bytes_into_natives"
      · have opcodeOk : stringField instruction "op" = .ok "bytes_into_natives" := by
          rw [parsedOpcode, bytes]
        exact bytes_into_natives_output_definitions_bound opcodeOk accepted
      · by_cases coordinates : opcode = "into_coordinates"
        · have opcodeOk : stringField instruction "op" = .ok "into_coordinates" := by
            rw [parsedOpcode, coordinates]
          exact into_coordinates_output_definitions_bound opcodeOk accepted
        · cases parsedOutput : stringField instruction "output" with
          | error _ =>
            simp [outputDefinitionsInInstruction, parsedOpcode, encode, bytes,
              coordinates, parsedOutput, Except.isOk, Except.toBool] <;> decide
          | ok _ =>
            simp [outputDefinitionsInInstruction, parsedOpcode, encode, bytes,
              coordinates, parsedOutput, Except.isOk, Except.toBool]
            decide

theorem validatedInstructions_output_definitions_bound
    {expected : Expected} {instructions : List Json}
    (accepted : ∀ instruction ∈ instructions,
      ∃ state next, validateInstruction expected state instruction = .ok next) :
    outputDefinitionsInInstructions instructions ≤ instructions.length * maxVectorLength := by
  induction instructions with
  | nil => simp [outputDefinitionsInInstructions]
  | cons instruction tail ih =>
    obtain ⟨state, next, instructionAccepted⟩ := accepted instruction (by simp)
    have headBound := validateInstruction_output_definitions_bound instructionAccepted
    have tailAccepted : ∀ item ∈ tail,
        ∃ state next, validateInstruction expected state item = .ok next := by
      intro item member
      exact accepted item (by simp [member])
    have tailBound := ih tailAccepted
    simp only [outputDefinitionsInInstructions, List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem validatedInstructions_output_definitions_budget
    {expected : Expected} {instructions : List Json}
    (accepted : ∀ instruction ∈ instructions,
      ∃ state next, validateInstruction expected state instruction = .ok next)
    (withinExistingInstructionLimit : instructions.length ≤ maxInstructions) :
    outputDefinitionsInInstructions instructions ≤ maxInstructions * maxVectorLength := by
  have outputBound := validatedInstructions_output_definitions_bound accepted
  exact Nat.le_trans outputBound
    (Nat.mul_le_mul_right maxVectorLength withinExistingInstructionLimit)

end Noctium.Backend.Native
