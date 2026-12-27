import Noctium.Frontend
import Noctium.Backend.Zkir
import Noctium.Semantics

open scoped Noctium

noctium_circuit packingInputs where
  private b1 : Bytes 1
  private b31 : Bytes 31
  private b32 : Bytes 32
  private b62 : Bytes 62
  private b63 : Bytes 63
  private empty0 : Bytes 0
end

private def nativeBytePackingLiteralValues : List Nat :=
  List.replicate 31 255 ++ [173]

private def nativeBytePackingLiteralCircuit : Noctium.Circuit := {
  name := "native_byte_packing_literal"
  outputs := [{name := "digest", ty := .bytes 32, value := .persistentHash32 (.bytes32Literal nativeBytePackingLiteralValues)}]
}

private def nativeBytePackingSymbolicCircuit : Noctium.Circuit := {
  name := "native_byte_packing_symbolic"
  inputs := [{name := "payload", ty := .bytes 32, visibility := .«private»}]
  outputs := [{name := "digest", ty := .bytes 32, value := .disclose {} (.persistentHash32 (.ref "payload"))}]
}

private def nativeBytePackingLiteralVectorCircuit : Noctium.Circuit := {
  name := "native_byte_packing_literal_vector"
  outputs := [{name := "digest", ty := .bytes 32, value := .persistentHashVector32 [
    .bytes32Literal nativeBytePackingLiteralValues,
    .bytes32Literal (List.replicate 32 7)]}]
}

private def nativeBytePackingMixedVectorCircuit : Noctium.Circuit := {
  name := "native_byte_packing_mixed_vector"
  inputs := [{name := "payload", ty := .bytes 32, visibility := .«private»}]
  outputs := [{name := "digest", ty := .bytes 32, value := .disclose {} (.persistentHashVector32 [
    .bytes32Literal nativeBytePackingLiteralValues,
    .ref "payload"])}]
}

private def nativeBytePackingFabCircuit : Noctium.Circuit := {
  name := "native_byte_packing_fab"
  inputs := [{name := "payload", ty := .bytes 32, visibility := .«private»}]
  outputs := [{name := "digest", ty := .bytes 32, value := .disclose {} (
    .persistentHashFab {} (.tuple [.bytes 32, .bytes 32]) [
      ⟨.bytes 32, .bytes32Literal nativeBytePackingLiteralValues⟩,
      ⟨.bytes 32, .ref "payload"⟩])}]
}

private def zeroPackedReturnCircuit : Noctium.Circuit := {
  name := "zero_packed_return"
  outputs := [{name := "zeros", ty := .bytes 32, value := .bytes32Literal (List.replicate 32 0)}]
}

private def equalZeroSelectionCircuit : Noctium.Circuit := {
  name := "equal_zero_byte_selection"
  inputs := [{name := "condition", ty := .bool, visibility := .«private»}]
  outputs := [{name := "decoded", ty := .native, value := .disclose {} (
    .fromBytes32 (target := .native) (.select (.ref "condition")
      (.assertE (.bool Bool.true) (.bytes32Literal (List.replicate 32 0)))
      (.assertE (.bool Bool.true) (.bytes32Literal (List.replicate 32 0)))))}]
}

private def equalScalarSelectionCircuit : Noctium.Circuit := {
  name := "equal_scalar_selection"
  inputs := [
    {name := "condition", ty := .bool, visibility := .«private»},
    {name := "amount", ty := .uint 15, visibility := .«private»}]
  outputs := [{name := "same", ty := .uint 15, value := .disclose {} (
    .select (.ref "condition")
      (.assertE (.bool Bool.true) (.ref "amount"))
      (.assertE (.bool Bool.true) (.ref "amount")))}]
}

private def selectedCopiedNativeCircuit : Noctium.Circuit := {
  name := "selected_copied_native"
  inputs := [
    {name := "gate", ty := .bool, visibility := .«private»},
    {name := "amount", ty := .native, visibility := .«private»}]
  outputs := [{name := "selected", ty := .native, value := .disclose {} (
    .select (.ref "gate") (.copyValue (.ref "amount")) (.ref "amount"))}]
}

private def mixedByteZeroSuffixCircuit : Noctium.Circuit := {
  name := "mixed_byte_zero_suffix"
  inputs := [{name := "value", ty := .bytes 1, visibility := .«private»}]
  outputs := [{name := "decoded", ty := .native, value := .disclose {} (
    .fromBytes (target := .native)
      (.concatBytes (.ref "value" : Noctium.Expr (.bytes 1))
        (.bytesLiteral 31 (List.replicate 31 0))))}]
}

private def mixedByteZeroPrefixCircuit : Noctium.Circuit := {
  name := "mixed_byte_zero_prefix"
  inputs := [{name := "value", ty := .bytes 1, visibility := .«private»}]
  outputs := [{name := "decoded", ty := .native, value := .disclose {} (
    .fromBytes (target := .native)
      (.concatBytes (.bytesLiteral 30 (List.replicate 30 0) : Noctium.Expr (.bytes 30))
        (.ref "value" : Noctium.Expr (.bytes 1))))}]
}

private def narrowPackedByte (maximum value : Nat) : Noctium.Expr (.bytes 1) :=
  .sliceBytes (.toBytes32 (.cast .native (.uint maximum value))) 0 1

private def narrowLiteralPackingCircuit : Noctium.Circuit := {
  name := "narrow_literal_packing"
  outputs := [{
    name := "packed"
    ty := .bytes 2
    value := .disclose {} (.concatBytes (narrowPackedByte 7 7) (narrowPackedByte 23 23))
  }]
}

private def narrowRuntimePackingCircuit : Noctium.Circuit := {
  name := "narrow_runtime_packing"
  inputs := [{name := "octet", ty := .uint 7, visibility := .«public»}]
  outputs := [{
    name := "packed"
    ty := .bytes 1
    value := .disclose {} (.sliceBytes
      (.toBytes32 (.cast .native (.ref "octet" : Noctium.Expr (.uint 7)))) 0 1)
  }]
}

noctium_circuit hashVectorInputs where
  private payload : Bytes 32
end

noctium_contract HashVectorFold where
  entry measureHashVector uses hashVectorInputs where
    return digest : Bytes 32 := disclose(persistentHashVector32([
      bytes32("noctium:packing-test"), payload]))
  end
end

private def nativeBytePackingInstructions (relation : Lean.Json) : List Lean.Json :=
  ((relation.getObjValD "instructions").getArr?).toOption.getD #[] |>.toList

private def nativeBytePackingOpcode (instruction : Lean.Json) : Option String :=
  (instruction.getObjVal? "op").toOption.bind fun value => value.getStr?.toOption

private def nativeBytePackingCount (relation : Lean.Json) (opcode : String) : Nat :=
  (nativeBytePackingInstructions relation).filter
    (fun instruction => nativeBytePackingOpcode instruction == some opcode) |>.length

private def nativeBytePackingFieldValues (relation : Lean.Json) (opcode field : String) : List String :=
  (nativeBytePackingInstructions relation).filterMap fun instruction =>
    if nativeBytePackingOpcode instruction == some opcode then
      (instruction.getObjVal? field).toOption.bind fun value => value.getStr?.toOption
    else none

#guard match Noctium.Backend.Zkir.lowerCircuit nativeBytePackingLiteralCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "add" == 0 && nativeBytePackingCount relation "mul" == 0
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit nativeBytePackingSymbolicCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "add" == 30 && nativeBytePackingCount relation "mul" == 30
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit nativeBytePackingLiteralVectorCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "add" == 0 && nativeBytePackingCount relation "mul" == 0
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit nativeBytePackingMixedVectorCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "add" == 30 && nativeBytePackingCount relation "mul" == 30
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit nativeBytePackingFabCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "add" == 30 && nativeBytePackingCount relation "mul" == 30
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit zeroPackedReturnCircuit with
  | .ok relation =>
      (nativeBytePackingInstructions relation).map nativeBytePackingOpcode ==
        [some "impact", some "output"]
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit equalZeroSelectionCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "cond_select" == 0 &&
        nativeBytePackingCount relation "constrain_to_boolean" == 1 &&
        nativeBytePackingCount relation "assert" == 2
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit equalScalarSelectionCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "cond_select" == 0 &&
        nativeBytePackingCount relation "constrain_to_boolean" == 1 &&
        nativeBytePackingCount relation "constrain_bits" == 1 &&
        nativeBytePackingCount relation "assert" == 2
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit selectedCopiedNativeCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "copy" == 1 &&
        nativeBytePackingCount relation "cond_select" == 1 &&
        nativeBytePackingCount relation "constrain_to_boolean" == 1
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit mixedByteZeroSuffixCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "add" == 0 &&
        nativeBytePackingCount relation "mul" == 0 &&
        nativeBytePackingCount relation "constrain_bits" == 1
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit mixedByteZeroPrefixCircuit with
  | .ok relation =>
      nativeBytePackingCount relation "add" == 0 &&
        nativeBytePackingCount relation "mul" == 1 &&
        nativeBytePackingFieldValues relation "mul" "a" ==
          [Noctium.Backend.Zkir.fieldImmediate
            (256 ^ 30 % Noctium.Backend.Zkir.nativeModulus)] &&
        nativeBytePackingCount relation "constrain_bits" == 1
  | .error _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit narrowLiteralPackingCircuit with
  | .ok relation =>
      (nativeBytePackingInstructions relation).map nativeBytePackingOpcode ==
        [some "mul", some "add", some "impact", some "output"]
  | .error _ => _root_.Bool.false

private def narrowPackingContext : Noctium.EvalContext := {
  modulus := Noctium.Field.modulus
  poseidon2 := fun _ _ _ => pure 0
}

#guard match narrowRuntimePackingCircuit.run narrowPackingContext [
    ("octet", .uint 7 6)] with
  | .ok [("packed", .bytes 1 [6])] => _root_.Bool.true
  | _ => _root_.Bool.false

#guard match narrowRuntimePackingCircuit.run narrowPackingContext [
    ("octet", .uint 7 8)] with
  | .error message => message == "noncanonical input 'octet'"
  | _ => _root_.Bool.false

#guard match mixedByteZeroPrefixCircuit.run narrowPackingContext [
    ("value", .bytes 1 [1])] with
  | .ok [("decoded", .native value)] =>
      value == 256 ^ 30 % Noctium.Field.modulus
  | _ => _root_.Bool.false

#guard match mixedByteZeroPrefixCircuit.run narrowPackingContext [
    ("value", .bytes 1 [0])] with
  | .ok [("decoded", .native 0)] => _root_.Bool.true
  | _ => _root_.Bool.false

#guard match Noctium.Backend.Zkir.lowerCircuit narrowRuntimePackingCircuit with
  | .ok relation =>
      (nativeBytePackingInstructions relation).map nativeBytePackingOpcode ==
        [some "public_input", some "constrain_bits", some "impact", some "impact", some "output"]
  | .error _ => _root_.Bool.false

noctium_contract NativeBytePacking where
  entry pack uses packingInputs where
    return r1 : Bytes 1 := disclose(reverseBytes(b1))
    return r31 : Bytes 31 := disclose(reverseBytes(b31))
    return r32 : Bytes 32 := disclose(reverseBytes(b32))
    return r62 : Bytes 62 := disclose(reverseBytes(b62))
    return r63 : Bytes 63 := disclose(reverseBytes(b63))
    return emptyResult : Bytes 0 := disclose(reverseBytes(empty0))
  end
end
