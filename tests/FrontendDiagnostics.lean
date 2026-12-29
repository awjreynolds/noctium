import Noctium.Frontend

open Lean Elab Command
open scoped Noctium

/-- error: byte string length exceeds the maximum of 16777216 -/
#guard_msgs in
run_cmd do
  let payload := mkIdent `payload
  let input ← `(nlexpr| byteAt($payload:ident, 0))
  discard <| Noctium.quoteSourceExpression [("payload", .bytes 16777217, ← `(payload))] input (.uint 255)

/-- error: persistentHash32 argument type mismatch -/
#guard_msgs in
noctium_witness_circuit rejectsBoolForByteHash where
  public flag : Bool
  output result : Bytes32 := persistentHash32(flag)
end

private def byteOperations : List Noctium.Helpers.BytesOp := [
  .bytesLiteral 2 [1, 2], .persistentHash32, .persistentHashVector32, .persistentHashNative,
  .persistentHashNativeVector, .jubjubSchnorrChallenge, .transientHashNativeVector, .persistentHashPoint,
  .sha256 4, .sha512 4, .keccak256 4, .keccak256Secp256k1Point,
  .fabDigest .sha512 (.tuple [.scalar .native, .scalar .bool]) [.native, .bool],
  .fabHashToCurve (.tuple [.scalar .native, .scalar .bool]) [.native, .bool],
  .reverseBytes32, .reverseBytes 4, .sliceBytes 4 1 3, .concatBytes 2 3, .foreignToBytes (.base .secp256k1),
  .degradeToNative, .toBytes32 .native, .encode .native 32, .decode .native 32, .serialize .native 34,
  .deserialize .native 34, .fromBytes .native 32, .reduceBytes .native 32]

#guard byteOperations.all fun operation => (List.range 40).any fun count => (operation.signature count).isOk
#guard byteOperations.all fun operation => (List.range 40).all fun count =>
  (operation.signature count).toOption.all fun (expected, _) => expected.length == count

namespace ParameterCodec

private def flagCodec (id : String) : Noctium.Helpers.Wire.Codec := {
  payload := .structure id
  frameBytes := 1
  composites := {structures := [{id, fields := [{name := "flag", type := .scalar .bool}]}]}
}

private def limitsWire := flagCodec "ParameterCodec.Limits"
private def otherWire := flagCodec "ParameterCodec.Other"

run_cmd do
  let other ← Lean.Elab.Command.liftCoreM <| Lean.resolveGlobalConstNoOverload (Lean.mkIdent `otherWire)
  Lean.modifyEnv fun env => Noctium.Authoring.noctiumWitnessParameterCodecRegistry.addEntry env
    {signatureName := "ParameterCodec.mismatchedCodec", parameterName := "payload", codec := other}

noctium_witness mismatchedCodec(payload : Payload limitsWire) : Bool

/-- error: witness parameter 'ParameterCodec.mismatchedCodec.payload' codec payload identity mismatch -/
#guard_msgs in
noctium_witness_circuit rejectsWrongParameterCodec using limitsWire, otherWire where
  public payload : Payload limitsWire
  output accepted : Bool := disclose(witness mismatchedCodec(payload))
end

end ParameterCodec
