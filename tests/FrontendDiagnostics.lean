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

/-- error: recipient expects ContractAddress, got UserAddress -/
#guard_msgs in
run_cmd do
  let check := mkIdent (mkPrivateNameCore `Noctium.Frontend.Core `Noctium.checkNominalBytes32Argument)
  let state := mkPrivateNameCore `Noctium.Frontend.Core `Noctium.EntryEffects
  let ctor := mkIdent (getStructureCtor (← getEnv) state).name
  let args ← (getStructureFields (← getEnv) state).mapM fun field => do
    if privateToUserName field == `env then `([("recipient", .bytes 32, Lean.mkIdent `recipient)])
    else if privateToUserName field == `traces then `([("recipient", .ofRole (.nominal .userAddress))])
    else `(default)
  elabCommand (← `(run_cmd do
    ($check:ident) ($ctor:ident $args:term*)
      (← `(nlexpr| $$(Lean.mkIdent `recipient):ident)) .contractAddress "recipient"))

#guard_msgs in
run_cmd do
  let name := mkPrivateNameCore `Noctium.Authoring `Noctium.lowerExpr.lowerBytesOperation._unsafe_rec
  let some body := ((← getEnv).find? name).bind (·.value?) | throwError "missing lowerBytesOperation"
  unless (body.find? (· == mkStrLit " argument count mismatch")).isSome do
    throwError "lowerBytesOperation lost the argument count mismatch diagnostic"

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
