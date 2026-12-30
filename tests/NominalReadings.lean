import Noctium.Compiler

open Lean Elab Command
open scoped Noctium
open Noctium

namespace NominalReadings

noctium_uint_type Small := UInt 8
noctium_field_type Amount := Field

elab "quoted " value:nlexpr : command => do
  discard <| quoteSourceExpression [] value (.uint 255)

/-- error: unsupported Noctium type 'Small' -/
#guard_msgs in quoted cast(UInt 8, cast(Small, 1))

#guard_msgs in quoted cast(UInt 8, cast(UInt 8, 1))

private def outputTraces (name : Name) : CommandElabM (List (String × LeafTrace)) := do
  let some circuit := (circuitRegistry.getState (← getEnv)).find? (·.declName == name)
    | throwError "no circuit {name}"
  pure circuit.outputTraces

elab "undetermined_output " name:ident : command => do
  let traces ← outputTraces (← liftCoreM <| resolveGlobalConstNoOverload name)
  unless traces matches [(_, .undetermined)] do throwErrorAt name "{repr traces}"

noctium_circuit constantPrefix where
  output result : Bytes32 := disclose(sliceBytes(
    concatBytes(foreignToBytes(secp256k1Base(0)), shieldedBurnKey()), 32, 64))
end
#guard_msgs in undetermined_output constantPrefix

noctium_circuit constantPrefixByName where
  let bytes : Bytes 64 := concatBytes(foreignToBytes(secp256k1Base(0)), shieldedBurnKey())
  output result : Bytes32 := disclose(sliceBytes(bytes, 32, 64))
end
#guard_msgs in undetermined_output constantPrefixByName

noctium_circuit namedPrefix where
  private first : Bytes32
  output result : Bytes32 := disclose(sliceBytes(
    concatBytes(first, shieldedBurnKey()), 32, 64))
end

/-- error: [("result",
  Noctium.LeafTrace.leaves -/
#guard_msgs (substring := true) in undetermined_output namedPrefix

end NominalReadings
