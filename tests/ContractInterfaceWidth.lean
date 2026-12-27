import Noctium.Backend.KeyGeneration
import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_interface NarrowWidth where
  entry update accepts [amount : UInt 8] yields [value : UInt 8]
end

noctium_interface WideWidth where
  entry update accepts [amount : UInt 8] yields [value : UInt 8]
  entry extra accepts [] yields [value : UInt 8]
end

noctium_circuit widthUpdateInput where
  private amount : UInt 8
  output result : UInt 8 := disclose(amount)
end

noctium_circuit widthConstant where
  output result : UInt 8 := 7
end

noctium_contract WidthImplementation where
  entry update uses widthUpdateInput arguments [amount] where
    return value : UInt 8 := result
  end
  entry extra uses widthConstant where
    return value : UInt 8 := result
  end
end

noctium_implements WidthImplementation implements NarrowWidth
noctium_implements WidthImplementation implements WideWidth

def interface_methods_have_proof_circuits : _root_.Bool :=
  ["update", "extra"].all fun required =>
    WidthImplementation.entrypoints.any fun method =>
      method.name == required &&
      match Backend.Zkir.lowerEntrypoint WidthImplementation.state method with
      | .ok relation => (Backend.KeyGeneration.refusalReason? relation).isNone
      | .error _ => _root_.Bool.false

#guard interface_methods_have_proof_circuits

noctium_circuit narrowWidthInput where
  private target : ContractRef NarrowWidth
  output forwarded : ContractRef NarrowWidth := disclose(target)
end

noctium_contract NarrowWidthBridge where
  entry forward uses narrowWidthInput where
    return result : ContractRef NarrowWidth := forwarded
  end
end

/-- error: contract reference must match the declared interface -/
#guard_msgs (substring := true) in
noctium_circuit wideAsNarrow where
  private target : ContractRef WideWidth
  output forwarded : ContractRef NarrowWidth := disclose(target)
end

noctium_interface WrongWidthResult where
  entry update accepts [amount : UInt 8] yields [value : Native]
end

/-- error: entry 'update' does not match interface 'WrongWidthResult' -/
#guard_msgs (substring := true) in
noctium_implements WidthImplementation implements WrongWidthResult

noctium_interface WrongWidthArity where
  entry update accepts [] yields [value : UInt 8]
end

/-- error: entry 'update' does not match interface 'WrongWidthArity' -/
#guard_msgs (substring := true) in
noctium_implements WidthImplementation implements WrongWidthArity
