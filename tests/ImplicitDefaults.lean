import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit defaultInputs where
end

noctium_contract ImplicitDefaults where
  cell amount : UInt 16
  cell enabled : Bool
  counter total
  map seen : UInt 8 => UInt 16
  entry inspect uses defaultInputs where
    read amount as current
    read enabled as flag
    read total as count
    size seen as entries
    return value : UInt 16 := current
    return active : Bool := flag
    return number : UInt 64 := count
    return sizeResult : UInt 64 := entries
  end
end

#guard (ImplicitDefaults.validate Capabilities.source).isOk
#guard match ImplicitDefaults.constructor with
  | some ⟨[], [], [], [], [], [], [], none⟩ => Bool.true
  | _ => Bool.false
