import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_witness_circuit nonbinaryUintConditional where
  public choice : Bool
  public small : UIntRange 7
  public wide : UIntRange 10
  let chosen := if choice then small else wide
  output selected : UIntRange 10 := disclose(chosen)
end

noctium_contract NonbinaryUintConditional where
  entry choose uses nonbinaryUintConditional where
    return result : UIntRange 10 := selected
  end
end
