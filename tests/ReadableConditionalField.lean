import Noctium.Frontend

open scoped Noctium

noctium_witness_circuit fieldFirstConditional where
  public choice : Bool
  public small : UInt 8
  public large : Native
  let chosen := if choice then large else cast(Native, small)
  output selected : Native := disclose(chosen)
end

noctium_witness_circuit uintFirstConditional where
  public choice : Bool
  public small : UInt 8
  public large : Native
  let chosen := ite(choice, cast(Native, small), large)
  output selected : Native := disclose(chosen)
end

noctium_witness_circuit uintWideningConditional where
  public choice : Bool
  public small : UInt 8
  public wide : UInt 16
  let chosen := if choice then small else wide
  output selected : UInt 16 := disclose(chosen)
end

noctium_witness_circuit eagerSelectAndArithmetic where
  public choice : Bool
  public small : UInt 8
  public large : Native
  let chosen := select(choice, small, large)
  let sum := add(small, large)
  output selected : Native := disclose(chosen)
  output total : Native := disclose(sum)
end

noctium_contract ReadableConditionalField where
  entry fieldFirst uses fieldFirstConditional where
    return result : Native := selected
  end
  entry uintFirst uses uintFirstConditional where
    return result : Native := selected
  end
end
