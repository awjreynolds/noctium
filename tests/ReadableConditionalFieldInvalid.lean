import Noctium.Frontend

open scoped Noctium

noctium_witness_circuit implicitFieldFirst where
  public choice : Bool
  public small : UInt 8
  public large : Native
  let chosen := if choice then large else small
  output selected : Native := disclose(chosen)
end

noctium_witness_circuit implicitUIntFirst where
  public choice : Bool
  public small : UInt 8
  public large : Native
  let chosen := ite(choice, small, large)
  output selected : Native := disclose(chosen)
end
