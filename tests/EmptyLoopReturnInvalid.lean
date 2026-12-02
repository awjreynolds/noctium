import Noctium.Frontend

open scoped Noctium

noctium_witness_circuit emptyLoopReturnInvalid where
  public value : Native
  for i in 2 ..< 2 do
    if eq(value, 7) then
      return 9
    end
  end
  output checked : Native := value
end
