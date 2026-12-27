import Noctium.Frontend

open scoped Noctium

noctium_witness_circuit emptyLoopReturn where
  public value : Native
  for i in 2 ..< 2 do
    if eq(value, 7) then
      assert eq(i, 0), "i must be 0"
    end
  end
  output checked : Native := value
end

noctium_contract EmptyLoopReturn where
  entry emptyLoopReturn uses emptyLoopReturn where
    return result : Native := checked
  end
end
