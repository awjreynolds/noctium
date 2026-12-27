import Noctium.Frontend

open scoped Noctium

noctium_circuit valueInput where
  public next : UInt 64
end

noctium_contract StoredValue where
  cell value : Native
  entry store uses valueInput where
    write value := cast(Native, next)
  end
end
