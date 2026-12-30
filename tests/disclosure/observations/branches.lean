import Noctium
open scoped Noctium

noctium_witness_circuit choose where
  private flag : Bool
  public limit : UInt 32
  public amount : UInt 32
  private wide : UInt 32
  if disclose(flag) then
    let unused := sub(limit, amount)
  else
    let narrow := cast(UInt 8, wide)
  end
  assert cast(UInt 8, wide) <= 9, "small"
end

noctium_circuit branch where
  private choice : Bool
end

noctium_contract Branches where
  cell current : Native
  entry pick uses choose where
    write current := 0
  end
  entry change uses branch where
    if disclose(choice) then {
      write current := 1
    } else {
      write current := 2
    }
  end
end
