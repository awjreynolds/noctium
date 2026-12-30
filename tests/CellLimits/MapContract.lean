import Noctium.Frontend

open scoped Noctium

noctium_circuit flipInputs where
end

noctium_circuit rememberInputs where
  private number : UInt 8
end

noctium_contract Lamps where
  cell lit : Bool
  map seen : UInt 8 => Bool
  constructor() where
    initialize lit := false
  end
  entry flip uses flipInputs where
    read lit as before
    write lit := boolNot(before)
  end
  entry remember uses rememberInputs where
    insert seen[disclose(number)] := true
  end
end
