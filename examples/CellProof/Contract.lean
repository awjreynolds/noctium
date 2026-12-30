import Noctium.Frontend

open scoped Noctium

noctium_circuit inspectInputs where
end

noctium_contract Lamp where
  cell lit : Bool
  constructor() where
    initialize lit := false
  end
  entry inspect uses inspectInputs where
    read lit as current
    return answer : Bool := current
  end
end
