import Noctium.Frontend

open scoped Noctium

noctium_circuit ConstantBytesIn where
end

noctium_contract ConstantBytes where
  cell word : Bytes32
  constructor() where
    initialize word := bytes32("open")
  end
  entry go uses ConstantBytesIn where
    read word as before
    write word := bytes32("closed")
  end
end
