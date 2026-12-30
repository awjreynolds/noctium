import Noctium.Frontend

open scoped Noctium

noctium_circuit tallyInputs where
  private secret : UInt 8
end

noctium_contract Tally where
  cell visits : UInt 32
  cell last : UInt 8
  constructor() where
    initialize visits := 0
    initialize last := 0
  end
  entry addOne uses tallyInputs where
    read visits as before
    write visits := cast(UInt 32, add(before, uint(2)))
    write last := disclose(secret)
  end
end
