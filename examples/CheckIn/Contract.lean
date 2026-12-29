import Noctium.Frontend
open scoped Noctium

noctium_circuit visitorInput where
  public number : UInt 16
end

noctium_contract CheckIn where
  cell visitor : UInt 16
  constructor() where
    initialize visitor := 0
  end
  entry arrive uses visitorInput where
    assert uint(1) <= number, "Choose a positive visitor number."
    read visitor as previous
    assert eq(previous, uint(0)), "Already checked in. Read the recorded visitor."
    write visitor := number
  end
end
