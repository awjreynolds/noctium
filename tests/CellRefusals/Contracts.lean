import Noctium.Frontend

open scoped Noctium

noctium_circuit TouchedMapIn where
  private n : UInt 8
end

noctium_contract TouchedMap where
  cell lit : Bool
  map seen : UInt 8 => Bool
  constructor() where
    initialize lit := false
  end
  entry go uses TouchedMapIn where
    read lit as before
    insert seen[disclose(n)] := before
  end
end

noctium_circuit GuardedWriteIn where
end

noctium_contract GuardedWrite where
  cell lit : Bool
  constructor() where
    initialize lit := false
  end
  entry go uses GuardedWriteIn where
    read lit as before
    when before write lit := boolNot(before)
  end
end

noctium_circuit PublicArgumentIn where
  public n : UInt 8
end

noctium_contract PublicArgument where
  cell lit : Bool
  constructor() where
    initialize lit := false
  end
  entry go uses PublicArgumentIn where
    read lit as before
    write lit := boolNot(before)
  end
end

noctium_circuit CircuitOutputIn where
  private n : UInt 8
  output shown : UInt 8 := disclose(n)
end

noctium_contract CircuitOutput where
  cell lit : Bool
  constructor() where
    initialize lit := false
  end
  entry go uses CircuitOutputIn where
    read lit as before
    write lit := boolNot(before)
  end
end

noctium_circuit TwoWritesIn where
end

noctium_contract TwoWrites where
  cell lit : Bool
  constructor() where
    initialize lit := false
  end
  entry go uses TwoWritesIn where
    read lit as before
    write lit := boolNot(before)
    write lit := before
  end
end

noctium_circuit LateReadIn where
end

noctium_contract LateRead where
  cell lit : Bool
  constructor() where
    initialize lit := false
  end
  entry go uses LateReadIn where
    read lit as before
    write lit := boolNot(before)
    read lit as later
    return answer : Bool := later
  end
end

noctium_circuit SixteenIn where
end

noctium_contract Sixteen where
  cell c0 : Bool
  cell c1 : Bool
  cell c2 : Bool
  cell c3 : Bool
  cell c4 : Bool
  cell c5 : Bool
  cell c6 : Bool
  cell c7 : Bool
  cell c8 : Bool
  cell c9 : Bool
  cell c10 : Bool
  cell c11 : Bool
  cell c12 : Bool
  cell c13 : Bool
  cell c14 : Bool
  cell c15 : Bool
  constructor() where
    initialize c0 := false
    initialize c1 := false
    initialize c2 := false
    initialize c3 := false
    initialize c4 := false
    initialize c5 := false
    initialize c6 := false
    initialize c7 := false
    initialize c8 := false
    initialize c9 := false
    initialize c10 := false
    initialize c11 := false
    initialize c12 := false
    initialize c13 := false
    initialize c14 := false
    initialize c15 := false
  end
  entry go uses SixteenIn where
    read c15 as before
    write c15 := boolNot(before)
  end
end
