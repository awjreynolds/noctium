import Noctium.Frontend

open scoped Noctium

noctium_circuit readConfig where
  public active : Bool
end

/-- warning: contract 'MissingConfig' reads cell 'route', but no constructor initializes it and no entrypoint writes it. Fresh deployments keep the default value. -/
#guard_msgs in
noctium_contract MissingConfig where
  cell route : Bytes32
  cell enabled : Bool
  constructor(enabled : Bool) where initialize enabled := enabled end
  entry inspect uses readConfig where
    when active read route as target
    read enabled as flag
    return address : Bytes32 := target
    return ready : Bool := flag
  end
  entry again uses readConfig where
    read route as target
    return address : Bytes32 := target
  end
end

#guard_msgs in
noctium_contract MutableConfig where
  cell amount : UInt 8
  counter total
  entry inspect uses readConfig where
    read amount as current
    read total as count
    return result : UInt 8 := current
    return seen : UInt 64 := count
  end
  entry update uses readConfig where
    when active write amount := 1
  end
end
