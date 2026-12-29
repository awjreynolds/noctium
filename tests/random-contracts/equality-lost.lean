import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs0 where
  public a0 : UInt 8
  public a1 : UInt 8
  let v0 : Bool := disclose(a0 < a0)
  let v1 : UIntRange 1 := cast(UIntRange 1, a0)
end

noctium_contract Subject where
  cell f0 : UInt 8
  constructor() where
    initialize f0 := 0
  end
  entry e0 uses Inputs0 where
    read f0 as r2
    read f0 as r3
  end
end
