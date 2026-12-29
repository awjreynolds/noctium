import Noctium.Frontend
open scoped Noctium

noctium_function helper(x0 : UInt 8,
      x1 : UInt 8) : UInt 8 where
  return x0
end

noctium_witness_circuit Inputs0 with helper where
  public a0 : UInt 8
  public a1 : UInt 8
  let v4 : Native := cast(Native, fold(false, [vector(false, false, false)], fun total2 item3 => item3))
  let v5 : UIntRange 1 := elementAt(vector(cast(UIntRange 1, a0)), 0)
end

noctium_contract Subject where
  cell f0 : UIntRange 200
  set f1 : UInt 8
  constructor() where
    initialize f0 := 0
  end
  entry e0 uses Inputs0 where
    read f0 as r6
  end
end
