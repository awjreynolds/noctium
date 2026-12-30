import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs0 where
  public a0 : UInt 8
end

noctium_contract Subject where
  map f0 : UInt 8 => UInt 8
  entry e0 uses Inputs0 where
    member f0[a0] as known0
    when known0 read f0[a0] as r1
  end
end
