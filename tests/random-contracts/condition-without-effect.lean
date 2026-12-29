import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs0 where
  public a0 : UInt 8
  public a1 : UInt 8
end

noctium_contract Subject where
  cell f0 : UInt 8
  entry e0 uses Inputs0 where
    if sub(a0, a1) < 5 then { } else { }
    write f0 := 7
  end
  entry e1 uses Inputs0 where
    if a1 > 0 then {
      if sub(a0, a1) < 5 then {
        let v0 := 1
      } else { }
    } else { }
    write f0 := 7
  end
end
