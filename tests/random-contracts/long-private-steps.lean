import Noctium.Frontend
open scoped Noctium

noctium_function f0(x : UInt 16) : UInt 8 where
  return 3
end

noctium_function f1(x : UInt 16) : UInt 8 with f0 where
  let y : UInt 8 := 1
  return f0(y)
end

noctium_function f2(x : UInt 16) : UInt 8 with f1 where
  let y : UInt 8 := 1
  return f1(y)
end

noctium_function f3(x : UInt 16) : UInt 8 with f2 where
  let y : UInt 8 := 1
  return f2(y)
end

noctium_function f4(x : UInt 16) : UInt 8 with f3 where
  let y : UInt 8 := 1
  return f3(y)
end

noctium_function f5(x : UInt 16) : UInt 8 with f4 where
  let y : UInt 8 := 1
  return f4(y)
end

noctium_function f6(x : UInt 16) : UInt 8 with f5 where
  let y : UInt 8 := 1
  return f5(y)
end

noctium_function f7(x : UInt 16) : UInt 8 with f6 where
  let y : UInt 8 := 1
  return f6(y)
end

noctium_witness_circuit Inputs0 where
  private a0 : Native
  for i in 0 ..< 90 do
    let x := a0
  end
  output o0 : Native := disclose(a0)
end

noctium_witness_circuit Inputs1 where
  private a0 : UInt 8
  for i in 0 ..< 90 do
    assert disclose(a0 != 200), "no"
  end
  output o0 : UInt 8 := disclose(a0)
end

noctium_witness_circuit Inputs2 with f7 where
  private a0 : UInt 8
  let r : UInt 8 := f7(a0)
  output o0 : UInt 8 := disclose(r)
end

noctium_contract Subject where
  counter f0
  entry e0 uses Inputs0 where
    increment f0 by 1
  end
  entry e1 uses Inputs1 where
    increment f0 by 1
  end
  entry e2 uses Inputs2 where
    increment f0 by 1
  end
end
