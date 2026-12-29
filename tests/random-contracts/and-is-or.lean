import Noctium.Frontend
open scoped Noctium

noctium_function helper(x0 : Bool,
      x1 : Native) : Bool where
  return orElse(true, x0)
end

noctium_witness_circuit Inputs0 with helper where
  public a0 : Native
  public a1 : Native
end

noctium_witness_circuit Inputs1 with helper where
  private a0 : UInt 248
  private a1 : UIntRange 257
  output o0 : UInt 16 := disclose(cast(UInt 16, a1))
end

noctium_contract Subject where
  set f0 : UInt 8
  cell f1 : Native
  set f2 : Bool
  list f3 : struct Row_f3 {
    first : Native
    second : UInt 8
  }
  entry e0 uses Inputs0 where
    for i2 in 1 ..< 2 do
      read f1 as r3
    end
    for i4 in 2 ..< 4 do
      for i5 in 1 ..< 2 do
        when false assert true, "assertion 3"
      end
    end
    length f3 as size6
    pushFront f3 := fields(size6, 0)
    insert f2[false]
  end
  entry e1 uses Inputs1 where
    insert f0[0]
    when boolAnd(let v8 := cast(UIntRange 9223372036854775809, 9223372036854775808) in false, true) write f1 := disclose(let v7 := cast(UInt 1, 1) in cast(Native, a0))
    when false read f1 as r9
    let v10 := cast(UInt 1, 0)
  end
end
