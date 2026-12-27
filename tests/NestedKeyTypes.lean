import Noctium.Frontend
open scoped Noctium

noctium_uint_type Age := UInt 8

noctium_circuit keyed where
  public age : Age
  public key : UInt 8
end

/-- @ +4:26...29
error: nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (positions := true) in
noctium_contract CounterKey where
  tree counts : UInt 8 => UInt 8 => Counter
  entry bump uses keyed where
    increment counts[key][age] by 1
  end
end

/-- @ +4:20...23
error: nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (positions := true) in
noctium_contract ListKey where
  tree items : UInt 8 => UInt 8 => List UInt 8
  entry push uses keyed where
    pushFront items[age][key] := key
  end
end

noctium_contract CastKeys where
  tree counts : UInt 8 => UInt 8 => Counter
  tree items : UInt 8 => UInt 8 => List UInt 8
  entry bump uses keyed where
    increment counts[key][cast(UInt 8, age)] by 1
    pushFront items[cast(UInt 8, age)][key] := key
  end
end
