import Noctium
open scoped Noctium

noctium_circuit ageInputs where
  private wide : UInt 32
  private age : UInt 8
  public limit : UInt 8
  let small : UInt 8 := cast(UInt 8, wide)
  assert 18 <= age, "too young"
  assert limit <= 200, "limit too high"
end

noctium_circuit arithmetic where
  private wide : UInt 32
  public limit : UInt 32
  output tag : Native := disclose(poseidon2(5, cast(Native, sub(limit, wide)), 0))
end

noctium_contract Checks where
  cell result : Native
  constructor() where
    initialize result := 0
  end
  entry ageCheck uses ageInputs where
    write result := cast(Native, limit)
  end
  entry narrow uses arithmetic where
    write result := disclose(poseidon2(5, cast(Native, cast(UInt 8, wide)), 0))
  end
  entry difference uses arithmetic where
    write result := disclose(poseidon2(5, cast(Native, sub(limit, wide)), 0))
  end
  entry fromOutput uses arithmetic where
    write result := tag
  end
end
