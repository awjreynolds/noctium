import Noctium
open scoped Noctium

noctium_circuit numbers where
  private wide : UInt 32
  public limit : UInt 32
  output tag : UInt 32 := disclose(wide)
end

noctium_contract Numbers where
  cell total : UInt 32
  entry answer uses numbers where
    write total := tag
    return copied : UInt 32 := tag
    return difference : UInt 32 := disclose(sub(limit, wide))
  end
  entry bind uses numbers where
    let little := cast(UInt 8, wide)
    write total := disclose(cast(UInt 32, little))
  end
end
