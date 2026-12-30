import Noctium
open scoped Noctium

noctium_function shrink(w : UInt 32) : UInt 8 where
  return cast(UInt 8, w)
end

noctium_function checked(w : UInt 32) : UInt 8 with shrink where
  assert w <= 200, "too large"
  return shrink(w)
end

noctium_witness_circuit sizes with checked where
  private wide : UInt 32
  private other : UInt 32
  output small : UInt 8 := disclose(checked(wide))
  output another : UInt 8 := disclose(checked(other))
end

noctium_contract Sizes where
  cell a : UInt 8
  cell b : UInt 8
  entry store uses sizes where
    write a := small
    write b := another
  end
end
