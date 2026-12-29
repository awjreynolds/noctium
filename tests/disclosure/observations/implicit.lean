import Noctium
open scoped Noctium

noctium_witness_circuit lookup where
  public first : Native
  private position : UInt 8
  let unused := elementAt(vector(first, 5, 6), disclose(position))
end

noctium_circuit inverse where
  private secret : Native
  let unused : Native := inv(secret)
end

noctium_circuit point where
  private x : Native
  private y : Native
  let unused : JubjubPoint := jubjubFromCoordinates(x, y)
end

noctium_contract Implicit where
  cell total : Native
  entry index uses lookup where
    write total := 1
  end
  entry invert uses inverse where
    write total := 2
  end
  entry decodePoint uses point where
    write total := 3
  end
end
