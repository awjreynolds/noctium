import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs where
end

noctium_circuit Divisor where
  public divisor : Native
end

noctium_contract Subject where
  tree nested : UInt 8 => UInt 8 => UInt 8
  list queue : UInt 8
  cell quotient : Native
  entry erase uses Inputs where
    remove nested[0][0]
    head queue as front
  end
  entry divide uses Divisor where
    remove nested[0][0]
    write quotient := inv(divisor)
  end
end
