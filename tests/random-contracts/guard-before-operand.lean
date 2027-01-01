import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs where
  public divisor : Native
  public second : Native
end

noctium_contract Subject where
  counter total
  cell quotient : Native
  entry divide uses Inputs where
    when inv(divisor) == cast(Native, 1) reset total
    write quotient := inv(second)
  end
end
