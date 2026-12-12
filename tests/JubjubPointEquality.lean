import Noctium.Frontend

open scoped Noctium

noctium_circuit sameJubjubPoint where
  private leftPoint : JubjubPoint
  private rightPoint : JubjubPoint
  output same : Bool := disclose(eq(leftPoint, rightPoint))
  output isDefault : Bool := disclose(eq(leftPoint, default(JubjubPoint)))
  output origin : JubjubPoint := default(JubjubPoint)
end

noctium_contract JubjubPointEquality where
  entry compare uses sameJubjubPoint where
    return equal : Bool := same
    return atIdentity : Bool := isDefault
    return identity : JubjubPoint := origin
  end
end
