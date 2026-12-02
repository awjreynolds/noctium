import Noctium.Frontend

open scoped Noctium

noctium_circuit mixedCurve25519Roles where
  private base : Curve25519Base
  private scalar : Curve25519Scalar
  output mixed : Curve25519Scalar := disclose(foreignAdd(base, scalar))
end
