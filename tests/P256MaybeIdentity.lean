import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_witness_circuit p256Options where
  public point : Secp256r1Point
  output presentGenerator := some(point)
  output presentIdentity := some(default(Secp256r1Point))
  output absentIdentity := none(Secp256r1Point)
  output identityPoint : Secp256r1Point := default(Secp256r1Point)
end

noctium_contract P256MaybeIdentity where
  entry inspect uses p256Options where
    return presentGenerator
    return presentIdentity
    return absentIdentity
    return canonicalIdentity : Secp256r1Point := identityPoint
  end
end
