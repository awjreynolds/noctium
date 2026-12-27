import Noctium.Frontend

open scoped Noctium

noctium_witness secret() : Native
noctium_witness randomness() : Native
noctium_witness plaintext() : UInt 128

noctium_witness_circuit encrypt where
  public recipient : JubjubPoint
  let secretField : Native := witness secret()
  let randomnessField : Native := witness randomness()
  let plaintextField : UInt 128 := witness plaintext()
  let secretScalar : JubjubScalar := reduceToJubjubScalar(secretField)
  let randomnessScalar : JubjubScalar := reduceToJubjubScalar(randomnessField)
  let plaintextScalar : JubjubScalar := reduceToJubjubScalar(cast(Native, plaintextField))
  assert eq(jubjubMulGenerator(secretScalar), recipient), "check failed: eq(jubjubMulGenerator(secretScalar), recipient)"
  assert eq(jubjubScalarToNative(secretScalar), secretField), "check failed: eq(jubjubScalarToNative(secretScalar), secretField)"
  assert eq(eq(jubjubScalarToNative(secretScalar), 0), false), "secretScalar must be nonzero"
  assert eq(eq(jubjubScalarToNative(randomnessScalar), 0), false), "randomnessScalar must be nonzero"
  assert eq(eq(recipient, jubjubFromCoordinates(0, 1)), false), "recipient key is the identity"
  let reconstructed : JubjubPoint := jubjubFromCoordinates(jubjubX(recipient), jubjubY(recipient))
  assert eq(reconstructed, recipient), "reconstructed does not match recipient"
  let c1 : JubjubPoint := jubjubMulGenerator(randomnessScalar)
  let messagePoint : JubjubPoint := jubjubMulGenerator(plaintextScalar)
  let c2 : JubjubPoint := jubjubAdd(messagePoint, jubjubMul(recipient, randomnessScalar))
  let decrypted : JubjubPoint := jubjubAdd(c2, jubjubNeg(jubjubMul(c1, secretScalar)))
  assert eq(decrypted, messagePoint), "decrypted does not match messagePoint"
  output c1x : Native := disclose(jubjubX(c1))
  output c1y : Native := disclose(jubjubY(c1))
  output c2x : Native := disclose(jubjubX(c2))
  output c2y : Native := disclose(jubjubY(c2))
end

noctium_contract CurveHelpers where
  cell c1x : Native
  cell c1y : Native
  cell c2x : Native
  cell c2y : Native
  entry encrypt uses encrypt where
    write c1x := c1x
    write c1y := c1y
    write c2x := c2x
    write c2y := c2y
  end
end
