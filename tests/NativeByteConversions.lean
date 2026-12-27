import Noctium.Frontend

open scoped Noctium

-- Codec outputs deliberately release data. This fixture makes no confidentiality claim.
noctium_circuit byteConversions where
  private native : Native
  private scalar : JubjubScalar
  private point : JubjubPoint
  private nativeRaw : Bytes32
  private scalarRaw : Bytes32
  private pointRaw : Bytes32
  assert eq(fromBytes(Native, toBytes32(native)), native), "check failed: eq(fromBytes(Native, toBytes32(native)), native)"
  assert eq(fromBytes(JubjubScalar, toBytes32(scalar)), scalar), "check failed: eq(fromBytes(JubjubScalar, toBytes32(scalar)), scalar)"
  assert eq(fromBytes(JubjubPoint, toBytes32(point)), point), "check failed: eq(fromBytes(JubjubPoint, toBytes32(point)), point)"
  output nativeValue : Native := disclose(fromBytes(Native, nativeRaw))
  output scalarValue : Native := disclose(jubjubScalarToNative(fromBytes(JubjubScalar, scalarRaw)))
  output x : Native := disclose(jubjubX(fromBytes(JubjubPoint, pointRaw)))
  output y : Native := disclose(jubjubY(fromBytes(JubjubPoint, pointRaw)))
end

noctium_circuit discardedPointDecode where
  private pointRaw : Bytes32
  let unused : JubjubPoint := fromBytes(JubjubPoint, pointRaw)
  output constant : Native := 0
end

noctium_circuit guardedPointDecode where
  private pointRaw : Bytes32
  public enabled : Bool
end

noctium_contract NativeByteConversions where
  cell nativeResult : Native
  cell scalarResult : Native
  cell xResult : Native
  cell yResult : Native
  entry convert uses byteConversions where
    write nativeResult := nativeValue
    write scalarResult := scalarValue
    write xResult := x
    write yResult := y
  end
  entry discard uses discardedPointDecode where
    write nativeResult := constant
  end
  entry guarded uses guardedPointDecode where
    when enabled write xResult := disclose(jubjubX(fromBytes(JubjubPoint, pointRaw)))
    when enabled write yResult := disclose(jubjubY(fromBytes(JubjubPoint, pointRaw)))
  end
end
