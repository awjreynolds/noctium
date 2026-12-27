import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit skippedReadInputs where
  public enabled : Bool
end

noctium_contract SkippedReads where
  map natives : Native => Native
  map flags : Native => Bool
  map counts : Native => UInt 64
  map shortBytes : Native => Bytes 1
  map longBytes : Native => Bytes 33
  map jubjubScalars : Native => JubjubScalar
  map jubjubPoints : Native => JubjubPoint
  map secpBases : Native => Secp256k1Base
  map secpScalars : Native => Secp256k1Scalar
  map secpPoints : Native => Secp256k1Point
  map p256Bases : Native => Secp256r1Base
  map p256Scalars : Native => Secp256r1Scalar
  map p256Points : Native => Secp256r1Point
  map edwardsBases : Native => Curve25519Base
  map edwardsScalars : Native => Curve25519Scalar
  map edwardsPoints : Native => Curve25519Point
  tree records : Native => struct Entry {
    amount : Native
    flag : Bool
    count : UInt 64
    payload : Bytes 33
    holder : JubjubPoint
  }
  tree nested : Native => Native => struct Entry {
    amount : Native
    flag : Bool
    count : UInt 64
    payload : Bytes 33
    holder : JubjubPoint
  }
  entry inspect uses skippedReadInputs where
    when enabled read natives[1] as nativeRead
    when enabled read flags[1] as flagRead
    when enabled read counts[1] as countRead
    when enabled read shortBytes[1] as shortRead
    when enabled read longBytes[1] as longRead
    when enabled read jubjubScalars[1] as jubjubScalarRead
    when enabled read jubjubPoints[1] as jubjubPointRead
    when enabled read secpBases[1] as secpBaseRead
    when enabled read secpScalars[1] as secpScalarRead
    when enabled read secpPoints[1] as secpPointRead
    when enabled read p256Bases[1] as p256BaseRead
    when enabled read p256Scalars[1] as p256ScalarRead
    when enabled read p256Points[1] as p256PointRead
    when enabled read edwardsBases[1] as edwardsBaseRead
    when enabled read edwardsScalars[1] as edwardsScalarRead
    when enabled read edwardsPoints[1] as edwardsPointRead
    when enabled read records[1] as recordRead
    when enabled read nested[1][2] as nestedRead
    return nativeResult : Native := disclose(nativeRead)
    return flagResult : Bool := disclose(flagRead)
    return countResult : UInt 64 := disclose(countRead)
    return shortResult : Bytes 1 := disclose(shortRead)
    return longResult : Bytes 33 := disclose(longRead)
    return jubjubScalarResult : JubjubScalar := disclose(jubjubScalarRead)
    return jubjubPointResult : JubjubPoint := disclose(jubjubPointRead)
    return secpBaseResult : Secp256k1Base := disclose(secpBaseRead)
    return secpScalarResult : Secp256k1Scalar := disclose(secpScalarRead)
    return secpPointResult : Secp256k1Point := disclose(secpPointRead)
    return p256BaseResult : Secp256r1Base := disclose(p256BaseRead)
    return p256ScalarResult : Secp256r1Scalar := disclose(p256ScalarRead)
    return p256PointResult : Secp256r1Point := disclose(p256PointRead)
    return edwardsBaseResult : Curve25519Base := disclose(edwardsBaseRead)
    return edwardsScalarResult : Curve25519Scalar := disclose(edwardsScalarRead)
    return edwardsPointResult : Curve25519Point := disclose(edwardsPointRead)
    return recordAmount : Native := disclose(recordRead_amount)
    return recordFlag : Bool := disclose(recordRead_flag)
    return recordCount : UInt 64 := disclose(recordRead_count)
    return recordPayload : Bytes 33 := disclose(recordRead_payload)
    return recordHolder : JubjubPoint := disclose(recordRead_holder)
    return nestedAmount : Native := disclose(nestedRead_amount)
    return nestedFlag : Bool := disclose(nestedRead_flag)
    return nestedCount : UInt 64 := disclose(nestedRead_count)
    return nestedPayload : Bytes 33 := disclose(nestedRead_payload)
    return nestedHolder : JubjubPoint := disclose(nestedRead_holder)
  end
end

#guard SkippedReads.entrypoints.all fun operation =>
  (Backend.Zkir.lowerEntrypoint SkippedReads.state operation).isOk
