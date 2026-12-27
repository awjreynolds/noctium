import Noctium.Frontend

/-! Seventeen ledger fields, one for each stored form, so that the root is nested.
`tests/compact/StateLayout.compact` is the same contract. The states that Compact writes
are in `runtime/tests/fixtures/state-layout/compact.json`; the Rust test exchanges them. -/

open scoped Noctium

noctium_circuit layoutValues where
  public ready : Bool
  public count : UInt 16
  public index : UInt 64
  public part : UIntRange 1000
  public large : UInt 128
  public tag : Native
  public hash : Bytes32
  public b : Secp256k1Base
  public c : Curve25519Scalar
  public r : Secp256r1Scalar
  public p : Secp256k1Point
  public e : Curve25519Point
  public j : JubjubPoint
end

noctium_circuit layoutKey where
  public ready : Bool
  public count : UInt 16
  public index : UInt 64
end

noctium_contract StateLayout where
  cell flag : Bool
  cell small : UInt 16
  cell share : UIntRange 1000
  cell amount : UInt 128
  cell plain : Native
  cell digest : Bytes32
  cell base : Secp256k1Base
  cell scalar : Curve25519Scalar
  cell point : Secp256k1Point
  cell edwards : Curve25519Point
  cell embedded : JubjubPoint
  cell record : struct Entry { opened : Bool share : UIntRange 1000 link : JubjubPoint }
  tree byKey : struct Key { ready : Bool count : UInt 16 } => Native
  tree byFlag : Bool => UInt 64 => Secp256r1Scalar
  set members : UInt 16
  list queue : UIntRange 1000
  counter total

  constructor() where
  end

  entry put uses layoutValues where
    write flag := ready
    write small := count
    write share := part
    write amount := large
    write plain := tag
    write digest := hash
    write base := b
    write scalar := c
    write point := p
    write edwards := e
    write embedded := j
    write record := fields(ready, part, j)
    insert byKey[fields(ready, count)] := tag
    insert byFlag[ready] := emptyMap
    insert byFlag[ready][index] := r
    insert members[count]
    pushFront queue := part
    increment total by count
  end

  entry get uses layoutKey where
    read flag as gotFlag
    read small as gotSmall
    read share as gotShare
    read amount as gotAmount
    read plain as gotPlain
    read digest as gotDigest
    read base as gotBase
    read scalar as gotScalar
    read point as gotPoint
    read edwards as gotEdwards
    read embedded as gotEmbedded
    read byKey[fields(ready, count)] as gotKey
    read byFlag[ready][index] as gotNested
    member members[count] as gotMember
    read record as gotRecord
    headOrDefault queue as (headPresent, headValue)
    read total as gotTotal
    return flagOut : Bool := gotFlag
    return smallOut : UInt 16 := gotSmall
    return shareOut : UIntRange 1000 := gotShare
    return amountOut : UInt 128 := gotAmount
    return plainOut : Native := gotPlain
    return digestOut : Bytes32 := gotDigest
    return baseOut : Secp256k1Base := gotBase
    return scalarOut : Curve25519Scalar := gotScalar
    return pointOut : Secp256k1Point := gotPoint
    return edwardsOut : Curve25519Point := gotEdwards
    return embeddedOut : JubjubPoint := gotEmbedded
    return openedOut : Bool := gotRecord_opened
    return partOut : UIntRange 1000 := gotRecord_share
    return linkOut : JubjubPoint := gotRecord_link
    return keyOut : Native := gotKey
    return nestedOut : Secp256r1Scalar := gotNested
    return memberOut : Bool := gotMember
    returnMaybe headOut as (headPresent, headValue)
    return totalOut : UInt 64 := gotTotal
  end

  entry clear uses layoutKey where
    remove byFlag[ready][index]
    remove byKey[fields(ready, count)]
    remove members[count]
    popFront queue
    decrement total by count
    reset flag
    reset digest
  end
end
