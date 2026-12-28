import Noctium.Compile.Witness
import Noctium.Frontend
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit checkedBytes1 where
  public value : Bytes 1
  output decoded : Native := fromBytes(Native, value)
end

noctium_circuit checkedBytes31 where
  public value : Bytes 31
  output decoded : Native := fromBytes(Native, value)
end

noctium_circuit checkedBytes32 where
  public value : Bytes 32
  output decoded : Native := fromBytes(Native, value)
end

noctium_circuit checkedBytes33 where
  public value : Bytes 33
  output decoded : Native := fromBytes(Native, value)
end

noctium_circuit checkedBytes64 where
  public value : Bytes 64
  output decoded : Native := fromBytes(Native, value)
end

noctium_circuit checkedUInt16 where
  public value : Bytes 3
  output decoded : UInt 16 := fromBytes(UInt 16, value)
end

noctium_witness_circuit checkedBytesReadable where
  public value : Bytes 2
  output decoded : UInt 16 := fromBytes(UInt 16, value)
end

noctium_witness_circuit readableChecked where
  public value : Bytes32
  output scalar : JubjubScalar := fromBytes(JubjubScalar, value)
end

noctium_witness_circuit readableReduced where
  public value : Bytes32
  output scalar : JubjubScalar := reduceBytes(JubjubScalar, value)
end

noctium_contract ReadableDecoding where
  entry checked uses readableChecked where
    return decoded : JubjubScalar := scalar
  end
  entry reduced uses readableReduced where
    return decoded : JubjubScalar := scalar
  end
end

noctium_circuit checkedFixedBytesExecution where
  public nativeBytes : Bytes 33
  public uintBytes : Bytes 3
  output nativeDecoded : Native := fromBytes(Native, nativeBytes)
  output uintDecoded : UInt 16 := fromBytes(UInt 16, uintBytes)
end

noctium_contract CheckedFixedBytesDecode where
  entry decode uses checkedFixedBytesExecution where
    return nativeValue : Native := nativeDecoded
    return uintValue : UInt 16 := uintDecoded
  end
end

noctium_circuit creditInputs where
  public account : Native
end

noctium_circuit noteInputs where
  public note : Bytes32
  output account : Native := fromBytes(Native, note)
end

-- A used note is stored as bytes and its credit is found by the decoded value, so a note that has
-- two encodings is paid twice.
noctium_contract UsedNotes where
  set spent : Bytes32
  map credits : Native => UInt 64
  entry credit uses creditInputs where
    insert credits[account] := cast(UInt 64, 50)
  end
  entry pay uses noteInputs where
    member spent[note] as used
    assert eq(used, false), "used must be false"
    insert spent[note]
    read credits[account] as amount
    return paid : UInt 64 := disclose(amount)
  end
end

private def checkedBytesContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by checked byte decoding"
}

private def littleEndian (width value : Nat) : List Nat :=
  (List.range width).map fun index => value / (256 ^ index) % 256

#guard (Noctium.Backend.Zkir.lowerCircuit checkedBytes1).isOk
#guard (Noctium.Backend.Zkir.lowerCircuit checkedBytes31).isOk
#guard (Noctium.Backend.Zkir.lowerCircuit checkedBytes32).isOk
#guard (Noctium.Backend.Zkir.lowerCircuit checkedBytes33).isOk
#guard (Noctium.Backend.Zkir.lowerCircuit checkedBytes64).isOk
#guard (Noctium.Backend.Zkir.lowerCircuit checkedUInt16).isOk
#guard (Noctium.Witness.compile checkedBytesReadable.__program
  "noctium.witness-circuit.checkedBytesReadable.v1").isOk

#guard match checkedBytes1.run checkedBytesContext [("value", .bytes 1 [255])] with
  | .ok [("decoded", .native 255)] => Bool.true
  | _ => Bool.false
#guard match checkedBytes31.run checkedBytesContext
    [("value", .bytes 31 (List.replicate 31 255))] with
  | .ok [("decoded", .native value)] => value == 2 ^ 248 - 1
  | _ => Bool.false
#guard match checkedBytes32.run checkedBytesContext
    [("value", .bytes 32 (littleEndian 32 (Field.modulus - 1)))] with
  | .ok [("decoded", .native value)] => value == Field.modulus - 1
  | _ => Bool.false
#guard match checkedBytes32.run checkedBytesContext
    [("value", .bytes 32 (littleEndian 32 Field.modulus))] with
  | .error _ => Bool.true
  | _ => Bool.false
#guard match (Expr.fromBytes (target := .native)
    (.bytesLiteral 33 (littleEndian 33 Field.modulus))).eval checkedBytesContext [] with
  | .ok 0 => Bool.true
  | _ => Bool.false

#guard match checkedBytes33.run checkedBytesContext
    [("value", .bytes 33 (littleEndian 32 513 ++ [0]))] with
  | .ok [("decoded", .native 513)] => Bool.true
  | _ => Bool.false
#guard match checkedBytes33.run checkedBytesContext
    [("value", .bytes 33 (littleEndian 32 513 ++ [1]))] with
  | .error _ => Bool.true
  | _ => Bool.false
#guard match checkedBytes33.run checkedBytesContext
    [("value", .bytes 33 (littleEndian 32 Field.modulus ++ [0]))] with
  | .error _ => Bool.true
  | _ => Bool.false
#guard match checkedBytes64.run checkedBytesContext
    [("value", .bytes 64 (littleEndian 32 513 ++ List.replicate 32 0))] with
  | .ok [("decoded", .native 513)] => Bool.true
  | _ => Bool.false
#guard match checkedBytes64.run checkedBytesContext
    [("value", .bytes 64 (littleEndian 32 513 ++
      List.replicate 8 0 ++ [1] ++ List.replicate 23 0))] with
  | .error _ => Bool.true
  | _ => Bool.false

#guard match checkedUInt16.run checkedBytesContext [("value", .bytes 3 [255, 255, 0])] with
  | .ok [("decoded", .uint 65535 65535)] => Bool.true
  | _ => Bool.false
#guard match checkedUInt16.run checkedBytesContext [("value", .bytes 3 [0, 0, 1])] with
  | .error _ => Bool.true
  | _ => Bool.false

/-- error: fromBytes requires a byte length from 1 through 1024 -/
#guard_msgs (substring := true) in
noctium_circuit rejectsEmptyCheckedBytes where
  public value : Bytes 0
  output decoded : Native := fromBytes(Native, value)
end

private def decodes (decoder : Except String (Expr (.bytes length) → Expr type)) (value : Nat) :
    _root_.Bool :=
  match decoder with
  | .ok decode =>
    ((decode (.bytesLiteral length (littleEndian length value))).eval checkedBytesContext []).isOk
  | .error _ => Bool.false

private def fieldOrders : List (Ty × Nat) :=
  [(.native, Field.modulus), (.jubjubScalar, Jubjub.scalarOrder)] ++
    [Foreign.Curve.secp256k1, .secp256r1, .curve25519].flatMap fun curve =>
      [(.foreign (.base curve), curve.baseModulus), (.foreign (.scalar curve), curve.scalarModulus)]

-- Every field type accepts order - 1 and refuses order, order + 7 and 2^256 - 1.
#guard fieldOrders.length == 8
#guard fieldOrders.all fun (type, order) => [32, 33, 64].all fun length =>
  let admitted := decodes (Wire.canonicalDecoder type length)
  admitted 0 && admitted (order - 1) &&
    [order, order + 7, 2 ^ 256 - 1].all fun value => !admitted value
#guard fieldOrders.all fun (type, _) => !decodes (Wire.canonicalDecoder type 33) (2 ^ 256)
#guard fieldOrders.all fun (type, order) => [0, order - 1, order, order + 7, 2 ^ 256 - 1].all
  (decodes (Wire.reducingDecoder type 32))
-- A UInt refuses the first value above its maximum.
#guard decodes (Wire.canonicalDecoder (.uint 1000) 2) 1000
#guard !decodes (Wire.canonicalDecoder (.uint 1000) 2) 1001

/-- error: reduceBytes requires Native, JubjubScalar or a foreign base or scalar field -/
#guard_msgs in
noctium_circuit rejectsReducedUInt where
  public value : Bytes 8
  output decoded : UInt 16 := reduceBytes(UInt 16, value)
end

/-- error: reduceBytes requires Native, JubjubScalar or a foreign base or scalar field -/
#guard_msgs in
noctium_circuit rejectsReducedPoint where
  public value : Bytes32
  output decoded : JubjubPoint := reduceBytes(JubjubPoint, value)
end

/-- error: fromBytes requires 32 bytes for JubjubPoint -/
#guard_msgs in
noctium_circuit rejectsShortPoint where
  public value : Bytes 31
  output decoded : JubjubPoint := fromBytes(JubjubPoint, value)
end
