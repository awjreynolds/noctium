import Noctium.Frontend

open scoped Noctium
open Noctium

/-! Small calls whose inputs, ledger reads and results sit at the limits of their types.
`runtime/tests/constraint_limits.rs` moves each value across its limit. No call returns a value that
the test changes, so only the limit itself can refuse the change. -/

private def scalarWire : Helpers.Wire.Codec := {
  payload := .structure "ConstraintLimits.Record"
  frameBytes := 32
  composites := {structures := [
    {id := "ConstraintLimits.Record", fields := [{name := "scalar", type := .scalar .jubjubScalar}]}
  ]}
}

noctium_circuit limitInputs where
  private private254 : UIntRange 255
  private private1000 : UIntRange 1001
  private private8 : UInt 8
  private private248 : UInt 248
  private private0 : UIntRange 1
  private privateBool : Bool
  public public254 : UIntRange 255
  public public1000 : UIntRange 1001
  public public8 : UInt 8
  public public248 : UInt 248
  public public0 : UIntRange 1
  public publicBool : Bool
end

noctium_circuit limitReads where
end

noctium_circuit limitScalars where
  private privateScalar : JubjubScalar
  public publicScalar : JubjubScalar
end

noctium_witness_circuit limitRecord using scalarWire where
  private record : Payload scalarWire
  let {scalar := value} := record
  output point : JubjubPoint := disclose(jubjubMulGenerator(value))
end

noctium_circuit limitDecoded where
  public decoded254 : Bytes 2
  public decoded1000 : Bytes 2
  public decoded8 : Bytes 2
  public decoded248 : Bytes 32
  public decodedNative : Bytes 33
  let number254 : UIntRange 255 := fromBytes(UIntRange 255, decoded254)
  let number1000 : UIntRange 1001 := fromBytes(UIntRange 1001, decoded1000)
  let number8 : UInt 8 := fromBytes(UInt 8, decoded8)
  let number248 : UInt 248 := fromBytes(UInt 248, decoded248)
  let native : Native := fromBytes(Native, decodedNative)
end

noctium_circuit limitDifference where
  public left : UInt 8
  public right : UInt 8
  let difference : UInt 8 := sub(left, right)
  let narrowSum : UInt 8 := cast(UInt 8, add(left, right))
end

noctium_circuit limitBareNumber where
  public value : UInt 8
  let less : UInt 8 := sub(value, 1)
end

noctium_contract ConstraintLimits where
  cell stored254 : UIntRange 255
  cell stored1000 : UIntRange 1001
  cell stored8 : UInt 8
  cell stored248 : UInt 248
  cell stored0 : UIntRange 1
  cell storedBool : Bool
  cell storedBytes : Bytes 2
  cell storedScalar : JubjubScalar
  entry inputs uses limitInputs where
  end
  entry reads uses limitReads where
    read stored254 as read254
    read stored1000 as read1000
    read stored8 as read8
    read stored248 as read248
    read stored0 as read0
    read storedBool as readBool
    read storedBytes as readBytes
    read storedScalar as readScalar
  end
  entry scalars uses limitScalars where
  end
  entry record uses limitRecord where
    return result : JubjubPoint := point
  end
  entry decoded uses limitDecoded where
  end
  entry difference uses limitDifference where
  end
  entry bareNumber uses limitBareNumber where
  end
end
