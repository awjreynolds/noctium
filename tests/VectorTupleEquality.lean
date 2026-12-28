import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace VectorTupleEquality

private def vectorWire : Helpers.Wire.Codec := {
  payload := .vector 2 (.scalar (.uint 255))
  frameBytes := 2
}

private def tupleWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar (.uint 65535)]
  frameBytes := 3
}

private def shortTupleWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255)]
  frameBytes := 1
}

private def boolTupleWire : Helpers.Wire.Codec := {
  payload := .tuple [.scalar (.uint 255), .scalar .bool]
  frameBytes := 2
}

noctium_witness_circuit vectorFirst using vectorWire, tupleWire where
  public left : Payload vectorWire
  private right : Payload tupleWire
  output equalValue : Bool := disclose(eq(left, right))
end

noctium_witness_circuit tupleFirst using tupleWire, vectorWire where
  public left : Payload tupleWire
  private right : Payload vectorWire
  output equalValue : Bool := disclose(eq(left, right))
end

noctium_witness_circuit assigned using vectorWire, tupleWire where
  private left : Payload vectorWire
  private right : Payload tupleWire
  let widened : Payload tupleWire := left
  output equalValue : Bool := disclose(eq(widened, right))
end

#guard (Noctium.Witness.compile vectorFirst.__program
  "noctium.witness-circuit.VectorTupleEquality.vectorFirst.v1").isOk
#guard (Noctium.Witness.compile tupleFirst.__program
  "noctium.witness-circuit.VectorTupleEquality.tupleFirst.v1").isOk

noctium_witness vectorOperand() : Payload vectorWire
noctium_witness tupleOperand() : Payload tupleWire

noctium_witness_circuit witnessVectorFirst using vectorWire, tupleWire where
  output same : Bool := disclose(eq(witness vectorOperand(), witness tupleOperand()))
end

noctium_witness_circuit witnessTupleFirst using tupleWire, vectorWire where
  output same : Bool := disclose(eq(witness tupleOperand(), witness vectorOperand()))
end

#guard
  (Noctium.Witness.compile witnessVectorFirst.__program
    "noctium.witness-circuit.VectorTupleEquality.witnessVectorFirst.v1").toOption.map
    (fun source => source.calls.map (·.name)) ==
      some ["VectorTupleEquality.vectorOperand", "VectorTupleEquality.tupleOperand"]

#guard
  (Noctium.Witness.compile witnessTupleFirst.__program
    "noctium.witness-circuit.VectorTupleEquality.witnessTupleFirst.v1").toOption.map
    (fun source => source.calls.map (·.name)) ==
      some ["VectorTupleEquality.tupleOperand", "VectorTupleEquality.vectorOperand"]

/-- error: eq aggregate operands must have compatible checked types -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsShortTuple using vectorWire, shortTupleWire where
  public left : Payload vectorWire
  public right : Payload shortTupleWire
  output equalValue : Bool := disclose(eq(left, right))
end

/-- error: eq aggregate operands must have compatible checked types -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsBoolElement using vectorWire, boolTupleWire where
  public left : Payload vectorWire
  public right : Payload boolTupleWire
  output equalValue : Bool := disclose(eq(left, right))
end

end VectorTupleEquality

noctium_contract VectorTupleEquality where
  entry vectorFirst uses VectorTupleEquality.vectorFirst where
    return same : Bool := equalValue
  end
  entry tupleFirst uses VectorTupleEquality.tupleFirst where
    return same : Bool := equalValue
  end
  entry assigned uses VectorTupleEquality.assigned where
    return same : Bool := equalValue
  end
end
