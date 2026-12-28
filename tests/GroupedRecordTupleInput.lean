import Noctium.Compile.Witness
import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace GroupedRecordTupleInput

private def recordWire : Helpers.Wire.Codec := {
  payload := .structure "GroupedRecordTupleInput.Packet"
  frameBytes := 3
  composites := {structures := [{
    id := "GroupedRecordTupleInput.Packet"
    fields := [
      {name := "enabled", type := .scalar .bool},
      {name := "values", type := .vector 2 (.scalar (.uint 255))}
    ]
  }]}
}

private def tupleWire : Helpers.Wire.Codec := {
  payload := .tuple [recordWire.payload, .scalar (.uint 255)]
  frameBytes := 4
  composites := recordWire.composites
}

noctium_witness_circuit compare using recordWire, tupleWire where
  private pair : Payload tupleWire
  output baseline := default(Payload recordWire)
  output observed := disclose(pair)
end

private def compiledCompare := Noctium.Witness.compile compare.__program
  "noctium.witness-circuit.GroupedRecordTupleInput.compare.v1"

#guard match compiledCompare with
  | .ok compiled =>
      compiled.circuit.inputs.map (fun (x : Input) => x.name) == [
        "pair.0.enabled", "pair.0.values.0", "pair.0.values.1", "pair.1"] &&
      compiled.circuit.outputs.map (fun (x : Output) => x.name) == [
        "result.baseline.enabled", "result.baseline.values.0", "result.baseline.values.1",
        "result.observed.0.enabled", "result.observed.0.values.0",
        "result.observed.0.values.1", "result.observed.1"]
  | .error _ => Bool.false

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by grouped record tuple"
}

#guard match compare.run context [
    ("pair.0.enabled", .native 0), ("pair.0.values.0", .native 0),
    ("pair.0.values.1", .native 0), ("pair.1", .native 0)] with
  | .ok result => result == [
      ("result.baseline.enabled", .native 0), ("result.baseline.values.0", .native 0),
      ("result.baseline.values.1", .native 0), ("result.observed.0.enabled", .native 0),
      ("result.observed.0.values.0", .native 0), ("result.observed.0.values.1", .native 0),
      ("result.observed.1", .native 0)]
  | .error _ => Bool.false

#guard match compare.run context [
    ("pair.0.enabled", .native 1), ("pair.0.values.0", .native 0),
    ("pair.0.values.1", .native 255), ("pair.1", .native 7)] with
  | .ok result => result == [
      ("result.baseline.enabled", .native 0), ("result.baseline.values.0", .native 0),
      ("result.baseline.values.1", .native 0), ("result.observed.0.enabled", .native 1),
      ("result.observed.0.values.0", .native 0), ("result.observed.0.values.1", .native 255),
      ("result.observed.1", .native 7)]
  | .error _ => Bool.false

end GroupedRecordTupleInput

noctium_contract GroupedRecordTupleInput where
  entry compare uses GroupedRecordTupleInput.compare arguments [pair] where
    return baseline
    return observed
  end
end
