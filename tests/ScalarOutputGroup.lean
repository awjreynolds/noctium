import Noctium.Frontend
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

namespace ScalarOutputGroup

noctium_witness_circuit grouped where
  public input : Bytes 32
  public factor : Curve25519Scalar
  public enabled : Bool
  assert enabled, "disabled"
  output original : Bytes 32 := input
  output reversed : Bytes 32 := reverseBytes(input)
  output square : Curve25519Scalar := foreignMul(factor, factor)
end

noctium_witness_circuit framed where
  public wire : Bytes 4
  output original : Bytes 4 := wire
  output decoded : UIntRange 257 := deserialize(UIntRange 257, wire)
end

noctium_witness_circuit literalHash where
  let domain : Bytes32 := bytes32("claim:domain")
  output digest : Bytes32 := persistentHashVector32([domain])
end

noctium_witness_circuit empty where
  public enabled : Bool
end

noctium_witness_circuit checked where
  public enabled : Bool
  assert enabled, "disabled"
end

#guard grouped.outputs.map (·.name) == ["original", "reversed", "square"]
#guard grouped.outputs.map (·.ty) ==
  [.bytes 32, .bytes 32, .foreign (.scalar .curve25519)]
#guard grouped.constraints.length == 1
#guard empty.constraints.isEmpty
#guard checked.constraints.length == 1

#guard match grouped.__program.exports with
  | [exported] =>
    let swapped := {exported with scalarReturnBindings := exported.scalarReturnBindings.reverse}
    match Helpers.compile {grouped.__program with exports := [swapped]} exported.name with
    | .error diagnostic => diagnostic.message == "scalar byte output order mismatch"
    | .ok _ => Bool.false
  | _ => Bool.false

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

#guard (checked.run context [("enabled", .bool Bool.true)]).isOk
#guard match (checked.run context [("enabled", .bool Bool.false)]) with
  | .error message => message == "circuit constraint failed"
  | .ok _ => Bool.false

#guard match grouped.run context [("input", .bytes 32 (List.range 32)),
    ("factor", .foreignScalar .curve25519 7), ("enabled", .bool Bool.true)] with
  | .ok outputs => outputs == [("original", .bytes 32 (List.range 32)),
      ("reversed", .bytes 32 (List.range 32).reverse), ("square", .foreignScalar .curve25519 49)]
  | .error _ => Bool.false

private def opCount (circuit : Circuit) (opcode : String) : Nat := Id.run do
  let .ok json := Backend.Zkir.lowerCircuit circuit | return 99999
  let .ok instructions := json.getObjVal? "instructions" >>= Lean.Json.getArr? | return 99999
  return (instructions.filter fun i => (i.getObjValAs? String "op").toOption == some opcode).size

#guard opCount literalHash "mul" == 0
#guard opCount literalHash "persistent_hash" == 1
#guard opCount checked "assert" == opCount empty "assert" + 1
#guard opCount grouped "from_bytes" == 0
#guard opCount grouped "test_eq" == 0

#guard opCount framed "less_than" == 1
#guard (framed.run context [("wire", .bytes 4 [0, 0, 0, 1])]).isOk
#guard match (framed.run context [("wire", .bytes 4 [0, 0, 1, 1])]) with
  | .error message => message == "scalar conversion exceeds unsigned bound"
  | .ok _ => Bool.false

noctium_witness observe(input : Bytes 32) : Unit

noctium_witness_circuit observed where
  public input : Bytes 32
  public factor : Curve25519Scalar
  public enabled : Bool
  assert enabled, "disabled"
  let observation := witness observe(input)
  output original : Bytes 32 := input
  output reversed : Bytes 32 := reverseBytes(input)
  output square : Curve25519Scalar := foreignMul(factor, factor)
end

#guard observed.outputs.map (·.name) == grouped.outputs.map (·.name)
#guard observed.outputs.map (·.ty) == grouped.outputs.map (·.ty)

#guard match Backend.Zkir.lowerCircuit observed, Backend.Zkir.lowerCircuit grouped with
  | .ok left, .ok right =>
    match left.getObjVal? "instructions" >>= Lean.Json.getArr?,
        right.getObjVal? "instructions" >>= Lean.Json.getArr? with
    | .ok a, .ok b => a.size == b.size
    | _, _ => Bool.false
  | _, _ => Bool.false

noctium_witness_circuit recordPair where
  public input : Bytes 32
  output result.left : Native := 1
  output result.right : Native := 2
end

noctium_witness_circuit observedRecordPair where
  public input : Bytes 32
  let observation := witness observe(input)
  output result.left : Native := 1
  output result.right : Native := 2
end

#guard [recordPair, observedRecordPair].all fun circuit =>
  circuit.outputs.map (·.name) == ["result.left", "result.right"] &&
    circuit.outputs.map (·.ty) == [.native, .native]

end ScalarOutputGroup
