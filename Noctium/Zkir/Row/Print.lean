import Noctium.Zkir.Row.Type

open Lean

def Noctium.Backend.Zkir.instruction (op : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("op", toJson op) :: fields)

namespace Noctium.Zkir

open Backend.Zkir (instruction)

def Atom.print : Atom → Json
  | .field => Json.mkObj [("tag", "atom"), ("value", Json.mkObj [("tag", "field")])]
  | .bytes n => Json.mkObj [("tag", "atom"),
      ("value", Json.mkObj [("tag", "bytes"), ("length", toJson n)])]

def Digest.opcode : Digest → String
  | .persistent => "persistent_hash" | .sha512 => "sha512" | .keccak256 => "keccak256"
def Gate.opcode : Gate → String | .and => "and" | .or => "or" | .xor => "xor"
def Lane.opcode : Lane → String | .publicLane => "public_input" | .privateLane => "private_input"

def Row.name : Row ω ι ν → String
  | .input lane .. => lane.opcode
  | .constant .. => "load_constant"
  | .copy .. => "copy"
  | .add .. => "add"
  | .mul .. => "mul"
  | .neg .. => "neg"
  | .inv .. => "inv"
  | .not .. => "not"
  | .testEq .. => "test_eq"
  | .lessThan .. => "less_than"
  | .select .. => "cond_select"
  | .gate kind .. => kind.opcode
  | .assert .. => "assert"
  | .equal .. => "constrain_eq"
  | .bits .. => "constrain_bits"
  | .boolean .. => "constrain_to_boolean"
  | .transientHash .. => "transient_hash"
  | .hashToCurve .. => "hash_to_curve"
  | .digest kind .. => kind.opcode
  | .encode .. => "encode"
  | .bytesIntoNatives .. => "bytes_into_natives"
  | .intoCoordinates .. => "into_coordinates"
  | .fromCoordinates .. => "from_coordinates"
  | .bytesFromNatives .. => "bytes_from_natives"
  | .toBytes .. => "to_bytes"
  | .fromBytes .. => "from_bytes"
  | .reverse .. => "reverse"
  | .slice .. => "slice"
  | .nth .. => "nth"
  | .concat .. => "concat"
  | .scalarFromNative .. => "jubjub_scalar_from_native"
  | .mulGenerator .. => "ec_mul_generator"
  | .pointMul .. => "ec_mul"
  | .impact .. => "impact"
  | .output .. => "output"

def Row.fields : WrittenRow → List (String × Json)
  | .input _ guard type dst =>
    [("guard", guard.elim .null toJson), ("type", toJson type), ("output", toJson dst)]
  | .constant type encoding dst =>
    [("type", toJson type), ("encoding", toJson encoding), ("output", toJson dst)]
  | .copy a dst => [("val", toJson a), ("output", toJson dst)]
  | .add a b dst => [("a", toJson a), ("b", toJson b), ("output", toJson dst)]
  | .mul a b dst => [("a", toJson a), ("b", toJson b), ("output", toJson dst)]
  | .neg a dst => [("a", toJson a), ("output", toJson dst)]
  | .inv a dst => [("a", toJson a), ("output", toJson dst)]
  | .not a dst => [("a", toJson a), ("output", toJson dst)]
  | .testEq a b dst => [("a", toJson a), ("b", toJson b), ("output", toJson dst)]
  | .lessThan a b width dst =>
    [("a", toJson a), ("b", toJson b), ("bits", toJson width), ("output", toJson dst)]
  | .select bit a b dst =>
    [("bit", toJson bit), ("a", toJson a), ("b", toJson b), ("output", toJson dst)]
  | .gate _ inputs dst => [("inputs", toJson inputs), ("output", toJson dst)]
  | .assert a => [("cond", toJson a)]
  | .equal a b => [("a", toJson a), ("b", toJson b)]
  | .bits a width => [("val", toJson a), ("bits", toJson width)]
  | .boolean a => [("val", toJson a)]
  | .transientHash inputs dst => [("inputs", toJson inputs), ("output", toJson dst)]
  | .hashToCurve inputs dst => [("inputs", toJson inputs), ("output", toJson dst)]
  | .digest _ alignment inputs dst =>
    [("alignment", toJson (alignment.map Atom.print)), ("inputs", toJson inputs),
      ("output", toJson dst)]
  | .encode a dsts => [("input", toJson a), ("outputs", toJson dsts)]
  | .bytesIntoNatives a dsts => [("bytes", toJson a), ("outputs", toJson dsts)]
  | .intoCoordinates a dsts => [("point", toJson a), ("outputs", toJson [dsts.1, dsts.2])]
  | .fromCoordinates inputs dst => [("inputs", toJson [inputs.1, inputs.2]), ("output", toJson dst)]
  | .bytesFromNatives inputs length dst =>
    [("inputs", toJson inputs), ("len", toJson length), ("output", toJson dst)]
  | .toBytes a dst => [("input", toJson a), ("output", toJson dst)]
  | .fromBytes a type dst => [("bytes", toJson a), ("type", toJson type), ("output", toJson dst)]
  | .reverse a dst => [("bytes", toJson a), ("output", toJson dst)]
  | .slice a start length dst =>
    [("bytes", toJson a), ("start", toJson start), ("len", toJson length), ("output", toJson dst)]
  | .nth a index dst => [("bytes", toJson a), ("index", toJson index), ("output", toJson dst)]
  | .concat inputs dst => [("inputs", toJson inputs), ("output", toJson dst)]
  | .scalarFromNative a dst => [("native", toJson a), ("output", toJson dst)]
  | .mulGenerator scalar dst => [("scalar", toJson scalar), ("output", toJson dst)]
  | .pointMul a scalar dst => [("a", toJson a), ("scalar", toJson scalar), ("output", toJson dst)]
  | .impact guard inputs => [("guard", toJson guard), ("inputs", toJson inputs)]
  | .output values => [("vals", toJson values)]

def Row.write (row : WrittenRow) : Json := instruction row.name row.fields

def Row.print (text : ω → String) (row : Row ω) : Json :=
  (row.map text Immediate.text Fin.val).write

end Noctium.Zkir
