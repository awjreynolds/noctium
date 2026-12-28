import Noctium.Zkir.Row.Type

open Lean

namespace Noctium.Zkir

def Atom.print : Atom → Json
  | .field => Json.mkObj [("tag", "atom"), ("value", Json.mkObj [("tag", "field")])]
  | .bytes n => Json.mkObj [("tag", "atom"),
      ("value", Json.mkObj [("tag", "bytes"), ("length", toJson n)])]

private def instruction (op : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("op", toJson op) :: fields)

private def Digest.opcode : Digest → String
  | .persistent => "persistent_hash" | .sha512 => "sha512" | .keccak256 => "keccak256"
private def Gate.opcode : Gate → String | .and => "and" | .or => "or" | .xor => "xor"
private def Lane.opcode : Lane → String | .publicLane => "public_input" | .privateLane => "private_input"

def Row.print (text : ω → String) : Row ω → Json
  | .input lane guard type dst => instruction lane.opcode
      [("guard", guard.elim .null (toJson ∘ text)), ("type", toJson type), ("output", toJson dst)]
  | .constant type encoding dst => instruction "load_constant"
      [("type", toJson type), ("encoding", toJson (encoding.map Immediate.text)), ("output", toJson dst)]
  | .copy a dst => instruction "copy" [("val", toJson (text a)), ("output", toJson dst)]
  | .add a b dst => instruction "add" [("a", toJson (text a)), ("b", toJson (text b)), ("output", toJson dst)]
  | .mul a b dst => instruction "mul" [("a", toJson (text a)), ("b", toJson (text b)), ("output", toJson dst)]
  | .neg a dst => instruction "neg" [("a", toJson (text a)), ("output", toJson dst)]
  | .inv a dst => instruction "inv" [("a", toJson (text a)), ("output", toJson dst)]
  | .not a dst => instruction "not" [("a", toJson (text a)), ("output", toJson dst)]
  | .testEq a b dst => instruction "test_eq"
      [("a", toJson (text a)), ("b", toJson (text b)), ("output", toJson dst)]
  | .lessThan a b width dst => instruction "less_than"
      [("a", toJson (text a)), ("b", toJson (text b)), ("bits", toJson width.val), ("output", toJson dst)]
  | .select bit a b dst => instruction "cond_select"
      [("bit", toJson (text bit)), ("a", toJson (text a)), ("b", toJson (text b)), ("output", toJson dst)]
  | .gate kind inputs dst => instruction kind.opcode
      [("inputs", toJson (inputs.map text)), ("output", toJson dst)]
  | .assert a => instruction "assert" [("cond", toJson (text a))]
  | .equal a b => instruction "constrain_eq" [("a", toJson (text a)), ("b", toJson (text b))]
  | .bits a width => instruction "constrain_bits" [("val", toJson (text a)), ("bits", toJson width.val)]
  | .boolean a => instruction "constrain_to_boolean" [("val", toJson (text a))]
  | .transientHash inputs dst => instruction "transient_hash"
      [("inputs", toJson (inputs.map text)), ("output", toJson dst)]
  | .hashToCurve inputs dst => instruction "hash_to_curve"
      [("inputs", toJson (inputs.map text)), ("output", toJson dst)]
  | .digest kind alignment inputs dst => instruction kind.opcode
      [("alignment", toJson (alignment.map Atom.print)), ("inputs", toJson (inputs.map text)),
        ("output", toJson dst)]
  | .encode a dsts => instruction "encode" [("input", toJson (text a)), ("outputs", toJson dsts)]
  | .bytesIntoNatives a dsts => instruction "bytes_into_natives"
      [("bytes", toJson (text a)), ("outputs", toJson dsts)]
  | .intoCoordinates a dsts => instruction "into_coordinates"
      [("point", toJson (text a)), ("outputs", toJson [dsts.1, dsts.2])]
  | .fromCoordinates inputs dst => instruction "from_coordinates"
      [("inputs", toJson [text inputs.1, text inputs.2]), ("output", toJson dst)]
  | .bytesFromNatives inputs length dst => instruction "bytes_from_natives"
      [("inputs", toJson (inputs.map text)), ("len", toJson length.val), ("output", toJson dst)]
  | .toBytes a dst => instruction "to_bytes" [("input", toJson (text a)), ("output", toJson dst)]
  | .fromBytes a type dst => instruction "from_bytes"
      [("bytes", toJson (text a)), ("type", toJson type), ("output", toJson dst)]
  | .reverse a dst => instruction "reverse" [("bytes", toJson (text a)), ("output", toJson dst)]
  | .slice a start length dst => instruction "slice"
      [("bytes", toJson (text a)), ("start", toJson start.val), ("len", toJson length.val), ("output", toJson dst)]
  | .nth a index dst => instruction "nth"
      [("bytes", toJson (text a)), ("index", toJson index.val), ("output", toJson dst)]
  | .concat inputs dst => instruction "concat" [("inputs", toJson (inputs.map text)), ("output", toJson dst)]
  | .scalarFromNative a dst => instruction "jubjub_scalar_from_native"
      [("native", toJson (text a)), ("output", toJson dst)]
  | .mulGenerator scalar dst => instruction "ec_mul_generator"
      [("scalar", toJson (text scalar)), ("output", toJson dst)]
  | .pointMul a scalar dst => instruction "ec_mul"
      [("a", toJson (text a)), ("scalar", toJson (text scalar)), ("output", toJson dst)]
  | .impact guard inputs => instruction "impact" [("guard", toJson (text guard)), ("inputs", toJson (inputs.map text))]
  | .output values => instruction "output" [("vals", toJson (values.map text))]

end Noctium.Zkir
