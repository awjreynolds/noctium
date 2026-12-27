import Noctium.Wire
import Noctium.Semantics

open Noctium

namespace StrictDeserialize

private def checkDecode (type : Ty) (bytes : List Nat) (expected : Option String := none) : Bool := Id.run do
  let some codec := Wire.scalarCodec type | return false
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  return match (codec.deserialize (.bytesLiteral bytes.length bytes)).eval ctx [] with
    | .ok _ => expected.isNone
    | .error message => expected == some message

private def frame (value : Nat) : List Nat :=
  [0, 0] ++ (List.range 32).map fun i => value / 256 ^ i % 256

#guard checkDecode .bool [0, 0, 1, 0]
#guard checkDecode .bool [0, 0, 2, 0] (some "scalar conversion exceeds unsigned bound")
#guard checkDecode .bool [0, 0, 1, 1] (some "helper assertion failed")
#guard checkDecode (.uint 300) [0, 0, 45, 1] (some "scalar conversion exceeds unsigned bound")
#guard checkDecode (.uint 300) [0, 0, 44, 1, 0, 0]
#guard checkDecode (.uint 300) [0, 0, 44, 1, 1, 0] (some "helper assertion failed")
#guard checkDecode (.bytes 0) ([0, 0] ++ List.replicate 63 0)
#guard checkDecode (.bytes 0) ([0, 0] ++ List.replicate 62 0 ++ [1]) (some "helper assertion failed")
#guard checkDecode (.bytes 1) [0, 1, 42] (some "helper assertion failed")
#guard checkDecode (.bytes 1) [1, 0, 42] (some "helper assertion failed")
#guard checkDecode (.bytes 1) [0, 0, 42, 0]
#guard checkDecode (.bytes 1) [0, 0, 42, 1] (some "helper assertion failed")

private def boundary (type : Ty) (order : Nat) : Bool :=
  checkDecode type (frame (order - 1)) && checkDecode type (frame order) (some "helper assertion failed") &&
    checkDecode type (frame 1 ++ [1]) (some "helper assertion failed")

#guard boundary .native Field.modulus
#guard boundary .jubjubScalar Jubjub.scalarOrder
#guard [Foreign.Curve.secp256k1, .secp256r1, .curve25519].all fun curve =>
  boundary (.foreign (.base curve)) curve.baseModulus &&
  boundary (.foreign (.scalar curve)) curve.scalarModulus

end StrictDeserialize
