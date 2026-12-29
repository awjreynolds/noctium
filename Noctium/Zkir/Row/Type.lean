import Noctium.Zkir.Row.Operand

namespace Noctium.Zkir

inductive Atom where
  | field
  | bytes (length : Nat)
  deriving Repr, DecidableEq

inductive Gate where | and | or | xor deriving Repr, DecidableEq
inductive Digest where | persistent | sha512 | keccak256 deriving Repr, DecidableEq
inductive Lane where | publicLane | privateLane deriving Repr, DecidableEq

abbrev U32 := Fin (2 ^ 32)

inductive Row (ω : Type) where
  | input (lane : Lane) (guard : Option ω) (type : String) (dst : String)
  | constant (type : String) (encoding : List Immediate) (dst : String)
  | copy (a : ω) (dst : String)
  | add (a b : ω) (dst : String)
  | mul (a b : ω) (dst : String)
  | neg (a : ω) (dst : String)
  | inv (a : ω) (dst : String)
  | not (a : ω) (dst : String)
  | testEq (a b : ω) (dst : String)
  | lessThan (a b : ω) (bits : U32) (dst : String)
  | select (bit a b : ω) (dst : String)
  | gate (kind : Gate) (inputs : List ω) (dst : String)
  | assert (a : ω)
  | equal (a b : ω)
  | bits (a : ω) (width : U32)
  | boolean (a : ω)
  | transientHash (inputs : List ω) (dst : String)
  | hashToCurve (inputs : List ω) (dst : String)
  | digest (kind : Digest) (alignment : List Atom) (inputs : List ω) (dst : String)
  | encode (a : ω) (dsts : List String)
  | bytesIntoNatives (a : ω) (dsts : List String)
  | intoCoordinates (a : ω) (dsts : String × String)
  | fromCoordinates (inputs : ω × ω) (dst : String)
  | bytesFromNatives (inputs : List ω) (length : U32) (dst : String)
  | toBytes (a : ω) (dst : String)
  | fromBytes (a : ω) (type : String) (dst : String)
  | reverse (a : ω) (dst : String)
  | slice (a : ω) (start length : U32) (dst : String)
  | nth (a : ω) (index : U32) (dst : String)
  | concat (inputs : List ω) (dst : String)
  | scalarFromNative (a : ω) (dst : String)
  | mulGenerator (scalar : ω) (dst : String)
  | pointMul (a scalar : ω) (dst : String)
  | impact (guard : ω) (inputs : List ω)
  | output (values : List ω)
  deriving Repr, DecidableEq

end Noctium.Zkir
