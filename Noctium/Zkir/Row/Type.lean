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

inductive Row (ω : Type) (ι : Type := Immediate) (ν : Type := U32) where
  | input (lane : Lane) (guard : Option ω) (type : String) (dst : String)
  | constant (type : String) (encoding : List ι) (dst : String)
  | copy (a : ω) (dst : String)
  | add (a b : ω) (dst : String)
  | mul (a b : ω) (dst : String)
  | neg (a : ω) (dst : String)
  | inv (a : ω) (dst : String)
  | not (a : ω) (dst : String)
  | testEq (a b : ω) (dst : String)
  | lessThan (a b : ω) (bits : ν) (dst : String)
  | select (bit a b : ω) (dst : String)
  | gate (kind : Gate) (inputs : List ω) (dst : String)
  | assert (a : ω)
  | equal (a b : ω)
  | bits (a : ω) (width : ν)
  | boolean (a : ω)
  | transientHash (inputs : List ω) (dst : String)
  | hashToCurve (inputs : List ω) (dst : String)
  | digest (kind : Digest) (alignment : List Atom) (inputs : List ω) (dst : String)
  | encode (a : ω) (dsts : List String)
  | bytesIntoNatives (a : ω) (dsts : List String)
  | intoCoordinates (a : ω) (dsts : String × String)
  | fromCoordinates (inputs : ω × ω) (dst : String)
  | bytesFromNatives (inputs : List ω) (length : ν) (dst : String)
  | toBytes (a : ω) (dst : String)
  | fromBytes (a : ω) (type : String) (dst : String)
  | reverse (a : ω) (dst : String)
  | slice (a : ω) (start length : ν) (dst : String)
  | nth (a : ω) (index : ν) (dst : String)
  | concat (inputs : List ω) (dst : String)
  | scalarFromNative (a : ω) (dst : String)
  | mulGenerator (scalar : ω) (dst : String)
  | pointMul (a scalar : ω) (dst : String)
  | impact (guard : ω) (inputs : List ω)
  | output (values : List ω)
  deriving Repr, DecidableEq

abbrev WrittenRow := Row String String Nat

def Row.map (operand : ω → ω') (immediate : ι → ι') (number : ν → ν') :
    Row ω ι ν → Row ω' ι' ν'
  | .input lane guard type dst => .input lane (guard.map operand) type dst
  | .constant type encoding dst => .constant type (encoding.map immediate) dst
  | .copy a dst => .copy (operand a) dst
  | .add a b dst => .add (operand a) (operand b) dst
  | .mul a b dst => .mul (operand a) (operand b) dst
  | .neg a dst => .neg (operand a) dst
  | .inv a dst => .inv (operand a) dst
  | .not a dst => .not (operand a) dst
  | .testEq a b dst => .testEq (operand a) (operand b) dst
  | .lessThan a b size dst => .lessThan (operand a) (operand b) (number size) dst
  | .select bit a b dst => .select (operand bit) (operand a) (operand b) dst
  | .gate kind inputs dst => .gate kind (inputs.map operand) dst
  | .assert a => .assert (operand a)
  | .equal a b => .equal (operand a) (operand b)
  | .bits a size => .bits (operand a) (number size)
  | .boolean a => .boolean (operand a)
  | .transientHash inputs dst => .transientHash (inputs.map operand) dst
  | .hashToCurve inputs dst => .hashToCurve (inputs.map operand) dst
  | .digest kind alignment inputs dst => .digest kind alignment (inputs.map operand) dst
  | .encode a dsts => .encode (operand a) dsts
  | .bytesIntoNatives a dsts => .bytesIntoNatives (operand a) dsts
  | .intoCoordinates a dsts => .intoCoordinates (operand a) dsts
  | .fromCoordinates inputs dst => .fromCoordinates (operand inputs.1, operand inputs.2) dst
  | .bytesFromNatives inputs length dst =>
    .bytesFromNatives (inputs.map operand) (number length) dst
  | .toBytes a dst => .toBytes (operand a) dst
  | .fromBytes a type dst => .fromBytes (operand a) type dst
  | .reverse a dst => .reverse (operand a) dst
  | .slice a start length dst => .slice (operand a) (number start) (number length) dst
  | .nth a index dst => .nth (operand a) (number index) dst
  | .concat inputs dst => .concat (inputs.map operand) dst
  | .scalarFromNative a dst => .scalarFromNative (operand a) dst
  | .mulGenerator scalar dst => .mulGenerator (operand scalar) dst
  | .pointMul a scalar dst => .pointMul (operand a) (operand scalar) dst
  | .impact guard inputs => .impact (operand guard) (inputs.map operand)
  | .output values => .output (values.map operand)

def Row.outputs : Row ω ι ν → List String
  | .input _ _ _ dst | .constant _ _ dst | .copy _ dst | .add _ _ dst | .mul _ _ dst
  | .neg _ dst | .inv _ dst | .not _ dst | .testEq _ _ dst | .lessThan _ _ _ dst
  | .select _ _ _ dst | .gate _ _ dst | .transientHash _ dst | .hashToCurve _ dst
  | .digest _ _ _ dst | .fromCoordinates _ dst | .bytesFromNatives _ _ dst | .toBytes _ dst
  | .fromBytes _ _ dst | .reverse _ dst | .slice _ _ _ dst | .nth _ _ dst | .concat _ dst
  | .scalarFromNative _ dst | .mulGenerator _ dst | .pointMul _ _ dst => [dst]
  | .encode _ dsts | .bytesIntoNatives _ dsts => dsts
  | .intoCoordinates _ dsts => [dsts.1, dsts.2]
  | .assert _ | .equal _ _ | .bits _ _ | .boolean _ | .impact _ _ | .output _ => []

end Noctium.Zkir
