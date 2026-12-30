import Noctium.IR
import Noctium.Zkir.Row.Type
import Noctium.Zkir.Scalar

/-! A row with its wire kinds resolved. ZKIR reuses one operation for fields, points and Bool
values, so the kinds of the earlier wires decide what a row constrains. A Bool wire is zero or one,
and its rows get the field constraints of those two values.

`Row.resolve` refuses a row outside the model. `resolveRows` requires one return row, at the end,
with `arity` values. -/

namespace Noctium.Zkir

open Verification.NativeRelation (Scalar scalar zero one)
open Verification.NativeRelationJson (ensure validIdentifier)

abbrev Arg := Verification.NativeRelation.Operand

inductive Kind where | field | point | exponent | digest | bool deriving Repr, DecidableEq

abbrev Kinds := List (String × Kind)

inductive HashAtom where | field | bytes32 deriving Repr, DecidableEq

def HashAtom.width : HashAtom → Nat
  | .field => 1
  | .bytes32 => 2

inductive Constraint where
  | input (visibility : Visibility) (guard : Option String) (dst : String)
  | boolean (a : Arg)
  | bits (a : Arg) (width : Nat)
  | lessThan (a b : Arg) (width : Nat) (dst : String)
  | add (a b : Arg) (dst : String)
  | mul (a b : Arg) (dst : String)
  | neg (a : Arg) (dst : String)
  | equal (a b : Arg)
  | testEq (a b : Arg) (dst : String)
  | select (bit a b : Arg) (dst : String)
  | assert (a : Arg)
  | impact (guard : Arg) (inputs : List Arg)
  | output (values : List Arg)
  | fromCoordinates (x y : Arg) (dst : String)
  | intoCoordinates (point x y : String)
  | scalarFromNative (a : Arg) (dst : String)
  | mulGenerator (exponent dst : String)
  | pointMul (point exponent dst : String)
  | pointAdd (a b dst : String)
  | pointNeg (a dst : String)
  | pointTest (a b dst : String)
  | poseidon (domain a b : Arg) (dst : String)
  | transientHash (inputs : List Arg) (dst : String)
  | persistentHash (alignment : List HashAtom) (inputs : List Arg) (dst : String)
  | bytesIntoNatives (digest low high : String)
  | toBytes (a dst : String)
  | encode (exponent dst : String)
  deriving Repr, DecidableEq

abbrev Resolved := List Constraint × Kinds

private def unsigned (text : String) (value : Int) : Except String Scalar := do
  ensure (!text.startsWith "-") s!"negative operand '{text}'"
  return scalar value.toNat

namespace Kinds

def define (kinds : Kinds) (kind : Kind) (name : String) : Except String Kinds := do
  ensure (validIdentifier name && (kinds.lookup name).isNone) s!"invalid or repeated wire '{name}'"
  return (name, kind) :: kinds

def wire (kinds : Kinds) (kind : Kind) (a : Operand) : Except String String := do
  let .reference name := a.value | throw s!"expected a wire, found '{a.text}'"
  ensure (kinds.lookup name == some kind) s!"wrong or unknown wire '{name}'"
  return name

def is (kinds : Kinds) (kind : Kind) (a : Operand) : _root_.Bool :=
  match a.value with
  | .reference name => kinds.lookup name == some kind
  | .immediate _ => _root_.Bool.false

def field (kinds : Kinds) (a : Operand) : Except String Arg := do
  match a.value with
  | .immediate value => return .immediate (← unsigned a.text value)
  | .reference _ => return .reference (← kinds.wire .field a)

def fields (kinds : Kinds) (as : List Operand) : Except String (List Arg) := as.mapM kinds.field

end Kinds

private def width (n : U32) : Except String Nat := do
  ensure (0 < n.val && n.val ≤ ScalarPolicy.maxBits) "unsupported native bit width"
  return n.val

private def fieldType (type : String) : Except String Unit :=
  ensure (type == "Scalar<BLS12-381>") "unsupported native value type/encoding"

private def hashAtom : Atom → Except String HashAtom
  | .field => return .field
  | .bytes n => do
    ensure (n == 32) "expected a 32-byte hash atom"
    return .bytes32

private def boolConstant (type : String) (encoding : List Immediate) : Except String Arg := do
  ensure (type == "Bool") "unsupported constant type"
  let [value] := encoding | throw "a Bool constant has one field"
  let bit ← unsigned value.text value.value
  ensure (bit == zero || bit == one) "a Bool constant is zero or one"
  return .immediate bit

private def gateRows (kind : Gate) (a b : Arg) (dst : String) : List Constraint :=
  match kind with
  | .and => [.mul a b dst]
  | .or => [.select a (.immediate one) b dst]
  | .xor =>
    let same := "xor:" ++ dst
    [.testEq a b same, .select (.reference same) (.immediate zero) (.immediate one) dst]

def Row.resolve (kinds : Kinds) : Row Operand → Except String Resolved
  | .input lane guard type dst => do
    fieldType type
    let guard ← guard.mapM (kinds.wire .field)
    let visibility ← match lane with
      | .publicLane => pure .«public»
      | .privateLane =>
        ensure guard.isNone "a private input has no guard"
        pure .«private»
    return ([.input visibility guard dst], ← kinds.define .field dst)
  | .constant type encoding dst => do
    return ([.add (← boolConstant type encoding) (.immediate zero) dst], ← kinds.define .bool dst)
  | .add a b dst => do
    if kinds.is .point a then
      return ([.pointAdd (← kinds.wire .point a) (← kinds.wire .point b) dst],
        ← kinds.define .point dst)
    return ([.add (← kinds.field a) (← kinds.field b) dst], ← kinds.define .field dst)
  | .mul a b dst => do
    return ([.mul (← kinds.field a) (← kinds.field b) dst], ← kinds.define .field dst)
  | .neg a dst => do
    if kinds.is .point a then
      return ([.pointNeg (← kinds.wire .point a) dst], ← kinds.define .point dst)
    return ([.neg (.reference (← kinds.wire .field a)) dst], ← kinds.define .field dst)
  | .not a dst => do
    return ([.select (← kinds.field a) (.immediate zero) (.immediate one) dst],
      ← kinds.define .field dst)
  | .testEq a b dst => do
    if kinds.is .point a then
      return ([.pointTest (← kinds.wire .point a) (← kinds.wire .point b) dst],
        ← kinds.define .field dst)
    return ([.testEq (← kinds.field a) (← kinds.field b) dst], ← kinds.define .field dst)
  | .lessThan a b size dst => do
    return ([.lessThan (← kinds.field a) (← kinds.field b) (← width size) dst],
      ← kinds.define .field dst)
  | .select bit a b dst => do
    let bit ← kinds.field bit
    if kinds.is .bool a || kinds.is .bool b then
      return ([.select bit (.reference (← kinds.wire .bool a)) (.reference (← kinds.wire .bool b))
        dst], ← kinds.define .bool dst)
    return ([.select bit (← kinds.field a) (← kinds.field b) dst], ← kinds.define .field dst)
  | .gate kind inputs dst => do
    let [a, b] := inputs | throw "expected two Bool operands"
    return (gateRows kind (.reference (← kinds.wire .bool a)) (.reference (← kinds.wire .bool b))
      dst, ← kinds.define .bool dst)
  | .assert a => return ([.assert (← kinds.field a)], kinds)
  | .equal a b => return ([.equal (← kinds.field a) (← kinds.field b)], kinds)
  | .bits a size => return ([.bits (← kinds.field a) (← width size)], kinds)
  | .boolean a => return ([.boolean (← kinds.field a)], kinds)
  | .transientHash inputs dst => do
    let fields ← kinds.fields inputs
    let row : Constraint := match fields with
      | [domain, a, b] => .poseidon domain a b dst
      | _ => .transientHash fields dst
    return ([row], ← kinds.define .field dst)
  | .digest .persistent alignment inputs dst => do
    let atoms ← alignment.mapM hashAtom
    ensure (!atoms.isEmpty && (atoms.map HashAtom.width).sum == inputs.length)
      "hash alignment and operand count differ"
    return ([.persistentHash atoms (← kinds.fields inputs) dst], ← kinds.define .digest dst)
  | .encode a dsts => do
    let [dst] := dsts | throw "expected one encoded field"
    let next ← kinds.define .field dst
    if kinds.is .bool a then
      return ([.add (.reference (← kinds.wire .bool a)) (.immediate zero) dst], next)
    return ([.encode (← kinds.wire .exponent a) dst], next)
  | .bytesIntoNatives a dsts => do
    let [low, high] := dsts | throw "expected two limbs"
    return ([.bytesIntoNatives (← kinds.wire .digest a) low high],
      ← (← kinds.define .field low).define .field high)
  | .intoCoordinates a (x, y) => do
    return ([.intoCoordinates (← kinds.wire .point a) x y],
      ← (← kinds.define .field x).define .field y)
  | .fromCoordinates (x, y) dst => do
    return ([.fromCoordinates (← kinds.field x) (← kinds.field y) dst], ← kinds.define .point dst)
  | .toBytes a dst => do
    return ([.toBytes (← kinds.wire .field a) dst], ← kinds.define .digest dst)
  | .scalarFromNative a dst => do
    return ([.scalarFromNative (← kinds.field a) dst], ← kinds.define .exponent dst)
  | .mulGenerator k dst => do
    return ([.mulGenerator (← kinds.wire .exponent k) dst], ← kinds.define .point dst)
  | .pointMul a k dst => do
    return ([.pointMul (← kinds.wire .point a) (← kinds.wire .exponent k) dst],
      ← kinds.define .point dst)
  | .impact guard inputs => do
    let guard ← kinds.field guard
    if let .immediate active := guard then
      ensure (active = zero || active = one) "Impact literal guard must be zero or one"
    return ([.impact guard (← kinds.fields inputs)], kinds)
  | .output values => return ([.output (← kinds.fields values)], kinds)
  | .copy .. | .inv .. | .hashToCurve .. | .digest .sha512 ..
  | .digest .keccak256 .. | .bytesFromNatives .. | .fromBytes .. | .reverse .. | .slice ..
  | .nth .. | .concat .. => throw "row outside the constraint model"

def resolveRows (arity : Nat) (kinds : Kinds) : List (Row Operand) → Except String (List Constraint)
  | [] => throw "missing return row"
  | row :: rest => do
    let (found, next) ← row.resolve kinds
    if let [.output values] := found then
      ensure (rest.isEmpty && values.length == arity) "invalid return row"
      return found
    return found ++ (← resolveRows arity next rest)

end Noctium.Zkir
