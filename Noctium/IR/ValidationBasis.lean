import Noctium.Core
import Noctium.Limits

namespace Noctium

structure Capabilities where
  nativeModulus : Nat := Field.modulus
  nativeArithmetic : Bool := true
  equality : Bool := true
  select : Bool := true
  typedBoolean : Bool := false
  poseidon2 : Bool := false
  persistentHash32 : Bool := false
  persistentHashVector32 : Bool := false
  persistentHashNative : Bool := false
  sha512 : Bool := false
  keccak256 : Bool := false
  bytes32Conversions : Bool := false
  hashToCurve : Bool := false
  jubjub : Bool := false
  foreignValues : Bool := false
  foreignArithmetic : Bool := false
  foreignByteConversions : Bool := false
  stateMaps : Bool := false
  deriving Repr

/-- Pure expression capabilities implemented by the pinned native crypto path. -/
def Capabilities.crypto : Capabilities := {
  typedBoolean := true, poseidon2 := true,
  persistentHash32 := true, persistentHashVector32 := true,
  persistentHashNative := true, sha512 := true, keccak256 := true,
  bytes32Conversions := true, hashToCurve := true, jubjub := true, foreignValues := true,
  foreignArithmetic := true, foreignByteConversions := true
}

/-- Source checking includes the currently implemented ledger state features. -/
def Capabilities.source : Capabilities := {
  typedBoolean := true, poseidon2 := true,
  persistentHash32 := true, persistentHashVector32 := true,
  persistentHashNative := true, sha512 := true, keccak256 := true,
  bytes32Conversions := true, hashToCurve := true, jubjub := true, foreignValues := true,
  foreignArithmetic := true, foreignByteConversions := true,
  stateMaps := true
}

structure Diagnostic where
  span : SourceSpan
  message : String
  deriving Repr

abbrev TypeEnv := List (String × Ty)

def Ty.validate (caps : Capabilities) (ty : Ty) : Except String Unit := do
  match ty with
  | .bytes length =>
    unless length ≤ maxBytesLength do
      throw s!"byte string length exceeds the maximum of {maxBytesLength}"
  | .opaqueBytes | .opaqueString => pure ()
  | .jubjubScalar | .jubjubPoint =>
    unless caps.jubjub do throw "target lacks qualified Jubjub support"
  | .foreign _ =>
    unless caps.foreignValues do throw "target lacks typed foreign-curve value support"
  | .native | .bool => ScalarPolicy.validate ty.scalarKind
  | .uint maximum =>
    ScalarPolicy.validate ty.scalarKind
    unless maximum < caps.nativeModulus do throw "unsigned type exceeds native representation"

def Ty.validatePublicReturn (caps : Capabilities) (ty : Ty) : Except String Unit :=
  ty.validate caps

def uniqueNames (names : List String) : Bool := names.eraseDups.length == names.length

end Noctium
