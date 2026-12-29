import tests.RandomContracts.Choices
import Noctium.IR.Expression
import Noctium.ScalarPolicy

namespace RandomContracts
open Noctium (Ty)

def maxima : List Nat :=
  [255, 1, 65535, 4294967295, 18446744073709551615, 2 ^ 128 - 1, 2 ^ 247 - 1,
    Noctium.ScalarPolicy.maxUint, 0, 2, 199, 256, 2 ^ 124 - 1, 2 ^ 126 - 1, 2 ^ 63]

def maximaUnder (limit : Nat) : List Nat := limit :: maxima.filter (· ≤ limit)

def lengths : List Nat := [32, 1, 4, 31, 33, 2, 62, 63]

def edges (maximum : Nat) : List Nat :=
  ([0, 1, maximum, maximum - 1, maximum / 2, maximum / 2 + 1].filter (· ≤ maximum)).eraseDups

def fieldEdges : List Nat :=
  [0, 1, Noctium.Field.modulus - 1, Noctium.Field.modulus - 2, 2 ^ 248 - 1, 2 ^ 248, 2 ^ 64,
    Noctium.Field.modulus / 2, 255, 256]

def edge (maximum : Nat) : Gen Nat := do
  if ← oneIn 5 then return (← below (maximum + 1)) else pick (edges maximum)

def scalarType : Gen Ty := do
  match ← weighted [(6, 0), (3, 1), (3, 2), (2, 3)] with
  | 0 => return .uint (← pick maxima)
  | 1 => return .bool
  | 2 => return .native
  | _ => return .bytes (← pick lengths)

inductive ElementType where
  | bool
  | native
  | uint (maximum : Nat)

def ElementType.type : ElementType → Ty
  | .bool => .bool
  | .native => .native
  | .uint maximum => .uint maximum

def ElementType.of? : (type : Ty) → Option {element : ElementType // element.type = type}
  | .bool => some ⟨.bool, rfl⟩
  | .native => some ⟨.native, rfl⟩
  | .uint maximum => some ⟨.uint maximum, rfl⟩
  | _ => none

instance : Inhabited ElementType := ⟨.bool⟩

def elementType : Gen ElementType := do
  match ← weighted [(6, 0), (3, 1), (3, 2)] with
  | 0 => return .uint (← pick maxima)
  | 1 => return .bool
  | _ => return .native

def storedElement : Gen Ty := do
  match ← scalarType with
  | .bytes _ => return .bytes 32
  | type => return type

end RandomContracts
