import tests.RandomContracts.Edges
import tests.RandomContracts.Typed

namespace RandomContracts
open Noctium.Surface

structure NamedUInt where
  name : String
  maximum : Nat
  deriving BEq

def NamedUInt.text (kind : NamedUInt) : String :=
  s!"noctium_uint_type {kind.name} := {typeText (.uint kind.maximum)}"

def namedTypes : Gen (List NamedUInt) := do
  if !(← oneIn 2) then return []
  let widths := [8, 1, 16, 32, 64, 124, 126, 128, 247, 248]
  (List.range (1 + (← below 2))).mapM fun index =>
    return {name := s!"Kind{index}", maximum := 2 ^ (← pick widths) - 1}

abbrev NamedUInt.Value (kind : NamedUInt) := Typed (.uint kind.maximum)

private def NamedUInt.tree (kind : NamedUInt) (value : Tree) : Tree :=
  .node (.number (.cast (namedSyntax kind.name) value))

def NamedUInt.cast (kind : NamedUInt) (value : Typed source) : kind.Value :=
  {Typed.cast (.uint kind.maximum) value with tree := kind.tree value.tree}

def NamedUInt.kept (kind : NamedUInt) (value : Typed source) : kind.Value :=
  {Typed.cast (.uint kind.maximum) value with tree := value.tree}

def NamedUInt.leaf (kind : NamedUInt) (known : List kind.Value) : Gen kind.Value := do
  if !known.isEmpty && !(← oneIn 4) then return ← pick known
  return kind.cast (Typed.literal (← edge kind.maximum))

def NamedUInt.arithmetic (kind : NamedUInt) (left right : kind.Value) : Gen kind.Value := do
  let difference := kind.kept (left.sub right)
  let fits := fun maximum => maximum ≤ Noctium.ScalarPolicy.maxUint
  match ← below 3 with
  | 0 => return if fits (2 * kind.maximum) then kind.kept (left.add right) else difference
  | 1 => return if fits (kind.maximum ^ 2) then kind.kept (left.mul right) else difference
  | _ => return difference

end RandomContracts
