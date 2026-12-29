import tests.RandomContracts.Edges
import tests.RandomContracts.Leaves

namespace RandomContracts
open Noctium (Ty)

inductive Shape where
  | cell (type : Ty)
  | map (key value : Ty)
  | set (key : Ty)
  | counter
  | nested (outer inner value : Ty)
  | sequence (first second : Ty)
  | record (first second : Ty)

def Shape.simple : Shape → Bool
  | .cell _ | .counter => true
  | _ => false

structure Field where
  name : String
  shape : Shape

def recordText (name : String) (first second : Ty) : String :=
  s!"struct {name} \{\n    first : {typeText first}\n    second : {typeText second}\n  }"

def Field.text (field : Field) : String :=
  let name := field.name
  match field.shape with
  | .cell type => s!"cell {name} : {typeText type}"
  | .map key value => s!"map {name} : {typeText key} => {typeText value}"
  | .set key => s!"set {name} : {typeText key}"
  | .counter => s!"counter {name}"
  | .nested outer inner value =>
    s!"tree {name} : {typeText outer} => {typeText inner} => {typeText value}"
  | .sequence first second => s!"list {name} : {recordText s!"Row_{name}" first second}"
  | .record first second => s!"cell {name} : {recordText s!"Row_{name}" first second}"

private def keyType : Gen Ty := do
  match ← below 4 with
  | 0 => return .uint 255
  | 1 => return .native
  | 2 => return .bytes 32
  | _ => scalarType

private def storedType : Gen Ty := do
  match ← scalarType with
  | .bytes 0 => return .bytes 32
  | type => return type

def field (index : Nat) : Gen Field := do
  let name := s!"f{index}"
  match ← weighted [(5, 0), (3, 1), (2, 2), (2, 3), (2, 4), (1, 5), (1, 6)] with
  | 0 => return ⟨name, .cell (← storedType)⟩
  | 1 => return ⟨name, .map (← keyType) (← storedType)⟩
  | 2 => return ⟨name, .counter⟩
  | 3 => return ⟨name, .set (← keyType)⟩
  | 4 => return ⟨name, .nested (← keyType) (← keyType) (← storedType)⟩
  | 5 => return ⟨name, .sequence (← storedElement) (← storedElement)⟩
  | _ => return ⟨name, .record (← storedType) (← storedType)⟩

end RandomContracts
