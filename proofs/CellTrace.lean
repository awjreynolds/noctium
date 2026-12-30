import proofs.EffectCallState

namespace CellTrace
open Noctium.Verification.NativeRelation (Scalar scalar)
open Noctium.EffectCall

def read (index : Nat) (cell : Cell) : List (List Scalar) :=
  [[scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar index], scalar 0x0c :: cell.fields]

def write (index : Nat) (cell : Cell) : List (List Scalar) :=
  [[scalar 0x10, scalar 1, scalar 1, scalar 1, scalar index],
    scalar 0x11 :: scalar 1 :: cell.fields, [scalar 0x91]]

def holds (items : List Node) : Machine := ⟨[(true, .array items)], [], 0⟩

theorem execute_cons {fields : List Scalar} {rest : List (List Scalar)} {op : Op} {m : Machine}
    (known : decode fields = some op) :
    execute (fields :: rest) m = (step m op).bind (execute rest) := by
  unfold execute
  rw [List.foldlM_cons, known]
  rfl

theorem decoded {cell : Cell} (fits : cell.Fits) : takeCell cell.fields = some (cell, []) := by
  simpa only [List.append_nil] using takeCell_fields fits []

theorem read_runs {index : Nat} {cell found : Cell} {items : List Node}
    {rest : List (List Scalar)} (small : index < 256) (fits : cell.Fits)
    (at_ : items[index]? = some (.cell found)) :
    execute (read index cell ++ rest) (holds items) =
      if found = cell then execute rest (holds items) else none := by
  have pop : decode (scalar 0x0c :: cell.fields) = some (.popeq cell) := by
    change whole Op.popeq (takeCell cell.fields) = _
    rw [decoded fits]
    rfl
  have go : decode [scalar 0x50, scalar 1, scalar 1, scalar index] =
      some (.index false [slotCell index]) := rfl
  have place := slot_position small
  have dup : decode [scalar 0x30] = some .dup := rfl
  simp only [read, List.cons_append, List.nil_append]
  rw [execute_cons dup]
  simp only [holds, step, perform, Option.bind_some]
  rw [execute_cons go]
  simp only [step, perform, descend, child, place, Option.bind_some, at_, Option.map_some,
    Option.bind_eq_bind]
  rw [execute_cons pop]
  simp only [step, perform]
  split <;> rfl

theorem write_runs {index : Nat} {cell : Cell} {items : List Node} {rest : List (List Scalar)}
    (small : index < 256) (fits : cell.Fits) (inside : index < items.length) :
    execute (write index cell ++ rest) (holds items) =
      execute rest (holds (items.set index (.cell cell))) := by
  have key : decode [scalar 0x10, scalar 1, scalar 1, scalar 1, scalar index] =
      some (.push false (.cell (slotCell index))) := rfl
  have place := slot_position small
  have value : decode (scalar 0x11 :: scalar 1 :: cell.fields) = some (.push true (.cell cell)) := by
    change whole (Op.push true) ((takeCell cell.fields).map fun r => (Node.cell r.1, r.2)) = _
    rw [decoded fits]
    rfl
  have insert : decode [scalar 0x91] = some (.insert 1) := rfl
  simp only [write, List.cons_append, List.nil_append]
  rw [execute_cons key]
  simp only [holds, step, perform, Option.bind_some]
  rw [execute_cons value]
  simp only [step, perform, Option.bind_some]
  rw [execute_cons insert]
  simp only [step, perform, ascend, store, place, Option.bind_some, ite_eq_left inside,
    Option.bind_eq_bind, Option.map_some, Bool.and_self]

end CellTrace
