import proofs.EffectCallMachine

namespace Noctium.EffectCall

open Verification.NativeRelation

private theorem take_front {α : Type} {xs : List α} {n : Nat} (enough : n ≤ xs.length)
    (tail : List α) : (xs ++ tail).take n = xs.take n ∧ (xs ++ tail).drop n = xs.drop n ++ tail :=
  ⟨List.take_append_of_le_length enough, List.drop_append_of_le_length enough⟩

theorem takeCell_tail {xs rest : List Scalar} {c : Cell} (found : takeCell xs = some (c, rest))
    (tail : List Scalar) : takeCell (xs ++ tail) = some (c, rest ++ tail) := by
  cases xs with
  | nil => cases found
  | cons count xs =>
    rw [takeCell] at found
    split at found <;> cases found
    rename_i lengths
    obtain ⟨tags, limbs⟩ := lengths
    have first : count.val ≤ xs.length := by
      rw [List.length_take] at tags
      omega
    have second : widths (xs.take count.val) ≤ (xs.drop count.val).length :=
      Nat.le_trans (Nat.le_of_eq limbs.symm) (List.length_take_le' _ _)
    obtain ⟨front, back⟩ := take_front first tail
    obtain ⟨inner, outer⟩ := take_front second tail
    rw [List.cons_append, takeCell]
    simp only [front, back, inner, outer]
    exact ite_eq_left ⟨tags, limbs⟩

theorem takeCells_tail {n : Nat} {xs rest : List Scalar} {cs : List Cell}
    (found : takeCells n xs = some (cs, rest)) (tail : List Scalar) :
    takeCells n (xs ++ tail) = some (cs, rest ++ tail) := by
  induction n generalizing xs cs with
  | zero => cases found; rfl
  | succ n ih =>
    obtain ⟨⟨c, middle⟩, one_, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨cs, last⟩, more, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    simp only [takeCells, takeCell_tail one_ tail, ih more, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

theorem takeLeaf_tail {xs rest : List Scalar} {v : Node} (found : takeLeaf xs = some (v, rest))
    (tail : List Scalar) : takeLeaf (xs ++ tail) = some (v, rest ++ tail) := by
  cases xs with
  | nil => cases found
  | cons tag xs =>
    rw [takeLeaf] at found
    rw [List.cons_append, takeLeaf]
    split at found
    · rename_i null
      cases found
      exact ite_eq_left null
    · rename_i value
      rw [ite_eq_right value]
      split at found <;> try contradiction
      rename_i cell
      obtain ⟨⟨c, last⟩, inner, found⟩ := Option.map_eq_some_iff.mp found
      cases found
      rw [ite_eq_left cell, takeCell_tail inner tail]
      rfl

theorem takeLeaves_tail {n : Nat} {xs rest : List Scalar} {vs : List Node}
    (found : takeLeaves n xs = some (vs, rest)) (tail : List Scalar) :
    takeLeaves n (xs ++ tail) = some (vs, rest ++ tail) := by
  induction n generalizing xs vs with
  | zero => cases found; rfl
  | succ n ih =>
    obtain ⟨⟨v, middle⟩, one_, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨vs, last⟩, more, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    simp only [takeLeaves, takeLeaf_tail one_ tail, ih more, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

theorem takeNode_tail {xs rest : List Scalar} {v : Node} (found : takeNode xs = some (v, rest))
    (tail : List Scalar) : takeNode (xs ++ tail) = some (v, rest ++ tail) := by
  cases xs with
  | nil => cases found
  | cons tag xs =>
    rw [takeNode] at found
    rw [List.cons_append, takeNode]
    split at found
    · rename_i array
      obtain ⟨⟨vs, last⟩, inner, found⟩ := Option.map_eq_some_iff.mp found
      cases found
      rw [ite_eq_left array, takeLeaves_tail inner tail]
      rfl
    · rename_i leaf
      rw [ite_eq_right leaf]
      exact takeLeaf_tail found tail

def readImmediate (make : Nat → Op) : List Scalar → Option (Op × List Scalar)
  | amount :: rest => if amount.val < 2 ^ 32 then some (make amount.val, rest) else none
  | [] => none

def readAs {α : Type} (make : α → Op) (read : Option (α × List Scalar)) :
    Option (Op × List Scalar) := read.map fun found => (make found.1, found.2)

def readOp (code : Scalar) (rest : List Scalar) : Option (Op × List Scalar) :=
  match code.val with
  | 0x01 => some (.less, rest)
  | 0x02 => some (.same, rest)
  | 0x03 => some (.typeOf, rest)
  | 0x04 => some (.size, rest)
  | 0x05 => some (.new, rest)
  | 0x09 => some (.log, rest)
  | 0x0b => some (.pop, rest)
  | 0x0c | 0x0d => readAs .popeq (takeCell rest)
  | 0x0e => readImmediate (.bump false) rest
  | 0x0f => readImmediate (.bump true) rest
  | 0x10 => readAs (.push false) (takeNode rest)
  | 0x11 => readAs (.push true) (takeNode rest)
  | 0x12 => readImmediate .branch rest
  | 0x18 => some (.member, rest)
  | 0x19 => some (.remove, rest)
  | 0x30 => some (.dup, rest)
  | 0x40 => some (.swap, rest)
  | n =>
    if n / 16 = 3 then some (.copy (n % 16), rest)
    else if n / 16 = 5 then readAs (.index false) (takeCells (n % 16 + 1) rest)
    else if n / 16 = 7 then readAs (.index true) (takeCells (n % 16 + 1) rest)
    else if n / 16 = 9 then some (.insert (n % 16), rest)
    else none

private theorem plain_tail {op found : Op} {args : List Scalar} (read : plain op args = some found)
    (tail : List Scalar) : some (op, args ++ tail) = some (found, tail) := by
  unfold plain at read
  split at read <;> cases read
  rfl

private theorem whole_tail {α : Type} {make : α → Op} {parse : List Scalar → Option (α × List Scalar)}
    (keeps : ∀ {xs rest a}, parse xs = some (a, rest) → ∀ tail,
      parse (xs ++ tail) = some (a, rest ++ tail)) {args : List Scalar} {found : Op}
    (read : whole make (parse args) = some found) (tail : List Scalar) :
    readAs make (parse (args ++ tail)) = some (found, tail) := by
  unfold whole at read
  split at read <;> cases read
  rename_i parsed
  rw [keeps parsed tail]
  rfl

private theorem immediate_tail {make : Nat → Op} {args : List Scalar} {found : Op}
    (read : immediate make args = some found) (tail : List Scalar) :
    readImmediate make (args ++ tail) = some (found, tail) := by
  unfold immediate at read
  split at read <;> try contradiction
  split at read <;> cases read
  rename_i small
  exact ite_eq_left small

theorem readOp_decode {code : Scalar} {args : List Scalar} {op : Op}
    (found : decode (code :: args) = some op) (tail : List Scalar) :
    code ≠ zero ∧ readOp code (args ++ tail) = some (op, tail) := by
  constructor
  · rintro rfl
    exact absurd found (by simp [decode, zero])
  · rw [decode] at found
    unfold readOp
    split at found
    all_goals first
      | (rename_i is; rw [is]; exact plain_tail found tail)
      | (rename_i is; rw [is]; exact immediate_tail found tail)
      | (rename_i is; rw [is]; exact whole_tail takeCell_tail found tail)
      | (rename_i is; rw [is]; exact whole_tail takeNode_tail found tail)
      | skip
    split <;> try (exfalso; simp_all; done)
    repeat' split at found
    all_goals first
      | contradiction
      | (simp only [*, ite_true]; exact plain_tail found tail)
      | (simp only [*, ite_true]; exact whole_tail takeCells_tail found tail)

def readFlat (fields : List Scalar) : Option (List Op) :=
  match fields with
  | [] => some []
  | code :: rest =>
    if code = zero then readFlat rest
    else match readOp code rest with
      | some (op, tail) =>
        if tail.length ≤ rest.length then (readFlat tail).map (op :: ·) else none
      | none => none
termination_by fields.length

theorem readFlat_zeros (n : Nat) (tail : List Scalar) :
    readFlat (List.replicate n zero ++ tail) = readFlat tail := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, readFlat, ite_eq_left rfl, ih]

theorem readFlat_group {fields : List Scalar} {op : Op} (found : decode fields = some op)
    (tail : List Scalar) : readFlat (fields ++ tail) = (readFlat tail).map (op :: ·) := by
  cases fields with
  | nil => cases found
  | cons code args =>
    obtain ⟨active, read⟩ := readOp_decode found tail
    rw [List.cons_append, readFlat, ite_eq_right active, read]
    exact ite_eq_left (by simp)

def readFirst : Nat → List Scalar → Option (List Op × List Scalar)
  | 0, tail => some ([], tail)
  | count + 1, fields => match fields.dropWhile (· = zero) with
    | [] => none
    | code :: rest => (readOp code rest).bind fun (op, tail) =>
      (readFirst count tail).map fun (ops, tail) => (op :: ops, tail)

theorem readFirst_groups {groups : List (List Scalar)} {ops : List Op}
    (found : groups.mapM decode = some ops) (tail : List Scalar) :
    readFirst groups.length (groups.flatten ++ tail) = some (ops, tail) := by
  induction groups generalizing ops with
  | nil => cases found; rfl
  | cons fields groups ih =>
    rw [List.mapM_cons] at found
    obtain ⟨op, one_, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨others, more, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    cases fields with
    | nil => cases one_
    | cons code args =>
      obtain ⟨active, read⟩ := readOp_decode one_ (groups.flatten ++ tail)
      rw [List.flatten_cons, List.append_assoc, List.cons_append, List.length_cons, readFirst,
        List.dropWhile_cons_of_neg (by simpa using active)]
      dsimp only
      rw [read, Option.bind_some, ih more]
      rfl

inductive Padded : List Scalar → Option Op → Prop where
  | active {fields : List Scalar} {op : Op} : decode fields = some op → Padded fields (some op)
  | skipped (n : Nat) : Padded (List.replicate n zero) none

theorem readFlat_padded {rows : List (List Scalar × Option Op)}
    (each : ∀ row ∈ rows, Padded row.1 row.2) (tail : List Scalar) :
    readFlat (rows.flatMap (·.1) ++ tail) = (readFlat tail).map (rows.filterMap (·.2) ++ ·) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨first, others⟩ := List.forall_mem_cons.mp each
    rw [List.flatMap_cons, List.append_assoc]
    obtain ⟨fields, op⟩ := row
    cases first with
    | active found =>
      rw [readFlat_group found, ih others, Option.map_map]
      rfl
    | skipped n => rw [readFlat_zeros, ih others]; rfl

end Noctium.EffectCall
