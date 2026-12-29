import Noctium.Verification.LedgerInstructionFields

namespace Noctium.Verification.LedgerInstructionUnique

open LedgerInstruction LedgerInstructionFields

variable {α β : Type}

def AtomShaped (atom : Atom α) : Prop :=
  atom.words.length = atom.alignment.wordCount ∧ ∀ length, atom.alignment = .bytes length → length < 2 ^ 32

def CellShaped (good : Atom α → Prop) (value : Cell α) : Prop :=
  value.length < 2 ^ 32 ∧ ∀ atom ∈ value, good atom

mutual
def StateShaped (good : Atom α → Prop) : State α → Prop
  | .null | .emptyMap | .blankTree _ => True
  | .cell value | .nullEntry value => CellShaped good value
  | .array items => ItemsShaped good items

def ItemsShaped (good : Atom α → Prop) : List (State α) → Prop
  | [] => True
  | item :: items => StateShaped good item ∧ ItemsShaped good items
end

def KeyShaped (good : Atom α → Prop) : Key α → Prop
  | .stack => True
  | .value value => CellShaped good value

def Shaped (good : Atom α → Prop) : Instruction α → Prop
  | .popeq _ value => CellShaped good value
  | .push _ value => StateShaped good value
  | .dup operand | .swap operand | .ins _ operand => operand < 16
  | .idx _ _ path => path ≠ [] ∧ path.length ≤ 16 ∧ ∀ key ∈ path, KeyShaped good key
  | .lt | .eq | .type | .size | .new | .and | .or | .neg | .log | .root | .pop | .addi _ | .subi _
  | .branch _ | .jmp _ | .add | .sub | .concat .. | .member | .rem _ | .checkpoint => True

private theorem word_unique {limit first value : Nat} {tail rest : List Nat}
    (same : word limit (first :: tail) = some (value, rest)) : value = first ∧ rest = tail := by
  obtain ⟨same, _⟩ := word_exact same
  cases same
  exact ⟨rfl, rfl⟩

private theorem alignment_unique {kind found : Alignment} {tail rest : List Nat}
    (small : ∀ length, kind = .bytes length → length < 2 ^ 32)
    (same : alignment (tag kind :: tail) = some (found, rest)) : found = kind ∧ rest = tail := by
  have wide : 2 ^ 32 < Field.modulus - 2 := by decide
  cases kind with
  | field => simp only [alignment, tag, ite_true] at same; cases same; exact ⟨rfl, rfl⟩
  | compress =>
    have other : Field.modulus - 1 ≠ Field.modulus - 2 := by decide
    simp only [alignment, tag, other, ite_true, ite_false] at same; cases same; exact ⟨rfl, rfl⟩
  | bytes length =>
    have small := small length rfl
    simp only [alignment, tag, small, show length ≠ Field.modulus - 2 by omega,
      show length ≠ Field.modulus - 1 by omega, ite_true, ite_false] at same
    cases same; exact ⟨rfl, rfl⟩

private theorem many_unique {read : Read α} {written : α → List Nat} {values : List α}
    (one : ∀ value ∈ values, ∀ tail found rest,
      read (written value ++ tail) = some (found, rest) → found = value ∧ rest = tail)
    {tail rest : List Nat} {found : List α}
    (same : many read values.length (values.flatMap written ++ tail) = some (found, rest)) :
    found = values ∧ rest = tail := by
  induction values generalizing found rest with
  | nil => cases same; exact ⟨rfl, rfl⟩
  | cons value values ih =>
    rw [List.flatMap_cons, List.append_assoc] at same
    obtain ⟨⟨first, middle⟩, read, same⟩ := bound same
    obtain ⟨rfl, rfl⟩ := one value (List.mem_cons_self ..) _ _ _ read
    obtain ⟨⟨others, last⟩, more, chosen⟩ := bound same
    obtain ⟨rfl, rfl⟩ := ih (fun other inside => one other (List.mem_cons_of_mem _ inside)) more
    cases chosen
    exact ⟨rfl, rfl⟩

private theorem wordCount_bounds (kind : Alignment) : kind.wordBounds.length = kind.wordCount := by
  cases kind with
  | field => rfl
  | compress => rfl
  | bytes length =>
    cases length with
    | zero => rfl
    | succ rest =>
      rw [Alignment.wordBounds, List.length_cons, List.length_replicate, Alignment.wordCount]
      omega

private theorem atom_unique {value found : Atom Nat} {tail rest : List Nat} (shaped : AtomShaped value)
    (same : atom value.alignment (value.words ++ tail) = some (found, rest)) :
    found = value ∧ rest = tail := by
  simp only [atom] at same
  split at same
  · cases same
  · obtain ⟨⟨words, last⟩, read, same⟩ := mapped same
    cases same
    obtain ⟨equal, length⟩ := words_exact read
    rw [wordCount_bounds, ← shaped.1] at length
    obtain ⟨equal, rest⟩ := List.append_inj equal length.symm
    exact ⟨by cases value; cases equal; rfl, rest.symm⟩

private theorem atoms_unique {values found : Cell Nat} {tail rest : List Nat}
    (shaped : ∀ value ∈ values, AtomShaped value)
    (same : each atom (values.map (·.alignment)) (values.flatMap (·.words) ++ tail) = some (found, rest)) :
    found = values ∧ rest = tail := by
  induction values generalizing found rest with
  | nil => cases same; exact ⟨rfl, rfl⟩
  | cons value values ih =>
    rw [List.flatMap_cons, List.append_assoc] at same
    obtain ⟨⟨first, middle⟩, read, same⟩ := bound same
    obtain ⟨rfl, rfl⟩ := atom_unique (shaped value (List.mem_cons_self ..)) read
    obtain ⟨⟨others, last⟩, more, chosen⟩ := bound same
    obtain ⟨rfl, rfl⟩ := ih (fun other inside => shaped other (List.mem_cons_of_mem _ inside)) more
    cases chosen
    exact ⟨rfl, rfl⟩

theorem cell_unique {value found : Cell Nat} {tail rest : List Nat} (shaped : CellShaped AtomShaped value)
    (same : cell (cellFields id value ++ tail) = some (found, rest)) : found = value ∧ rest = tail := by
  have shape : cellFields id value ++ tail = value.length :: ((value.map (·.alignment)).flatMap
      (fun kind => [tag kind]) ++ (value.flatMap (·.words) ++ tail)) := by
    simp [cellFields, List.flatMap_map, ← List.map_eq_flatMap]
  rw [shape] at same
  obtain ⟨⟨count, middle⟩, read, same⟩ := bound same
  obtain ⟨rfl, rfl⟩ := word_unique read
  obtain ⟨⟨kinds, last⟩, tagged, filled⟩ := bound same
  dsimp only at tagged filled
  rw [← List.length_map (f := fun atom : Atom Nat => atom.alignment)] at tagged
  obtain ⟨rfl, rfl⟩ := many_unique (fun kind inside tail found rest read => by
    obtain ⟨atom, member, rfl⟩ := List.mem_map.mp inside
    exact alignment_unique (shaped.2 atom member).2 read) tagged
  exact atoms_unique shaped.2 filled

private theorem key_unique {value found : Key Nat} {tail rest : List Nat} (shaped : KeyShaped AtomShaped value)
    (same : key (keyFields id value ++ tail) = some (found, rest)) : found = value ∧ rest = tail := by
  cases value with
  | stack =>
    simp only [key, keyFields, id, List.cons_append, List.nil_append, List.head?_cons, ite_true] at same
    cases same; exact ⟨rfl, rfl⟩
  | value value =>
    have wide : 2 ^ 32 < Field.modulus - 1 := by decide
    have small := shaped.1
    have head : ¬(cellFields id value ++ tail).head? = some (Field.modulus - 1) := by
      simp only [cellFields, id, List.cons_append, List.head?_cons, Option.some.injEq]
      omega
    simp only [key, keyFields, head, ite_false] at same
    obtain ⟨⟨value, last⟩, read, same⟩ := mapped same
    cases same
    obtain ⟨rfl, rfl⟩ := cell_unique shaped read
    exact ⟨rfl, rfl⟩

private theorem items_shaped {good : Atom α → Prop} {items : List (State α)}
    (shaped : ItemsShaped good items) : ∀ item ∈ items, StateShaped good item := by
  induction items with
  | nil => simp
  | cons item items ih => exact List.forall_mem_cons.mpr ⟨shaped.1, ih shaped.2⟩

theorem state_unique {nesting : Nat} {value found : State Nat} {tail rest : List Nat}
    (shaped : StateShaped AtomShaped value) (same : state nesting (stateFields id value ++ tail) = some (found, rest)) :
    found = value ∧ rest = tail := by
  induction nesting generalizing value found tail rest with
  | zero => cases same
  | succ nesting ih =>
    cases value <;> simp only [stateFields, id, List.cons_append, List.nil_append, List.append_assoc] at same <;>
      unfold state at same <;>
      obtain ⟨⟨code, middle⟩, read, chosen⟩ := bound same <;>
      obtain ⟨rfl, rfl⟩ := word_unique read <;> clear same read
    case null | emptyMap => cases chosen; exact ⟨rfl, rfl⟩
    case cell value =>
      obtain ⟨⟨value, last⟩, read, same⟩ := mapped chosen
      obtain ⟨rfl, rfl⟩ := cell_unique shaped read
      cases same; exact ⟨rfl, rfl⟩
    case nullEntry value =>
      obtain ⟨⟨value, last⟩, read, same⟩ := bound chosen
      obtain ⟨rfl, rfl⟩ := cell_unique shaped read
      obtain ⟨⟨child, final⟩, ended, same⟩ := bound same
      obtain ⟨rfl, rfl⟩ := word_unique ended
      cases same; exact ⟨rfl, rfl⟩
    case blankTree height =>
      simp only [show (4 + height * 16) % 16 = 4 by omega, show (4 + height * 16) / 16 = height by omega] at chosen
      split at chosen
      · cases chosen; exact ⟨rfl, rfl⟩
      · cases chosen
    case array items =>
      simp only [show (3 + items.length * 16) % 16 = 3 by omega,
        show (3 + items.length * 16) / 16 = items.length by omega] at chosen
      split at chosen
      · obtain ⟨⟨found, last⟩, read, same⟩ := mapped chosen
        rw [itemFields_flatMap] at read
        obtain ⟨rfl, rfl⟩ := many_unique
          (fun item inside _ _ _ read => ih (items_shaped shaped item inside) read) read
        cases same; exact ⟨rfl, rfl⟩
      · cases chosen

theorem instruction_unique {value found : Instruction Nat} {tail rest : List Nat} (shaped : Shaped AtomShaped value)
    (same : instruction (fields id value ++ tail) = some (found, rest)) : found = value ∧ rest = tail := by
  cases value <;> simp only [fields, id, List.cons_append, List.nil_append] at same <;>
    unfold instruction at same <;>
    obtain ⟨⟨code, middle⟩, read, chosen⟩ := bound same <;>
    obtain ⟨rfl, rfl⟩ := word_unique read <;> clear same read <;> unfold operands at chosen
  case popeq cached value =>
    cases cached <;>
      (obtain ⟨⟨value, last⟩, read, same⟩ := mapped chosen
       obtain ⟨rfl, rfl⟩ := cell_unique shaped read
       cases same; exact ⟨rfl, rfl⟩)
  case push storage value =>
    cases storage <;>
      (obtain ⟨⟨value, last⟩, read, same⟩ := mapped chosen
       obtain ⟨rfl, rfl⟩ := state_unique shaped read
       cases same; exact ⟨rfl, rfl⟩)
  case addi | subi | branch | jmp =>
    obtain ⟨⟨value, last⟩, read, same⟩ := mapped chosen
    obtain ⟨rfl, rfl⟩ := word_unique read
    cases same; exact ⟨rfl, rfl⟩
  case concat cached size =>
    cases cached <;>
      (obtain ⟨⟨value, last⟩, read, same⟩ := mapped chosen
       obtain ⟨rfl, rfl⟩ := word_unique read
       cases same; exact ⟨rfl, rfl⟩)
  case rem cached => cases cached <;> cases chosen <;> exact ⟨rfl, rfl⟩
  case dup depth =>
    have shaped : depth < 16 := shaped
    simp only [show (48 + depth) / 16 = 3 by omega, show (48 + depth) % 16 = depth by omega] at chosen
    cases chosen; exact ⟨rfl, rfl⟩
  case swap depth =>
    have shaped : depth < 16 := shaped
    simp only [show (64 + depth) / 16 = 4 by omega, show (64 + depth) % 16 = depth by omega] at chosen
    cases chosen; exact ⟨rfl, rfl⟩
  case ins cached levels =>
    have shaped : levels < 16 := shaped
    cases cached
    · simp only [Bool.false_eq_true, ite_false, show (144 + levels) / 16 = 9 by omega,
        show (144 + levels) % 16 = levels by omega] at chosen
      cases chosen; exact ⟨rfl, rfl⟩
    · simp only [ite_true, show (160 + levels) / 16 = 10 by omega,
        show (160 + levels) % 16 = levels by omega] at chosen
      cases chosen; exact ⟨rfl, rfl⟩
  case idx cached pushPath path =>
    obtain ⟨some, short, keys⟩ := shaped
    have positive : 0 < path.length := List.length_pos_iff.mpr some
    cases cached <;> cases pushPath <;>
      simp only [pathOpcode, show (80 + (path.length - 1)) / 16 = 5 by omega,
        show (80 + (path.length - 1)) % 16 = path.length - 1 by omega,
        show (96 + (path.length - 1)) / 16 = 6 by omega,
        show (96 + (path.length - 1)) % 16 = path.length - 1 by omega,
        show (112 + (path.length - 1)) / 16 = 7 by omega,
        show (112 + (path.length - 1)) % 16 = path.length - 1 by omega,
        show (128 + (path.length - 1)) / 16 = 8 by omega,
        show (128 + (path.length - 1)) % 16 = path.length - 1 by omega,
        Nat.sub_add_cancel positive] at chosen <;>
      (obtain ⟨⟨found, last⟩, read, same⟩ := mapped chosen
       obtain ⟨rfl, rfl⟩ := many_unique (fun key inside _ _ _ read => key_unique (keys key inside) read) read
       cases same; exact ⟨rfl, rfl⟩)
  all_goals cases chosen; exact ⟨rfl, rfl⟩

end Noctium.Verification.LedgerInstructionUnique
