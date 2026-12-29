import Noctium.Verification.LedgerInstruction

namespace Noctium.Verification.LedgerInstructionFields

open LedgerInstruction

variable {α β : Type}

def tag : Alignment → Nat
  | .bytes length => length
  | .compress => Field.modulus - 1
  | .field => Field.modulus - 2

def cellFields (literal : Nat → α) (value : Cell α) : List α :=
  literal value.length :: value.map (literal <| tag ·.alignment) ++ value.flatMap (·.words)

mutual
def stateFields (literal : Nat → α) : State α → List α
  | .null => [literal 0]
  | .cell value => literal 1 :: cellFields literal value
  | .emptyMap => [literal 2]
  | .nullEntry key => literal 18 :: cellFields literal key ++ [literal 0]
  | .blankTree height => [literal (4 + height * 16)]
  | .array items => literal (3 + items.length * 16) :: itemFields literal items

def itemFields (literal : Nat → α) : List (State α) → List α
  | [] => []
  | item :: items => stateFields literal item ++ itemFields literal items
end

def keyFields (literal : Nat → α) : Key α → List α
  | .stack => [literal (Field.modulus - 1)]
  | .value value => cellFields literal value

def pathOpcode (cached pushPath : Bool) : Nat :=
  match cached, pushPath with
  | false, false => 0x50
  | true, false => 0x60
  | false, true => 0x70
  | true, true => 0x80

def fields (literal : Nat → α) : Instruction α → List α
  | .lt => [literal 0x01]
  | .eq => [literal 0x02]
  | .type => [literal 0x03]
  | .size => [literal 0x04]
  | .new => [literal 0x05]
  | .and => [literal 0x06]
  | .or => [literal 0x07]
  | .neg => [literal 0x08]
  | .log => [literal 0x09]
  | .root => [literal 0x0a]
  | .pop => [literal 0x0b]
  | .popeq cached result => literal (if cached then 0x0d else 0x0c) :: cellFields literal result
  | .addi immediate => [literal 0x0e, immediate]
  | .subi immediate => [literal 0x0f, immediate]
  | .push storage value => literal (if storage then 0x11 else 0x10) :: stateFields literal value
  | .branch skip => [literal 0x12, literal skip]
  | .jmp skip => [literal 0x13, literal skip]
  | .add => [literal 0x14]
  | .sub => [literal 0x15]
  | .concat cached size => [literal (if cached then 0x17 else 0x16), literal size]
  | .member => [literal 0x18]
  | .rem cached => [literal (if cached then 0x1a else 0x19)]
  | .dup depth => [literal (0x30 + depth)]
  | .swap depth => [literal (0x40 + depth)]
  | .idx cached pushPath path =>
    literal (pathOpcode cached pushPath + (path.length - 1)) :: path.flatMap (keyFields literal)
  | .ins cached levels => [literal ((if cached then 0xa0 else 0x90) + levels)]
  | .checkpoint => [literal 0xff]

theorem bound {step : Option α} {next : α → Option β} {result : β}
    (same : step.bind next = some result) : ∃ value, step = some value ∧ next value = some result :=
  Option.bind_eq_some_iff.mp same

theorem mapped {step : Option α} {next : α → β} {result : β}
    (same : step.map next = some result) : ∃ value, step = some value ∧ next value = result :=
  Option.map_eq_some_iff.mp same

theorem word_exact {limit value : Nat} {input rest : List Nat}
    (same : word limit input = some (value, rest)) : input = value :: rest ∧ value < limit := by
  cases input with
  | nil => cases same
  | cons first input =>
    simp only [word] at same
    split at same
    · cases same; exact ⟨rfl, by assumption⟩
    · cases same

private theorem many_exact {read : Read α} {written : α → List Nat}
    (one : ∀ input value rest, read input = some (value, rest) → input = written value ++ rest)
    {count : Nat} {input rest : List Nat} {values : List α}
    (same : many read count input = some (values, rest)) :
    input = values.flatMap written ++ rest ∧ values.length = count := by
  induction count generalizing input values with
  | zero => cases same; exact ⟨rfl, rfl⟩
  | succ count ih =>
    obtain ⟨⟨first, middle⟩, read, same⟩ := bound same
    obtain ⟨⟨values, last⟩, more, same⟩ := bound same
    cases same
    obtain ⟨rfl, length⟩ := ih more
    rw [one _ _ _ read]
    simp [length]

private theorem alignment_exact {input rest : List Nat} {kind : Alignment}
    (same : alignment input = some (kind, rest)) : input = tag kind :: rest := by
  cases input with
  | nil => cases same
  | cons first input =>
    simp only [alignment] at same
    split at same
    · cases same; simp [tag, *]
    · split at same
      · cases same; simp [tag, *]
      · split at same
        · cases same; rfl
        · cases same

theorem words_exact {bounds input rest words : List Nat}
    (same : each word bounds input = some (words, rest)) :
    input = words ++ rest ∧ words.length = bounds.length := by
  induction bounds generalizing input words with
  | nil => cases same; exact ⟨rfl, rfl⟩
  | cons limit bounds ih =>
    obtain ⟨⟨first, middle⟩, read, same⟩ := bound same
    obtain ⟨⟨words, last⟩, more, same⟩ := bound same
    cases same
    obtain ⟨rfl, length⟩ := ih more
    rw [(word_exact read).1]
    simp [length]

theorem atom_exact {kind : Alignment} {input rest : List Nat} {value : Atom Nat}
    (same : atom kind input = some (value, rest)) :
    input = value.words ++ rest ∧ value.alignment = kind := by
  simp only [atom] at same
  split at same
  · cases same
  · obtain ⟨⟨words, last⟩, read, same⟩ := mapped same
    cases same
    exact ⟨(words_exact read).1, rfl⟩

private theorem atoms_exact {kinds : List Alignment} {input rest : List Nat} {values : Cell Nat}
    (same : each atom kinds input = some (values, rest)) :
    input = values.flatMap (·.words) ++ rest ∧ values.map (·.alignment) = kinds := by
  induction kinds generalizing input values with
  | nil => cases same; exact ⟨rfl, rfl⟩
  | cons kind kinds ih =>
    obtain ⟨⟨first, middle⟩, read, same⟩ := bound same
    obtain ⟨⟨values, last⟩, more, same⟩ := bound same
    cases same
    obtain ⟨rfl, aligned⟩ := ih more
    obtain ⟨rfl, kind⟩ := atom_exact read
    simp [aligned, kind]

theorem cell_exact {input rest : List Nat} {value : Cell Nat} (same : cell input = some (value, rest)) :
    input = cellFields id value ++ rest := by
  obtain ⟨⟨count, middle⟩, counted, same⟩ := bound same
  obtain ⟨⟨kinds, last⟩, tagged, filled⟩ := bound same
  obtain ⟨rfl, _⟩ := word_exact counted
  obtain ⟨rfl, length⟩ := many_exact (written := fun kind => [tag kind])
    (fun _ _ _ read => alignment_exact read) tagged
  obtain ⟨rfl, rfl⟩ := atoms_exact filled
  rw [List.length_map] at length
  simp [cellFields, ← length, List.flatMap_map, ← List.map_eq_flatMap]

theorem key_exact {input rest : List Nat} {value : Key Nat} (same : key input = some (value, rest)) :
    input = keyFields id value ++ rest := by
  simp only [key] at same
  split at same
  · next stack =>
    cases same
    cases input with
    | nil => cases stack
    | cons first input => cases Option.some.inj stack; rfl
  · obtain ⟨⟨value, last⟩, read, same⟩ := mapped same
    cases same
    exact cell_exact read

theorem itemFields_flatMap (literal : Nat → α) (items : List (State α)) :
    itemFields literal items = items.flatMap (stateFields literal) := by
  induction items with
  | nil => rfl
  | cons item items ih => simp [itemFields, ih]

theorem state_exact {nesting : Nat} {input rest : List Nat} {value : State Nat}
    (same : state nesting input = some (value, rest)) : input = stateFields id value ++ rest := by
  induction nesting generalizing input value rest with
  | zero => cases same
  | succ nesting ih =>
    simp only [state] at same
    obtain ⟨⟨code, middle⟩, read, chosen⟩ := bound same
    obtain ⟨rfl, _⟩ := word_exact read
    clear same
    have whole : code = 16 * (code / 16) + code % 16 := (Nat.div_add_mod code 16).symm
    replace same := chosen
    clear chosen
    split at same
    · next low high => cases same; rw [low, high] at whole; subst whole; rfl
    · next low high =>
      obtain ⟨⟨value, last⟩, read, same⟩ := mapped same
      cases same; rw [low, high] at whole; subst whole
      rw [show middle = _ from cell_exact read]; rfl
    · next low high => cases same; rw [low, high] at whole; subst whole; rfl
    · next low high =>
      obtain ⟨⟨value, last⟩, read, same⟩ := bound same
      obtain ⟨⟨child, final⟩, ended, same⟩ := bound same
      cases same; rw [low, high] at whole; subst whole
      obtain ⟨rfl, small⟩ := word_exact ended
      cases Nat.lt_one_iff.mp small
      rw [show middle = _ from cell_exact read]
      simp [stateFields]
    · next length low high =>
      split at same
      · obtain ⟨⟨items, last⟩, read, same⟩ := mapped same
        cases same
        obtain ⟨rfl, count⟩ := many_exact (fun _ _ _ => ih) read
        rw [stateFields, itemFields_flatMap, count]
        simp only [id, List.cons_append]
        congr 1
        omega
      · cases same
    · next height low high =>
      split at same
      · cases same
        simp only [stateFields, id, List.cons_append, List.nil_append]
        congr 1
        omega
      · cases same
    · cases same

theorem instruction_exact {input rest : List Nat} {value : Instruction Nat}
    (same : instruction input = some (value, rest)) : input = fields id value ++ rest := by
  obtain ⟨⟨code, middle⟩, read, chosen⟩ := bound same
  obtain ⟨rfl, _⟩ := word_exact read
  have whole : code = 16 * (code / 16) + code % 16 := (Nat.div_add_mod code 16).symm
  clear same
  replace same := chosen
  clear chosen
  unfold operands at same
  dsimp only at same
  split at same <;> try cases same
  all_goals
    rename_i high low
    try rw [high] at whole
    try rw [low] at whole
  all_goals first
    | (subst whole; rfl)
    | (obtain ⟨⟨found, last⟩, read, same⟩ := mapped same
       cases same
       first
         | (obtain ⟨rfl, _⟩ := word_exact read; subst whole; rfl)
         | (rw [cell_exact read]; subst whole; rfl)
         | (rw [state_exact read]; subst whole; rfl))
    | (simp only [fields, id, List.cons_append, List.nil_append]
       congr 1 <;> first
         | omega
         | (simp only [Bool.false_eq_true, ite_false]; omega)
         | (simp only [ite_true]; omega))
    | (obtain ⟨⟨found, last⟩, read, same⟩ := mapped same
       cases same
       obtain ⟨rfl, count⟩ := many_exact (fun _ _ _ => key_exact) read
       rw [fields, count]
       simp only [pathOpcode, id, List.cons_append, Nat.add_sub_cancel]
       congr 1)

theorem group_exact {words : List Nat} {value : Instruction Nat} (same : group words = some value) :
    words = fields id value := by
  simp only [group] at same
  split at same
  · next read => cases same; simpa using instruction_exact read
  · cases same

end Noctium.Verification.LedgerInstructionFields
