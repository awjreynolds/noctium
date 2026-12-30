import Noctium.Verification.EntryKeys

namespace Noctium.Verification.Entry
open Outcomes (bind_ok)

def setCell (state : LedgerState) (name : String) (value : Value) : LedgerState :=
  {state with cells := updateAssoc name value state.cells}

def setMap (state : LedgerState) (name : String) (entries : List (Value × Value)) : LedgerState :=
  {state with maps := updateAssoc name entries state.maps}

@[simp, entry_fact] theorem setCell_cells {state : LedgerState} {name sought : String}
    {value : Value} : (setCell state name value).cells.lookup sought =
      if sought = name then some value else state.cells.lookup sought :=
  lookup_update name sought value state.cells

@[simp, entry_fact] theorem setCell_maps {state : LedgerState} {name : String} {value : Value} :
    (setCell state name value).maps = state.maps := rfl

@[simp, entry_fact] theorem setMap_maps {state : LedgerState} {name sought : String}
    {entries : List (Value × Value)} : (setMap state name entries).maps.lookup sought =
      if sought = name then some entries else state.maps.lookup sought :=
  lookup_update name sought entries state.maps

@[simp, entry_fact] theorem setMap_cells {state : LedgerState} {name : String}
    {entries : List (Value × Value)} : (setMap state name entries).cells = state.cells := rfl

@[simp, entry_fact] theorem reset_cells {state : LedgerState} :
    state.resetCallEffects.cells = state.cells := rfl

@[simp, entry_fact] theorem reset_maps {state : LedgerState} :
    state.resetCallEffects.maps = state.maps := rfl

theorem pack_bytes_same {length : Nat} (left right : List Nat) :
    (Value.bytes length left == Value.bytes length right) = (left == right) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Value.bytes.injEq]
  exact ⟨And.right, And.intro rfl⟩

variable {ctx : EvalContext} {env next : EvalEnv} {state after : LedgerState}

@[entry_rule] theorem effect_require {condition : Expr .bool}
    (ran : runEffectWithEnv ctx (.require condition) env state = .ok (next, after)) :
    env = next ∧ state = after ∧ condition.eval ctx env = .ok true := by
  cases held : condition.eval ctx env with
  | error => simp [runEffectWithEnv, held, Bind.bind, Except.bind] at ran
  | ok active =>
    cases active with
    | false => simp [runEffectWithEnv, held, Bind.bind, Except.bind] at ran
    | true =>
      simp [runEffectWithEnv, held, Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
      exact ⟨ran.1, ran.2, rfl⟩

private theorem canonical_split {ty : Ty} {value : ty.Denote} {result : Except String α}
    {failure : Except String α} {out : α}
    (failed : ∀ out, failure ≠ .ok out)
    (ran : (if (!Noctium.canonical ctx ty value) = true then failure else result) =
      .ok out) : Fits ctx ty value ∧ result = .ok out := by
  cases fits : Noctium.canonical ctx ty value with
  | false => rw [fits] at ran; exact absurd ran (failed out)
  | true => rw [fits] at ran; exact ⟨fits, ran⟩

@[entry_rule] theorem effect_readCell {name destination : String} {ty : Ty}
    (ran : runEffectWithEnv ctx (.readCell name destination ty) env state = .ok (next, after)) :
    ∃ value, (destination, Value.pack ty value) :: env = next ∧ state = after ∧
      state.cells.lookup name = some (Value.pack ty value) ∧ Fits ctx ty value := by
  simp only [runEffectWithEnv] at ran
  split at ran <;> first | contradiction | skip
  rename_i raw found
  split at ran <;> first | contradiction | skip
  rename_i value typed
  obtain ⟨fits, ran⟩ := canonical_split (fun _ failed => by cases failed) ran
  cases ran
  exact ⟨value, rfl, rfl, found.trans (congrArg some (as_pack typed)), fits⟩

@[entry_rule] theorem effect_readMap {name destination : String} {keyTy ty : Ty}
    {key : Expr keyTy}
    (ran : runEffectWithEnv ctx (.readMap name destination keyTy ty key) env state =
      .ok (next, after)) :
    ∃ value, (destination, Value.pack ty value) :: env = next ∧ state = after ∧
      ∃ place, key.eval ctx env = .ok place ∧
      ∃ entries, state.maps.lookup name = some entries ∧
        entries.lookup (Value.pack keyTy place) = some (Value.pack ty value) ∧
        Fits ctx ty value := by
  simp only [runEffectWithEnv] at ran
  obtain ⟨place, evaluated, ran⟩ := bind_ok.mp ran
  split at ran <;> first | contradiction | skip
  rename_i entries stored
  split at ran <;> first | contradiction | skip
  rename_i raw found
  split at ran <;> first | contradiction | skip
  rename_i value typed
  obtain ⟨fits, ran⟩ := canonical_split (fun _ failed => by cases failed) ran
  cases ran
  exact ⟨value, rfl, rfl, place, evaluated, entries, stored,
    found.trans (congrArg some (as_pack typed)), fits⟩

@[entry_rule] theorem effect_readMember {name destination : String} {keyTy ty : Ty}
    {key : Expr keyTy}
    (ran : runEffectWithEnv ctx (.readMember name destination keyTy ty key) env state =
      .ok (next, after)) :
    ∃ place, key.eval ctx env = .ok place ∧
      ∃ entries, state.maps.lookup name = some entries ∧
        (destination, Value.pack .bool (entries.lookup (Value.pack keyTy place)).isSome) :: env =
          next ∧ state = after := by
  simp only [runEffectWithEnv] at ran
  obtain ⟨place, evaluated, ran⟩ := bind_ok.mp ran
  split at ran <;> first | contradiction | skip
  rename_i entries stored
  obtain ⟨_, _, ran⟩ := bind_ok.mp ran
  cases ran
  exact ⟨place, evaluated, entries, stored, rfl, rfl⟩

@[entry_rule] theorem effect_requireAbsent {name : String} {keyTy : Ty} {key : Expr keyTy}
    (ran : runEffectWithEnv ctx (.requireAbsent name keyTy key) env state = .ok (next, after)) :
    env = next ∧ state = after ∧ ∃ place, key.eval ctx env = .ok place ∧
      ∃ entries, state.maps.lookup name = some entries ∧
        entries.lookup (Value.pack keyTy place) = none := by
  simp only [runEffectWithEnv] at ran
  obtain ⟨place, evaluated, ran⟩ := bind_ok.mp ran
  split at ran <;> first | contradiction | skip
  rename_i entries stored
  split at ran <;> first | contradiction | skip
  rename_i missing
  cases ran
  exact ⟨rfl, rfl, place, evaluated, entries, stored, Option.not_isSome_iff_eq_none.mp missing⟩

@[entry_rule] theorem effect_writeCell {name : String} {ty : Ty} {written : Expr ty}
    (ran : runEffectWithEnv ctx (.writeCell name ty written) env state = .ok (next, after)) :
    env = next ∧ ∃ value, written.eval ctx env = .ok value ∧
      setCell state name (Value.pack ty value) = after := by
  simp only [runEffectWithEnv] at ran
  repeat' split at ran
  all_goals first | contradiction | skip
  obtain ⟨value, evaluated, ran⟩ := bind_ok.mp ran
  cases ran
  exact ⟨rfl, value, evaluated, rfl⟩

@[entry_rule] theorem effect_writeMap {name : String} {keyTy ty : Ty} {key : Expr keyTy}
    {written : Expr ty}
    (ran : runEffectWithEnv ctx (.writeMap name keyTy ty key written) env state =
      .ok (next, after)) :
    env = next ∧ ∃ place value entries, key.eval ctx env = .ok place ∧
      written.eval ctx env = .ok value ∧ state.maps.lookup name = some entries ∧
      setMap state name (updateAssoc (Value.pack keyTy place) (Value.pack ty value) entries) =
        after := by
  simp only [runEffectWithEnv] at ran
  obtain ⟨place, first, ran⟩ := bind_ok.mp ran
  obtain ⟨value, second, ran⟩ := bind_ok.mp ran
  split at ran <;> first | contradiction | skip
  rename_i entries stored
  obtain ⟨_, _, ran⟩ := bind_ok.mp ran
  cases ran
  exact ⟨rfl, place, value, entries, first, second, stored, rfl⟩

section Lists
variable {β : Type} {key : String} {rows : List (String × β)}

private theorem filtered (found : (rows.lookup key).isSome = true) :
    (rows.filter fun row => !(row.1 == key)).length < rows.length := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  exact List.length_filter_lt_length_iff_exists.mpr ⟨(key, value), by simp, by simp⟩

private theorem many {keys : List String} (distinct : keys.Nodup)
    (present : ∀ name ∈ keys, (rows.lookup name).isSome = true) : keys.length ≤ rows.length := by
  induction keys generalizing rows with
  | nil => exact Nat.zero_le _
  | cons key keys ih =>
    obtain ⟨apart, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨here, present⟩ := List.forall_mem_cons.mp present
    refine Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih distinct fun other inside => ?_)
      (filtered here))
    obtain ⟨value, _⟩ := Option.isSome_iff_exists.mp here
    have ne : other ≠ key := fun same => apart (same ▸ inside)
    have kept := lookup_update key other value rows
    rw [updateAssoc, List.lookup_cons, beq_false_of_ne ne, ite_eq_right ne] at kept
    exact (congrArg Option.isSome kept).trans (present other inside)

theorem updated_length {keys : List String} {value : β} (distinct : keys.Nodup)
    (present : ∀ name ∈ keys, (rows.lookup name).isSome = true) (inside : key ∈ keys)
    (full : rows.length = keys.length) : (updateAssoc key value rows).length = rows.length := by
  have most := filtered (present key inside)
  have least := many (rows := updateAssoc key value rows) distinct fun name there => by
    rw [lookup_update]
    split
    · rfl
    · exact present name there
  rw [updateAssoc, List.length_cons] at least ⊢
  omega

end Lists

end Noctium.Verification.Entry
