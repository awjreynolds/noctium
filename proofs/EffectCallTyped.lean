import proofs.EffectCallCircuit
import proofs.EffectCallSource

namespace Noctium.EffectCall

open Verification.NativeRelation

def TypedValue (ctx : EvalContext) (ty : Ty) (value : Value) : Prop :=
  Typed ctx [("value", value)] {name := "value", ty, visibility := .«public»}

def TypedFields (ctx : EvalContext) : List Ty → List Value → Prop
  | [], [] => True
  | ty :: tys, v :: vs => TypedValue ctx ty v ∧ TypedFields ctx tys vs
  | _, _ => False

def TypedKey (ctx : EvalContext) : Key → Value → Prop
  | .scalar ty, v => TypedValue ctx ty v
  | .record tys, .record fields => ∃ vs, fields.mapM fieldValue = some vs ∧ TypedFields ctx tys vs
  | .record _, _ => False

def TypedTree (ctx : EvalContext) : Shape → LedgerValue → Prop
  | .null, .null => True
  | .scalar ty, .scalar v => TypedValue ctx ty v
  | .counter, .scalar v => TypedValue ctx (.uint (2 ^ 64 - 1)) v
  | .record type tys, .composite found vs => found = type ∧ TypedFields ctx tys vs
  | .list tys, .list entries => entries.length < 2 ^ 64 ∧ ∀ vs ∈ entries, TypedFields ctx tys vs
  | .map key value, .map entries =>
    ∀ e ∈ entries, TypedKey ctx key e.1 ∧ TypedTree ctx value e.2
  | _, _ => False

def TypedState (ctx : EvalContext) (decls : List StateDecl) (state : LedgerState) : Prop :=
  ∀ d ∈ decls, ∃ s v, declShape d = some s ∧ stored state d = some v ∧ TypedTree ctx s v

def encodable : Ty → _root_.Bool
  | .native | .bool | .bytes 32 => Bool.true
  | .uint maximum => maximum ≤ ScalarPolicy.maxUint
  | _ => Bool.false

def Key.encodable : Key → _root_.Bool
  | .scalar ty => EffectCall.encodable ty
  | .record tys => tys.all EffectCall.encodable

def Shape.encodable : Shape → _root_.Bool
  | .null | .counter => Bool.true
  | .scalar ty => EffectCall.encodable ty
  | .record _ tys | .list tys => tys.all EffectCall.encodable
  | .map key value => key.encodable && value.encodable

def storable (decls : List StateDecl) : _root_.Bool :=
  decls.all fun d => (declShape d).any Shape.encodable

variable {ctx : EvalContext} {decls : List StateDecl} {state : LedgerState}

theorem value_encodes (modulus : ctx.modulus = Field.modulus) {ty : Ty} {v : Value}
    (able : encodable ty = Bool.true) :
    (∃ c, encodeValue ty v = some c) ↔ TypedValue ctx ty v := by
  constructor
  · rintro ⟨_, found⟩
    obtain ⟨t, same, back, canon⟩ := encodeValue_typed (ctx := ctx) modulus found
    exact ⟨t, back, canon⟩
  · rintro ⟨t, back, canon⟩
    change v.as ty = some t at back
    rw [canonical_eq] at canon
    unfold encodable at able
    split at able <;> try contradiction
    all_goals cases v <;> try (simp_all [Value.as, encodeValue]; done)
    simp only [Value.as] at back
    split at back <;> try contradiction
    rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at fits
    obtain ⟨⟨rfl, long⟩, small⟩ := fits
    exact ⟨_, ite_eq_left ⟨long, fun b inside => Nat.lt_succ_of_le (small b inside)⟩⟩

theorem map_found {α β : Type} {f : α → β} {found : Option α} :
    (∃ b, found.map f = some b) ↔ ∃ a, found = some a := by
  cases found <;> simp

theorem fields_encode (modulus : ctx.modulus = Field.modulus) {tys : List Ty} {vs : List Value}
    (able : tys.all encodable = Bool.true) :
    (∃ c, encodeFields tys vs = some c) ↔ TypedFields ctx tys vs := by
  induction tys generalizing vs with
  | nil => cases vs <;> simp [encodeFields, TypedFields]
  | cons ty tys ih =>
    rw [List.all_cons, Bool.and_eq_true] at able
    cases vs with
    | nil => simp [encodeFields, TypedFields]
    | cons v vs =>
      change (∃ c, ((encodeValue ty v).bind fun c => (encodeFields tys vs).map fun d =>
        (⟨c.tags ++ d.tags, c.limbs ++ d.limbs⟩ : Cell)) = some c) ↔ _
      rw [TypedFields, ← value_encodes modulus able.1, ← ih able.2]
      cases encodeValue ty v <;> cases encodeFields tys vs <;> simp

theorem key_encodes (modulus : ctx.modulus = Field.modulus) {key : Key} {v : Value}
    (able : key.encodable = Bool.true) :
    (∃ c, encodeKey key v = some c) ↔ TypedKey ctx key v := by
  cases key with
  | «scalar» ty => exact value_encodes modulus able
  | «record» tys =>
    cases v with
    | «record» fields =>
      constructor
      · rintro ⟨c, found⟩
        obtain ⟨vs, values, found⟩ := Option.bind_eq_some_iff.mp found
        exact ⟨vs, values, (fields_encode modulus able).mp ⟨c, found⟩⟩
      · rintro ⟨vs, values, typed⟩
        obtain ⟨c, found⟩ := (fields_encode modulus able).mpr typed
        exact ⟨c, Option.bind_eq_some_iff.mpr ⟨vs, values, found⟩⟩
    | _ => simp [encodeKey, TypedKey]

theorem entries_encode {key : Value → Option Cell} {item : LedgerValue → Option Node}
    {entries : List (Value × LedgerValue)} :
    (∃ nodes, encodeEntries key item entries = some nodes) ↔
      ∀ e ∈ entries, (∃ c, key e.1 = some c) ∧ ∃ n, item e.2 = some n := by
  refine ⟨fun ⟨_, found⟩ => entries_typed found, fun each => ?_⟩
  induction entries with
  | nil => exact ⟨[], rfl⟩
  | cons e entries ih =>
    obtain ⟨⟨⟨c, one⟩, n, two⟩, others⟩ := List.forall_mem_cons.mp each
    obtain ⟨rest, tail⟩ := ih others
    exact ⟨_, encodeEntries_cons.mpr ⟨c, n, rest, one, two, tail, rfl⟩⟩

theorem list_encodes {item : List Value → Option Node} {entries : List (List Value)} :
    (∃ n, listNode item entries = some n) ↔ ∀ vs ∈ entries, ∃ n, item vs = some n := by
  induction entries with
  | nil => simp [listNode]
  | cons vs entries ih =>
    rw [List.forall_mem_cons, ← ih, listNode]
    cases item vs <;> cases listNode item entries <;> simp

theorem tree_encodes (modulus : ctx.modulus = Field.modulus) {s : Shape} {v : LedgerValue}
    (able : s.encodable = Bool.true) :
    (∃ n, encodeTree s v = some n) ↔ TypedTree ctx s v := by
  induction s generalizing v with
  | «null» => cases v <;> simp [encodeTree, TypedTree]
  | «scalar» ty =>
    cases v with
    | «scalar» v => exact map_found.trans (value_encodes modulus able)
    | _ => simp [encodeTree, TypedTree]
  | «counter» =>
    cases v with
    | «scalar» v =>
      rw [TypedTree, ← value_encodes modulus (by decide)]
      cases v with
      | «uint» maximum n =>
        constructor
        · rintro ⟨_, found⟩
          simp only [encodeTree, Option.ite_none_right_eq_some] at found
          exact ⟨_, ite_eq_left ⟨found.1.1.symm, by decide, found.1.1 ▸ found.1.2⟩⟩
        · rintro ⟨_, found⟩
          simp only [encodeValue, Option.ite_none_right_eq_some] at found
          exact ⟨_, ite_eq_left ⟨found.1.1.symm, found.1.1 ▸ found.1.2.2⟩⟩
      | _ => simp [encodeTree, encodeValue]
    | _ => simp [encodeTree, TypedTree]
  | «record» type tys =>
    cases v with
    | «composite» found vs =>
      rw [encodeTree, TypedTree]
      by_cases same : found = type
      · rw [ite_eq_left same]
        exact (map_found.trans (fields_encode modulus able)).trans ⟨(⟨same, ·⟩), And.right⟩
      · rw [ite_eq_right same]
        exact ⟨fun ⟨_, none_⟩ => (nomatch none_), fun typed => absurd typed.1 same⟩
    | _ => simp [encodeTree, TypedTree]
  | «list» tys =>
    cases v with
    | «list» entries =>
      rw [encodeTree, TypedTree]
      by_cases short : entries.length < 2 ^ 64
      · rw [ite_eq_left short, list_encodes]
        have each (vs : List Value) := map_found (f := Node.cell) |>.trans
          (fields_encode (vs := vs) modulus able)
        exact ⟨fun all => ⟨short, fun vs inside => (each vs).mp (all vs inside)⟩,
          fun typed vs inside => (each vs).mpr (typed.2 vs inside)⟩
      · rw [ite_eq_right short]
        exact ⟨fun ⟨_, none_⟩ => (nomatch none_), fun typed => absurd typed.1 short⟩
    | _ => simp [encodeTree, TypedTree]
  | «map» key value ih =>
    rw [Shape.encodable, Bool.and_eq_true] at able
    cases v with
    | «map» entries =>
      rw [encodeTree, TypedTree]
      refine map_found.trans (entries_encode.trans ?_)
      exact ⟨fun all e inside => ⟨(key_encodes modulus able.1).mp (all e inside).1,
          (ih able.2).mp (all e inside).2⟩,
        fun typed e inside => ⟨(key_encodes modulus able.1).mpr (typed e inside).1,
          (ih able.2).mpr (typed e inside).2⟩⟩
    | _ => simp [encodeTree, TypedTree]

theorem mapM_encodes {α β : Type} {f : α → Option β} {items : List α} :
    (∃ found, items.mapM f = some found) ↔ ∀ item ∈ items, ∃ b, f item = some b := by
  induction items with
  | nil => simp
  | cons item items ih =>
    rw [List.forall_mem_cons, ← ih, List.mapM_cons]
    cases f item <;> cases items.mapM f <;> simp

theorem state_encodes (modulus : ctx.modulus = Field.modulus)
    (able : storable decls = Bool.true) :
    (∃ xs, encodeState decls state = some xs) ↔ TypedState ctx decls state := by
  rw [encodeState, mapM_encodes]
  refine forall_congr' fun d => forall_congr' fun inside => ?_
  have able := List.all_eq_true.mp able d inside
  constructor
  · rintro ⟨n, found⟩
    obtain ⟨s, shape, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨v, held, encoded⟩ := Option.bind_eq_some_iff.mp found
    rw [shape] at able
    exact ⟨s, v, shape, held, (tree_encodes modulus able).mp ⟨n, encoded⟩⟩
  · rintro ⟨s, v, shape, held, typed⟩
    rw [shape] at able
    obtain ⟨n, encoded⟩ := (tree_encodes modulus able).mpr typed
    exact ⟨n, Option.bind_eq_some_iff.mpr ⟨s, shape,
      Option.bind_eq_some_iff.mpr ⟨v, held, encoded⟩⟩⟩

end Noctium.EffectCall
