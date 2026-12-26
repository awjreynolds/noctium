import Noctium.Verification.ReuseReroute
import Noctium.Verification.ReuseHelpers

/-! Two lowerings of one source, side by side. The `shared` one may return a
cached name where the `apart` one emits the row again. `Matched` relates their
states: the allocator names pair up, and each accepted assignment of one side
gives an accepted assignment of the other that shows the same values. -/
namespace Noctium.Verification.ReuseReroute

section Lists

variable {related : α → β → Prop}

@[simp] theorem each_nil : Each related [] [] := .nil

@[simp] theorem each_cons {first : α} {second : β} {firsts : List α} {seconds : List β} :
    Each related (first :: firsts) (second :: seconds) ↔
      related first second ∧ Each related firsts seconds :=
  ⟨fun | .cons head tail => ⟨head, tail⟩, fun ⟨head, tail⟩ => .cons head tail⟩

@[simp] theorem each_nil_cons {second : β} {seconds : List β} :
    ¬ Each related [] (second :: seconds) := nofun

@[simp] theorem each_cons_nil {first : α} {firsts : List α} :
    ¬ Each related (first :: firsts) [] := nofun

theorem Each.length {firsts : List α} {seconds : List β} (each : Each related firsts seconds) :
    firsts.length = seconds.length := by
  induction each with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Each.mono {other : α → β → Prop} {firsts : List α} {seconds : List β}
    (each : Each related firsts seconds) (weaker : ∀ first second, related first second →
      other first second) : Each other firsts seconds := by
  induction each with
  | nil => exact .nil
  | cons head _ ih => exact .cons (weaker _ _ head) ih

theorem Each.append {firsts others : List α} {seconds more : List β}
    (left : Each related firsts seconds) (right : Each related others more) :
    Each related (firsts ++ others) (seconds ++ more) := by
  induction left with
  | nil => exact right
  | cons head _ ih => exact .cons head ih

theorem Each.reverse {firsts : List α} {seconds : List β} (each : Each related firsts seconds) :
    Each related firsts.reverse seconds.reverse := by
  induction each with
  | nil => exact .nil
  | cons head _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact ih.append (.cons head .nil)

theorem Each.take {firsts : List α} {seconds : List β} (each : Each related firsts seconds)
    (count : Nat) : Each related (firsts.take count) (seconds.take count) := by
  induction each generalizing count with
  | nil => simp
  | cons head _ ih => cases count <;> simp [head, ih]

theorem Each.drop {firsts : List α} {seconds : List β} (each : Each related firsts seconds)
    (count : Nat) : Each related (firsts.drop count) (seconds.drop count) := by
  induction each generalizing count with
  | nil => simp
  | cons head tail ih => cases count <;> simp [head, tail, ih]

theorem Each.member {firsts : List α} {seconds : List β} (each : Each related firsts seconds)
    {second : β} (member : second ∈ seconds) : ∃ first ∈ firsts, related first second := by
  induction each with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, by simp, head⟩
    · obtain ⟨first, inside, held⟩ := ih later
      exact ⟨first, List.mem_cons_of_mem _ inside, held⟩

theorem Each.partner {firsts : List α} {seconds : List β} (each : Each related firsts seconds)
    {first : α} (member : first ∈ firsts) : ∃ second ∈ seconds, related first second := by
  induction each with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, by simp, head⟩
    · obtain ⟨second, inside, held⟩ := ih later
      exact ⟨second, List.mem_cons_of_mem _ inside, held⟩

theorem Each.of_map {items : List γ} {first : γ → α} {second : γ → β}
    (all : ∀ item ∈ items, related (first item) (second item)) :
    Each related (items.map first) (items.map second) := by
  induction items with
  | nil => exact .nil
  | cons item rest ih =>
    exact .cons (all item (by simp)) (ih fun other member => all other (List.mem_cons_of_mem _ member))

end Lists

end Noctium.Verification.ReuseReroute

namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute

/-- Pairs of allocator indices: the shared name and the name that stands for it. -/
abbrev Pairs := List (Nat × Nat)

/-- The two texts are one constant or input name, or a pair of allocator names. -/
def Linked (pairs : Pairs) (shared apart : String) : Prop :=
  (shared = apart ∧ ¬ Named shared) ∨
    ∃ pair ∈ pairs, shared = freshName pair.1 ∧ apart = freshName pair.2

theorem Linked.mono {pairs more : Pairs} {shared apart : String}
    (linked : Linked pairs shared apart) (subset : pairs ⊆ more) : Linked more shared apart :=
  linked.imp_right fun ⟨pair, member, same⟩ => ⟨pair, subset member, same⟩

theorem Linked.quiet (pairs : Pairs) {text : String} (plain : ¬ Named text) :
    Linked pairs text text := .inl ⟨rfl, plain⟩

theorem Linked.fresh {pairs : Pairs} {first second : Nat} (member : (first, second) ∈ pairs) :
    Linked pairs (freshName first) (freshName second) := .inr ⟨_, member, rfl, rfl⟩

theorem not_named {text : String} (below : ∀ next, Below next text) : ¬ Named text :=
  fun ⟨index, same⟩ => below 0 index (Nat.zero_le _) same

/-- A text that is not an allocator name is the same on both sides. -/
theorem Linked.fixed {pairs : Pairs} {shared apart : String} (linked : Linked pairs shared apart)
    (plain : ¬ Named shared ∨ ¬ Named apart) : shared = apart := by
  rcases linked with ⟨same, _⟩ | ⟨pair, _, rfl, rfl⟩
  · exact same
  · exact (plain.elim (· ⟨_, rfl⟩) (· ⟨_, rfl⟩)).elim

/-- The assignments agree on every pair and on every name the allocator does not make. -/
structure Fits (pairs : Pairs) (shared apart : Values) : Prop where
  paired : ∀ pair ∈ pairs, shared (freshName pair.1) = apart (freshName pair.2)
  fixed : ∀ name, ¬ Named name → shared name = apart name

theorem Fits.fewer {pairs more : Pairs} {shared apart : Values} (fits : Fits more shared apart)
    (subset : pairs ⊆ more) : Fits pairs shared apart :=
  ⟨fun pair member => fits.paired pair (subset member), fits.fixed⟩

theorem Fits.value {pairs : Pairs} {shared apart : Values} (fits : Fits pairs shared apart)
    {first second : String} (linked : Linked pairs first second) :
    shared first = apart second := by
  rcases linked with ⟨rfl, plain⟩ | ⟨pair, member, rfl, rfl⟩
  · exact fits.fixed _ plain
  · exact fits.paired pair member

theorem Fits.read {pairs : Pairs} {shared apart : Values} (fits : Fits pairs shared apart)
    {first second : String} (linked : Linked pairs first second) :
    readText shared first = readText apart second := by
  rcases linked with ⟨rfl, plain⟩ | ⟨pair, member, rfl, rfl⟩
  · unfold readText
    rw [fits.fixed _ plain]
  · rw [readText_fresh, readText_fresh, fits.paired pair member]

theorem each_get {pairs : Pairs} {firsts seconds : List String}
    (each : Each (Linked pairs) firsts seconds) (index : Nat) :
    Linked pairs firsts[index]! seconds[index]! := by
  induction each generalizing index with
  | nil => exact .quiet _ (not_named ReuseTactic.below_empty)
  | cons head _ ih =>
    cases index with
    | zero => exact head
    | succ index => simpa using ih index

theorem each_headD {pairs : Pairs} {firsts seconds : List String}
    (each : Each (Linked pairs) firsts seconds) :
    Linked pairs (firsts.headD "") (seconds.headD "") := by
  cases each with
  | nil => exact .quiet _ (not_named ReuseTactic.below_empty)
  | cons head _ => exact head

theorem Fits.values {pairs : Pairs} {shared apart : Values} (fits : Fits pairs shared apart)
    {first second : List String} (linked : Each (Linked pairs) first second) :
    first.map shared = second.map apart := by
  induction linked with
  | nil => rfl
  | cons head _ ih => rw [List.map_cons, List.map_cons, fits.value head, ih]

theorem Fits.reads {pairs : Pairs} {shared apart : Values} (fits : Fits pairs shared apart)
    {first second : List String} (linked : Each (Linked pairs) first second) :
    readTexts shared first = readTexts apart second := by
  unfold readTexts
  induction linked with
  | nil => rfl
  | cons head _ ih => rw [List.mapM_cons, List.mapM_cons, fits.read head, ih]

section Rows

/-- Every field of a row that holds names. -/
def nameLabels : List String := ["output", "outputs", "a", "b", "bit", "val", "vals", "input",
  "inputs", "bytes", "point", "scalar", "native", "cond", "guard"]

/-- One field of a row on both sides. -/
def FieldLinked (pairs : Pairs) (shared apart : String × Json) : Prop :=
  shared.1 = apart.1 ∧
    ((shared.2 = apart.2 ∧ (shared.1 ∉ nameLabels ∨ ReuseSemantics.texts apart.2 = none)) ∨
      ∃ first second, ReuseSemantics.texts shared.2 = some first ∧ ReuseSemantics.texts apart.2 = some second ∧
        shared.1 ∈ nameLabels ∧ Each (Linked pairs) first second)

/-- Two rows of one operation with the same constants and paired names. -/
structure Mirror (pairs : Pairs) (shared apart : Json) : Prop where
  parameters : parameters shared = parameters apart
  outputs : Each (Linked pairs) (outputs shared) (outputs apart)
  operands : ∀ first second, Fits pairs first second →
    operands first shared = operands second apart
  names : (∀ name ∈ mentions shared, ∃ other, Linked pairs name other) ∧
    ∀ name ∈ mentions apart, ∃ other, Linked pairs other name

private def pick (name : String) (entry : String × Json) : Option Json :=
  if entry.1 = name then some entry.2 else none

private theorem last_cons (entry : String × Json) (fields : List (String × Json)) (name : String) :
    (entry :: fields).reverse.findSome? (pick name) =
      (fields.reverse.findSome? (pick name)).or (pick name entry) := by
  rw [List.reverse_cons, List.findSome?_append]
  congr 1
  rw [List.findSome?_cons, List.findSome?_nil]
  split <;> simp_all

/-- One looked up field on both sides. -/
private def Found (pairs : Pairs) (name : String) (shared apart : Option Json) : Prop :=
  (shared = apart ∧ (name ∉ nameLabels ∨ apart.bind ReuseSemantics.texts = none)) ∨
    ∃ first second, shared.bind ReuseSemantics.texts = some first ∧ apart.bind ReuseSemantics.texts = some second ∧
      name ∈ nameLabels ∧ Each (Linked pairs) first second

private theorem fields_found {pairs : Pairs} {shared apart : List (String × Json)}
    (linked : Each (FieldLinked pairs) shared apart) (name : String) :
    Found pairs name (shared.reverse.findSome? (pick name))
      (apart.reverse.findSome? (pick name)) ∧
    ((shared.reverse.findSome? (pick name)).isSome = (apart.reverse.findSome? (pick name)).isSome)
    := by
  induction linked with
  | nil => exact ⟨.inl ⟨rfl, .inr rfl⟩, rfl⟩
  | @cons first second firsts seconds head _ ih =>
    rw [last_cons, last_cons]
    obtain ⟨found, both⟩ := ih
    cases left : firsts.reverse.findSome? (pick name) with
    | some value =>
      rw [left] at both found
      obtain ⟨other, right⟩ := Option.isSome_iff_exists.mp both.symm
      rw [right] at found ⊢
      exact ⟨found, rfl⟩
    | none =>
      rw [left] at both
      have right := Option.not_isSome_iff_eq_none.mp (by rw [← both]; simp)
      rw [right]
      simp only [Option.none_or]
      obtain ⟨label, body⟩ := head
      unfold pick
      by_cases here : first.1 = name
      · rw [ite_eq_left here, ite_eq_left (label ▸ here)]
        subst here
        refine ⟨?_, rfl⟩
        rcases body with ⟨same, plain⟩ | ⟨olds, news, one, two, inside, each⟩
        · exact .inl ⟨congrArg some same, plain⟩
        · exact .inr ⟨olds, news, one, two, inside, each⟩
      · rw [ite_eq_right here, ite_eq_right (label ▸ here)]
        exact ⟨.inl ⟨rfl, .inr rfl⟩, rfl⟩

private theorem field_found {pairs : Pairs} {op : String} {shared apart : List (String × Json)}
    (linked : Each (FieldLinked pairs) shared apart) (plain : ("op" : String) ∉ nameLabels)
    (name : String) :
    Found pairs name (field (instruction op shared) name) (field (instruction op apart) name) ∧
      (field (instruction op shared) name).isSome = (field (instruction op apart) name).isSome := by
  unfold instruction
  rw [field_mkObj, field_mkObj]
  exact fields_found (.cons ⟨rfl, .inl ⟨rfl, .inl plain⟩⟩ linked) name

theorem Mirror.row {pairs : Pairs} {op : String} {shared apart : List (String × Json)}
    (linked : Each (FieldLinked pairs) shared apart) :
    Mirror pairs (instruction op shared) (instruction op apart) := by
  have found := field_found (op := op) linked (by decide)
  have fixed : ∀ name, name ∉ nameLabels →
      field (instruction op shared) name = field (instruction op apart) name := fun name plain =>
    (found name).1.elim And.left fun ⟨_, _, _, _, inside, _⟩ => absurd inside plain
  have listed : ∀ name, Each (Linked pairs) (((field (instruction op shared) name).bind ReuseSemantics.texts).getD [])
      (((field (instruction op apart) name).bind ReuseSemantics.texts).getD []) ∨ name ∉ nameLabels := by
    intro name
    rcases (found name).1 with ⟨same, plain | empty⟩ | ⟨first, second, one, two, _, each⟩
    · exact .inr plain
    · rw [same, empty]; exact .inl .nil
    · rw [one, two]; exact .inl each
  refine ⟨?_, ?_, fun first second fits => ?_, fun name shown => ?_, fun name shown => ?_⟩
  · simp only [ReuseSemantics.parameters, Parameters.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fixed _ (by decide)
  · have one := (listed "output").resolve_right (by decide)
    have two := (listed "outputs").resolve_right (by decide)
    have both := (found "output").2
    unfold ReuseSemantics.outputs
    cases left : field (instruction op shared) "output" with
    | none =>
      rw [left] at both
      have right : field (instruction op apart) "output" = none :=
        Option.not_isSome_iff_eq_none.mp (by rw [← both]; simp)
      rw [right]
      exact two
    | some value =>
      rw [left] at both one
      obtain ⟨other, right⟩ := Option.isSome_iff_exists.mp both.symm
      rw [right] at one ⊢
      exact one
  · have reads : ∀ name, name ∈ nameLabels → readField first (instruction op shared) name =
        readField second (instruction op apart) name := by
      intro name inside
      unfold readField
      rcases (found name).1 with ⟨same, plain | empty⟩ | ⟨olds, news, one, two, _, each⟩
      · exact absurd inside plain
      · rw [same, empty]; rfl
      · rw [one, two]; exact fits.reads each
    simp only [ReuseSemantics.operands, Operands.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact reads _ (by decide)
  · have held : ∀ label ∈ nameLabels,
        name ∈ ((field (instruction op shared) label).bind ReuseSemantics.texts).getD [] →
          ∃ other, Linked pairs name other := fun label inside member =>
      have ⟨other, _, link⟩ := ((listed label).resolve_right (absurd inside)).partner member
      ⟨other, link⟩
    rcases List.mem_append.mp shown with output | operand
    · unfold ReuseSemantics.outputs at output
      split at output
      · next value same => exact held "output" (by decide) (by simpa [same] using output)
      · exact held "outputs" (by decide) output
    · obtain ⟨label, inside, member⟩ := List.mem_flatMap.mp operand
      exact held label (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)) member
  · have held : ∀ label ∈ nameLabels,
        name ∈ ((field (instruction op apart) label).bind ReuseSemantics.texts).getD [] →
          ∃ other, Linked pairs other name := fun label inside member =>
      have ⟨other, _, link⟩ := ((listed label).resolve_right (absurd inside)).member member
      ⟨other, link⟩
    rcases List.mem_append.mp shown with output | operand
    · unfold ReuseSemantics.outputs at output
      split at output
      · next value same => exact held "output" (by decide) (by simpa [same] using output)
      · exact held "outputs" (by decide) output
    · obtain ⟨label, inside, member⟩ := List.mem_flatMap.mp operand
      exact held label (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)) member

theorem FieldLinked.constant (pairs : Pairs) {name : String} (value : Json)
    (plain : name ∉ nameLabels ∨ ReuseSemantics.texts value = none := by first | exact .inl (by decide) | exact .inr rfl) :
    FieldLinked pairs (name, value) (name, value) := ⟨rfl, .inl ⟨rfl, plain⟩⟩

theorem FieldLinked.text {pairs : Pairs} {name first second : String}
    (linked : Linked pairs first second) (inside : name ∈ nameLabels := by decide) :
    FieldLinked pairs (name, toJson first) (name, toJson second) :=
  ⟨rfl, .inr ⟨[first], [second], rfl, rfl, inside, .cons linked .nil⟩⟩

theorem FieldLinked.list {pairs : Pairs} {name : String} {first second : List String}
    (linked : Each (Linked pairs) first second) (inside : name ∈ nameLabels := by decide) :
    FieldLinked pairs (name, toJson first) (name, toJson second) :=
  ⟨rfl, .inr ⟨first, second, texts_list _, texts_list _, inside, linked⟩⟩

theorem FieldLinked.mono {pairs more : Pairs} {shared apart : String × Json}
    (linked : FieldLinked pairs shared apart) (subset : pairs ⊆ more) :
    FieldLinked more shared apart :=
  ⟨linked.1, linked.2.imp_right fun ⟨first, second, one, two, inside, each⟩ =>
    ⟨first, second, one, two, inside, each.mono fun _ _ link => link.mono subset⟩⟩

theorem Mirror.isInput {pairs : Pairs} {shared apart : Json} (mirror : Mirror pairs shared apart) :
    isInput shared = isInput apart ∧ observed shared = observed apart := by
  have op : field shared "op" = field apart "op" := congrArg Parameters.op mirror.parameters
  unfold observed ReuseSemantics.isInput opcode
  rw [op]
  exact ⟨rfl, rfl⟩

theorem Mirror.holds {pairs : Pairs} {shared apart : Json} (mirror : Mirror pairs shared apart)
    {evaluate : Evaluator} {first second : Values} (fits : Fits pairs first second) :
    Holds evaluate first shared ↔ Holds evaluate second apart := by
  unfold Holds
  rw [mirror.isInput.1, mirror.parameters, mirror.operands _ _ fits, fits.values mirror.outputs]

end Rows

end Noctium.Verification.ReuseTwin
