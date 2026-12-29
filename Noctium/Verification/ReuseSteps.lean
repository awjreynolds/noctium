import Noctium.Verification.ReuseFree
import Noctium.Verification.ReuseMatched

/-! One lowering step at a time, with reuse and without. Each rule says that two
matched states stay matched and that the two results are paired. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers

section Keys

/-- The number of field elements that encode a value of a named curve type. -/
def foreignWidth (type : String) : Nat :=
  let curves : List Foreign.Curve := [.secp256k1, .secp256r1, .curve25519]
  let kinds := curves.flatMap fun curve => [Foreign.Kind.base curve, .scalar curve, .point curve]
  ((kinds.find? (·.nativeName == type)).map (·.encodedFieldCount)).getD 0

theorem foreignWidth_kind (kind : Foreign.Kind) :
    foreignWidth kind.nativeName = kind.encodedFieldCount := by
  cases kind with | base curve | scalar curve | point curve => cases curve <;> decide

/-- The number of outputs of the row behind a key. -/
def width (key : Zkir.ExpressionKey) : Nat :=
  match family key.1 with
  | "encode_bytes32" => 2
  | "encode_bytes" => bytesChunkCount ((detail key.1).toNat?.getD 0)
  | "encode_foreign" => foreignWidth (detail key.1)
  | _ => 1

theorem width_single {key : Zkir.ExpressionKey} {stem : String} (named : family key.1 = stem)
    (ordinary : stem ∉ ["native_to_bool", "typed_bool", "from_coordinates_jubjub",
      "encode_foreign", "encode_bytes32", "encode_bytes"]) :
    width key = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ordinary
  unfold width
  rw [named]
  split <;> simp_all

variable {pairs : Pairs}

/-- Keys that differ only in paired operands give rows that differ only there. -/
theorem keyBody_linked (layout : String → Json) (name : String) (number : Option Nat)
    {first second : List String} (linked : Each (Linked pairs) first second)
    (literal : family name = "load_constant" → first = second) :
    ∀ body, keyBody layout (name, first, number) = some body →
      ∃ other, keyBody layout (name, second, number) = some other ∧ body.op = other.op ∧
        body.plural = other.plural ∧ Each (FieldLinked pairs) body.fixed other.fixed := by
  have a := each_headD linked
  have b := each_headD (linked.drop 1)
  have c := each_headD (linked.drop 2)
  have length := linked.length
  intro body found
  unfold keyBody at found ⊢
  dsimp only at found ⊢
  split at found
  all_goals first
    | cases found; done
    | skip
  all_goals
    cases found
    rename_i stem
    try cases literal stem
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp only [digestAlignment, length, each_cons, each_nil, and_true]
    repeat' first
      | exact FieldLinked.text a
      | exact FieldLinked.text b
      | exact FieldLinked.text c
      | exact FieldLinked.list linked
      | exact FieldLinked.constant _ _
      | refine And.intro ?_ ?_

/-- Two rows with paired operands compute equal results, whatever they name them. -/
theorem rows_compute {body other : Body} (op : body.op = other.op)
    (plural : body.plural = other.plural) (fixed : Each (FieldLinked pairs) body.fixed other.fixed)
    {one two : Values} (fits : Fits pairs one two) (outs others : List String) :
    parameters (body.row outs) = parameters (other.row others) ∧
      operands one (body.row outs) = operands two (other.row others) := by
  have quiet : FieldLinked pairs
      (if body.plural then ("outputs", toJson ([] : List String)) else ("output", toJson ""))
      (if other.plural then ("outputs", toJson ([] : List String)) else ("output", toJson "")) := by
    rw [← plural]
    split
    · exact .list .nil
    · exact .text (.quiet _ (not_named ReuseTactic.below_empty))
  have mirror : Mirror pairs (body.row []) (other.row []) := by
    unfold Body.row
    rw [op]
    exact .row (fixed.append (.cons quiet .nil))
  exact ⟨(body.parameters_row outs []).trans
      (mirror.parameters.trans (other.parameters_row [] others)),
    (body.operands_row one outs []).trans
      ((mirror.operands one two fits).trans (other.operands_row two [] others))⟩

theorem keyRow_computes {layout : String → Json} {name : String} {number : Option Nat}
    {first second : List String} (linked : Each (Linked pairs) first second)
    (literal : family name = "load_constant" → first = second) {body : Body}
    (found : keyBody layout (name, first, number) = some body)
    {one two : Values} (fits : Fits pairs one two) (outs others : List String) :
    parameters (keyRow layout (name, first, number) outs) =
        parameters (keyRow layout (name, second, number) others) ∧
      operands one (keyRow layout (name, first, number) outs) =
        operands two (keyRow layout (name, second, number) others) := by
  obtain ⟨other, same, op, plural, fixed⟩ := keyBody_linked layout name number linked literal
    body found
  unfold keyRow
  rw [found, same]
  exact rows_compute op plural fixed fits outs others

end Keys

section States

variable {layout : String → Json}

/-- The row behind a cached name is in the output and has as many results as the
lowerer asks for. A rejected lowering has no accepted program. -/
def Sized (layout : String → Json) (state : LowerState) (key : Zkir.ExpressionKey)
    (out : String) : Prop :=
  Rejected state ∨ (compound key = false → ∃ outs, outs.length = width key ∧
    outs[position key]? = some out ∧ keyRow layout key outs ∈ state.instructions.toList)

theorem Sized.grows {before after : LowerState} {key : Zkir.ExpressionKey} {out : String}
    (sized : Sized layout before key out) (grows : Grows before after) :
    Sized layout after key out :=
  sized.imp (·.grows grows) fun held simple =>
    have ⟨outs, count, place, row⟩ := held simple
    ⟨outs, count, place, grows.member row⟩

/-- Two byte operands of one form with paired texts. -/
def LinkedBytes (pairs : Pairs) (shared apart : ByteOperands) : Prop :=
  shared.packed = apart.packed ∧ Each (Linked pairs) shared.values apart.values

/-- A lowering with reuse and one without, at the same point of one source. -/
structure Matched (layout : String → Json) (pairs : Pairs) (shared apart : LowerState) : Prop where
  left : ∀ pair ∈ pairs, pair.1 < shared.next
  right : ∀ pair ∈ pairs, pair.2 < apart.next
  single : (pairs.map Prod.snd).Nodup
  names : ∀ raw ∈ apart.instructions.toList, ∀ name ∈ mentions raw, Below apart.next name
  aliases : Each (fun one two => one.1 = two.1 ∧ Linked pairs one.2 two.2)
    shared.aliases apart.aliases
  byteAliases : Each (fun one two => one.1 = two.1 ∧ LinkedBytes pairs one.2 two.2)
    shared.byteAliases apart.byteAliases
  sized : ∀ key out, (key, out) ∈ shared.expressions → Sized layout shared key out
  behaves : Rejected shared ∨
    Behaves pairs shared.instructions.toList apart.instructions.toList

theorem matched_empty : Matched layout [] {} {} where
  left := by simp
  right := by simp
  single := .nil
  names := by simp
  aliases := .nil
  byteAliases := .nil
  sized := by simp
  behaves := .inr (by rw [LowerState.instructions_empty]; exact behaves_empty)

theorem LinkedBytes.mono {pairs more : Pairs} {shared apart : ByteOperands}
    (linked : LinkedBytes pairs shared apart) (subset : pairs ⊆ more) :
    LinkedBytes more shared apart :=
  ⟨linked.1, linked.2.mono fun _ _ link => link.mono subset⟩

/-- A state reached by appending rows and names, in the same scope. -/
theorem Matched.move {pairs more : Pairs} {shared apart later other : LowerState}
    (matched : Matched layout pairs shared apart) (subset : pairs ⊆ more)
    (grows : Grows shared later) (left : ∀ pair ∈ more, pair.1 < later.next)
    (right : ∀ pair ∈ more, pair.2 < other.next) (single : (more.map Prod.snd).Nodup)
    (names : ∀ raw ∈ other.instructions.toList, ∀ name ∈ mentions raw, Below other.next name)
    (scope : later.aliases = shared.aliases ∧ later.byteAliases = shared.byteAliases)
    (others : other.aliases = apart.aliases ∧ other.byteAliases = apart.byteAliases)
    (entries : ∀ key out, (key, out) ∈ later.expressions →
      (key, out) ∈ shared.expressions ∨ Sized layout later key out)
    (behaves : Rejected later ∨
      (Behaves pairs shared.instructions.toList apart.instructions.toList →
        Behaves more later.instructions.toList other.instructions.toList)) :
    Matched layout more later other where
  left := left
  right := right
  single := single
  names := names
  aliases := by
    rw [scope.1, others.1]
    exact matched.aliases.mono fun _ _ held => ⟨held.1, held.2.mono subset⟩
  byteAliases := by
    rw [scope.2, others.2]
    exact matched.byteAliases.mono fun _ _ held => ⟨held.1, held.2.mono subset⟩
  sized := fun key out member => (entries key out member).elim
    (fun old => (matched.sized key out old).grows grows) id
  behaves := behaves.elim .inl fun step =>
    matched.behaves.elim (fun rejected => .inl (rejected.grows grows)) fun held => .inr (step held)

theorem Linked.below {pairs : Pairs} {shared apart : LowerState}
    (matched : Matched layout pairs shared apart) {first second : String}
    (linked : Linked pairs first second) :
    Below shared.next first ∧ Below apart.next second := by
  rcases linked with ⟨rfl, plain⟩ | ⟨pair, member, rfl, rfl⟩
  · exact ⟨fun index _ same => plain ⟨index, same⟩, fun index _ same => plain ⟨index, same⟩⟩
  · exact ⟨.fresh (matched.left pair member), .fresh (matched.right pair member)⟩

theorem Matched.unused {pairs : Pairs} {shared apart : LowerState}
    (matched : Matched layout pairs shared apart) {index : Nat} (new : apart.next ≤ index) :
    Unused index apart.instructions.toList :=
  fun raw member name shown => matched.names raw member name shown index new

end States

/-- How two results of one kind are paired. -/
class Alike (α : Type) where
  alike : Pairs → α → α → Prop
  mono : ∀ {pairs more first second}, alike pairs first second → pairs ⊆ more →
    alike more first second

export Alike (alike)

instance : Alike String := ⟨Linked, Linked.mono⟩
instance : Alike (List String) :=
  ⟨fun pairs => Each (Linked pairs), fun each subset => each.mono fun _ _ link => link.mono subset⟩
instance : Alike (String × String) :=
  ⟨fun pairs one two => Linked pairs one.1 two.1 ∧ Linked pairs one.2 two.2,
    fun held subset => ⟨held.1.mono subset, held.2.mono subset⟩⟩
instance : Alike ByteOperands := ⟨LinkedBytes, LinkedBytes.mono⟩
instance : Alike PUnit := ⟨fun _ _ _ => True, fun _ _ => trivial⟩
instance : Alike (Option String) :=
  ⟨fun pairs one two => Each (Linked pairs) one.toList two.toList,
    fun each subset => each.mono fun _ _ link => link.mono subset⟩
instance [Alike α] : Alike (ForInStep α) :=
  ⟨fun pairs one two => match one, two with
    | .done one, .done two | .yield one, .yield two => alike pairs one two
    | _, _ => False,
    fun {_ _ one two} held subset => by cases one <;> cases two <;> first
      | exact Alike.mono held subset
      | exact held.elim⟩

/-- No fact about the scope. -/
abbrev Anywhere : LowerState → Prop := fun _ => True

/-- `shared` reuses rows and `apart` does not. From matched states whose inputs
meet `context`, both end in matched states with paired results. `start` is a fact
about the scope of the shared state. -/
def Twin [Alike α] (layout : String → Json) (start : LowerState → Prop)
    (context : Pairs → LowerState → Prop) (shared apart : StateM LowerState α) : Prop :=
  ∀ one two pairs, start one → Traced layout one → Matched layout pairs one two →
    (∀ more later, pairs ⊆ more → Grows one later → context more later) →
    ∃ more, pairs ⊆ more ∧ Traced layout (shared.run one).2 ∧ Grows one (shared.run one).2 ∧
      Matched layout more (shared.run one).2 (apart.run two).2 ∧
      alike more (shared.run one).1 (apart.run two).1

section Rules

variable {layout : String → Json} {start : LowerState → Prop} {context : Pairs → LowerState → Prop}

theorem Twin.pure [Alike α] {first second : α}
    (known : ∀ pairs state, context pairs state → alike pairs first second) :
    Twin layout start context (Pure.pure first) (Pure.pure second) :=
  fun one _ pairs _ traced matched holds => ⟨pairs, List.Subset.refl _, traced, .refl _, matched,
    known _ _ (holds pairs one (List.Subset.refl _) (.refl _))⟩

/-- Run two steps in turn. The first must keep the scope facts `start` states. -/
theorem Twin.bindIn [Alike α] [Alike β] {first other : StateM LowerState α}
    {next rest : α → StateM LowerState β} (head : Twin layout start context first other)
    (stays : ∀ state, start state → Traced layout (first.run state).2 →
      Grows state (first.run state).2 → start (first.run state).2)
    (tail : ∀ value paired, Twin layout start
      (fun pairs state => alike pairs value paired ∧ context pairs state) (next value)
        (rest paired)) :
    Twin layout start context (first >>= next) (other >>= rest) := by
  intro one two pairs begins traced matched holds
  obtain ⟨more, subset, middle, grows, still, paired⟩ := head one two pairs begins traced matched holds
  obtain ⟨last, wider, final, onward, done, result⟩ := tail _ _ _ _ more (stays _ begins middle grows)
    middle still fun last later inside after => ⟨Alike.mono paired inside,
      holds last later (List.Subset.trans subset inside) (grows.trans after)⟩
  exact ⟨last, List.Subset.trans subset wider, final, grows.trans onward, done, result⟩

/-- Steps that need no scope facts run anywhere. -/
theorem Twin.anywhere [Alike α] {first second : StateM LowerState α}
    (twin : Twin layout Anywhere context first second) : Twin layout start context first second :=
  fun one two pairs _ => twin one two pairs trivial

theorem Twin.weaken [Alike α] {needed : Pairs → LowerState → Prop} {first second : StateM LowerState α}
    (twin : Twin layout start needed first second)
    (weaker : ∀ pairs state, context pairs state → needed pairs state) :
    Twin layout start context first second :=
  fun one two pairs begins traced matched holds => twin one two pairs begins traced matched
    fun more later subset grows => weaker _ _ (holds more later subset grows)

theorem Twin.bind [Alike α] [Alike β] {first other : StateM LowerState α}
    {next rest : α → StateM LowerState β} (head : Twin layout Anywhere context first other)
    (tail : ∀ value paired, Twin layout Anywhere
      (fun pairs state => alike pairs value paired ∧ context pairs state) (next value)
        (rest paired)) :
    Twin layout Anywhere context (first >>= next) (other >>= rest) :=
  head.bindIn (fun _ _ _ _ => trivial) tail

end Rules

end Noctium.Verification.ReuseTwin
