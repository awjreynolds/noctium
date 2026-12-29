import Noctium.Verification.ReuseAdds
import Noctium.Verification.ReuseApartLedger

/-! The expressions inside an expression that the compiler lowers with it. Each
one is lowered where it is valid and in scope, on the way to the same rows. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow ReuseLowering ReuseProgram
  ReuseCompiled ReuseSites ReuseShipped ReuseWhole ReuseAdds

open Noctium.Backend.Zkir.Internal (lowerOpaqueBytes lowerOpaqueString lowerBytes lowerFabHashField lowerFabHashFields
  lowerBytes32VectorFields lowerNativeVectorFields rejectLowering)

macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerExpr _)
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerBytes _)
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerOpaqueBytes _)
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerOpaqueString _)
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerFabHashFields _ _)
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerFabHashField _ _)
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerNativeVectorFields _)
macro_rules | `(tactic| adds_known) => `(tactic| exact adds_lowerBytes32VectorFields _)

variable {layout : String → Json} {env : TypeEnv} {caps : Capabilities} {names : List String}

section Parts

/-- One field of a hashed record. -/
def fieldPart : Sigma Expr → Part
  | ⟨.bytes _, value⟩ => .bytes value
  | ⟨_, value⟩ => .value value

set_option maxHeartbeats 2000000 in
/-- The expressions that the compiler lowers with an expression that has one
native value. A byte of a widened or reversed string looks through the string. -/
def valueParts : Expr ty → List Part
  | .copyValue value | .foreignUnary _ value | .foreignEncodedField value _
  | .jubjubScalarFromNative value | .jubjubScalarToNative value | .jubjubMulGenerator value
  | .jubjubNeg value | .jubjubCoordinate value _ | .inv value | .cast _ value
  | .disclose _ value => [.value value]
  | .foreignBinary _ left right => [.value left, .value right]
  | .boolAnd left right | .boolOr left right | .boolXor left right
  | .jubjubFromCoordinates left right | .add left right | .mul left right | .sub left right
  | .poseidon2 _ left right => [.value left, .value right]
  | .jubjubMul left right => [.value left, .value right]
  | .jubjubAdd left right => [.value left, .value right]
  | .ult left right | .uadd left right | .umul left right | .usub left right => [.value left, .value right]
  | .opaqueBytesProjection value => [.opaqueBytes value]
  | .opaqueStringProjection value => [.opaqueString value]
  | .foreignFromBytes _ value | .fromBytes32 value | .fromBytes value => [.bytes value]
  | .bytesField value _ => [.bytes value]
  | .bytesAt (length := 32) (.toBytes32 value) _ => [.value value]
  | .bytesAt (length := 32) (.reverseBytes32 value) _ => [.bytes value]
  | .bytesAt value _ => [.bytes value]
  | .hashToCurve values | .transientHash values => values.map .value
  | .hashToCurveFab _ _ values | .transientHashFab _ _ values => values.map fieldPart
  | .transientCommitFab _ _ opening values => .value opening :: values.map fieldPart
  | @Expr.letE (.bytes _) _ _ value body => [.bytes value, .value body]
  | @Expr.letE .opaqueBytes _ _ value body => [.opaqueBytes value, .value body]
  | @Expr.letE .opaqueString _ _ value body => [.opaqueString value, .value body]
  | .letE _ value body => [.value value, .value body]
  | .assertE condition body => [.value condition, .value body]
  | .eq (ty := .opaqueBytes) left right => [.opaqueBytes left, .opaqueBytes right]
  | .eq (ty := .opaqueString) left right => [.opaqueString left, .opaqueString right]
  | .eq left right => [.value left, .value right]
  | .select condition yes no => [.value condition, .value yes, .value no]
  | _ => []

set_option maxHeartbeats 2000000 in
/-- The same for a byte string. -/
def bytesParts : Expr (.bytes length) → List Part
  | .disclose _ value | .copyValue value => [.bytes value]
  | .reverseBytes value | .sliceBytes value _ _ | .sha256 value | .sha512 value
  | .keccak256 value => [.bytes value]
  | .persistentHash32 value | .reverseBytes32 value => [.bytes value]
  | .concatBytes left right => [.bytes left, .bytes right]
  | .sha512Fab _ _ values | .keccak256Fab _ _ values | .persistentHashFab _ _ values =>
    values.map fieldPart
  | .persistentCommitFab _ _ opening values => .bytes opening :: values.map fieldPart
  | .keccak256Secp256k1Point value => [.value value]
  | .persistentHashNative value => [.value value]
  | .foreignToBytes value => [.value value]
  | .toBytes32 value => [.value value]
  | .persistentHashVector32 values => values.map .bytes
  | .persistentHashNativeVector values => values.map .value
  | .select condition yes no => [.value condition, .bytes yes, .bytes no]
  | @Expr.letE (.bytes _) _ _ value body => [.bytes value, .bytes body]
  | .letE _ value body => [.value value, .bytes body]
  | .assertE condition body => [.value condition, .bytes body]
  | _ => []

/-- The same for opaque bytes. -/
def opaqueBytesParts : Expr .opaqueBytes → List Part
  | .disclose _ value | .copyValue value => [.opaqueBytes value]
  | .select condition yes no => [.value condition, .opaqueBytes yes, .opaqueBytes no]
  | @Expr.letE .bool _ _ value body => [.value value, .opaqueBytes body]
  | @Expr.letE .opaqueBytes _ _ value body => [.opaqueBytes value, .opaqueBytes body]
  | .assertE condition body => [.value condition, .opaqueBytes body]
  | _ => []

/-- The same for an opaque string. -/
def opaqueStringParts : Expr .opaqueString → List Part
  | .disclose _ value | .copyValue value => [.opaqueString value]
  | .select condition yes no => [.value condition, .opaqueString yes, .opaqueString no]
  | @Expr.letE .bool _ _ value body => [.value value, .opaqueString body]
  | @Expr.letE .opaqueString _ _ value body => [.opaqueString value, .opaqueString body]
  | .assertE condition body => [.value condition, .opaqueString body]
  | _ => []

/-- The expressions the compiler lowers directly for one expression. -/
def Part.parts : Part → List Part
  | .value expression => valueParts expression
  | .bytes expression => bytesParts expression
  | .opaqueBytes expression => opaqueBytesParts expression
  | .opaqueString expression => opaqueStringParts expression

/-- `part` is `whole`, or the compiler lowers it at some depth inside `whole`. -/
inductive Inside : Part → Part → Prop
  | whole (part : Part) : Inside part part
  | under {part middle whole : Part} (inside : Inside part middle)
      (direct : middle ∈ whole.parts) : Inside part whole

end Parts

section Rules

/-- Running the operation in the scope `env` lowers `part` or rejects the source. -/
def Reaches (layout : String → Json) (env : TypeEnv) (names : List String)
    (operation : StateM LowerState α) (part : Part) : Prop :=
  ∀ state, Here layout env state → (∀ text ∈ names, Below state.next text) →
    Visited layout (operation.run state).2 part ∨ Rejected (operation.run state).2

theorem Reaches.here {part : Part} {operation : StateM LowerState α}
    (valid : part.validate caps env = .ok ())
    (rows : ∀ state, (part.lower.run state).2 = (operation.run state).2) :
    Reaches layout env names operation part := fun state here _ =>
  .inl ⟨env, state, caps, here, valid, by rw [rows]; exact .refl _⟩

theorem Reaches.value {expression : Expr ty} (valid : expression.validate caps env = .ok ()) :
    Reaches layout env names (lowerExpr expression) (.value expression) :=
  Reaches.here (part := .value expression) valid fun _ => rfl

theorem Reaches.bytes {length : Nat} {expression : Expr (.bytes length)}
    (valid : expression.validate caps env = .ok ()) :
    Reaches layout env names (lowerBytes expression) (.bytes expression) :=
  Reaches.here (part := .bytes expression) valid fun _ => rfl

theorem Reaches.opaqueBytes {expression : Expr .opaqueBytes}
    (valid : expression.validate caps env = .ok ()) :
    Reaches layout env names (lowerOpaqueBytes expression) (.opaqueBytes expression) :=
  Reaches.here (part := .opaqueBytes expression) valid fun _ => rfl

theorem Reaches.opaqueString {expression : Expr .opaqueString}
    (valid : expression.validate caps env = .ok ()) :
    Reaches layout env names (lowerOpaqueString expression) (.opaqueString expression) :=
  Reaches.here (part := .opaqueString expression) valid fun _ => rfl

theorem Reaches.head {part : Part} {first : StateM LowerState α}
    {next : α → StateM LowerState β} (reaches : Reaches layout env names first part)
    (adds : ∀ value, Adds (next value)) : Reaches layout env names (first >>= next) part :=
  fun state here below => (reaches state here below).imp
    (·.grows (adds _ _)) (·.grows (adds _ _))

theorem Reaches.tail [Texts α] {part : Part} {first : StateM LowerState α}
    {next : α → StateM LowerState β} (keeps : Keeps True layout names first) (still : Still first)
    (reaches : ∀ value, Reaches layout env (Texts.texts value ++ names) (next value) part) :
    Reaches layout env names (first >>= next) part := fun state here below => by
  obtain ⟨traced, grows, known⟩ := keeps.at state here.traced (.inr trivial) below
  refine reaches _ _ (here_stays still state here traced grows) fun text member => ?_
  exact (List.mem_append.mp member).elim (known text) fun old => (below text old).mono grows.next

theorem Reaches.fewer {part : Part} {operation : StateM LowerState α} {others : List String}
    (reaches : Reaches layout env others operation part)
    (subset : ∀ text ∈ others, text ∈ names ∨ ∀ next, Below next text) :
    Reaches layout env names operation part := fun state here below =>
  reaches state here fun text member => (subset text member).elim (below text) (· _)

theorem Reaches.rejected {part : Part} {message : String}
    {next : PUnit → StateM LowerState α} (adds : ∀ value, Adds (next value)) :
    Reaches layout env names (rejectLowering message >>= next) part := fun state _ _ =>
  .inr ((rejects message state).grows (adds _ _))

/-- The body of a local value is lowered in the wider scope. -/
theorem Reaches.scope [Texts β] {part : Part} (name : String) {ty : Ty}
    (plain : ∀ length, ty ≠ .bytes length) {first : StateM LowerState String}
    (keeps : Keeps True layout [] first) (still : Still first)
    (typed : ∀ state, Here layout env state → Typed ty (first.run state).1 (first.run state).2)
    {body : StateM LowerState β} (inside : Reaches layout ((name, ty) :: env) [] body part) :
    Reaches layout env names (do
      let value ← first
      let state ← get
      modify fun current => {current with aliases := (name, value) :: state.aliases}
      let result ← body
      modify fun current => {current with aliases := state.aliases}
      Pure.pure result) part := fun state here _ => by
  obtain ⟨middle, _, below⟩ := here.step keeps still
  have entered := middle.scalar name _ plain (below _ (List.mem_singleton_self _))
    (typed state here)
  exact (inside _ entered (by simp)).imp
    (·.grows ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩)
    (·.grows ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩)

theorem Reaches.byteScope [Texts β] {part : Part} (fab : FabLayouts layout) (name : String)
    {length : Nat} {value : Expr (.bytes length)} (valid : value.validate caps env = .ok ())
    {body : StateM LowerState β}
    (inside : Reaches layout ((name, .bytes length) :: env) [] body part) :
    Reaches layout env names (do
      let value ← lowerBytes value
      let state ← get
      modify fun current => {current with byteAliases := (name, value) :: state.byteAliases}
      let result ← body
      modify fun current => {current with byteAliases := state.byteAliases}
      Pure.pure result) part := fun state here _ => by
  obtain ⟨middle, _, below⟩ := here.step (keeps_lowerBytes fab value) (still_lowerBytes value)
  have entered := middle.byteString name (length := length) below
    (narrow_bytes fab value valid here)
  exact (inside _ entered (by simp)).imp
    (·.grows ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩)
    (·.grows ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩)

end Rules

section Lowering

/-- A lowering step whose operands are results of earlier steps. -/
local macro "keeps_step " fab:ident : tactic => `(tactic| first
  | exact (keeps_lowerExpr $fab _).weaken (by simp)
  | exact (keeps_lowerBytes $fab _).weaken (by simp)
  | exact (keeps_lowerOpaqueBytes $fab _).weaken (by simp)
  | exact (keeps_lowerOpaqueString $fab _).weaken (by simp)
  | keep)

/-- Find the step that lowers a part. -/
syntax "reach " ident : tactic
local macro_rules | `(tactic| reach $fab) => `(tactic| first
  | exact Reaches.value (by assumption)
  | exact Reaches.bytes (by assumption)
  | exact Reaches.opaqueBytes (by assumption)
  | exact Reaches.opaqueString (by assumption)
  | (with_reducible refine Reaches.head ?_ fun _ => ?adds
     case adds => adds
     reach $fab)
  | (with_reducible refine Reaches.tail ?keeps ?still fun _ => ?_
     case keeps => keeps_step $fab
     case still => still
     reach $fab)
  | (dsimp only
     reach $fab))

local macro "parts " valid:ident : tactic => `(tactic| (
  try simp only [Expr.validate, seq_ok, ite_ok, throw_ok, false_and, and_false, false_or, or_false,
    reduceCtorEq] at $valid:ident
  open_links))

set_option maxHeartbeats 2000000 in
private theorem lowering_reaches (fab : FabLayouts layout) :
    (∀ (expression : Expr .opaqueBytes) {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ opaqueBytesParts expression,
        Reaches layout env [] (lowerOpaqueBytes expression) part) ∧
    (∀ {ty} (expression : Expr ty) {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ valueParts expression,
        Reaches layout env [] (lowerExpr expression) part) ∧
    (∀ fields values {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.2.validate caps env = .ok ()) → ∀ item ∈ values,
        Reaches layout env [] (lowerFabHashFields fields values) (fieldPart item)) ∧
    (∀ shape value {env : TypeEnv} {caps : Capabilities}, value.2.validate caps env = .ok () →
      Reaches layout env [] (lowerFabHashField shape value) (fieldPart value)) ∧
    (∀ {length} (expression : Expr (.bytes length)) {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ bytesParts expression,
        Reaches layout env [] (lowerBytes expression) part) ∧
    (∀ values {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.validate caps env = .ok ()) → ∀ item ∈ values,
        Reaches layout env [] (lowerNativeVectorFields values) (.value item)) ∧
    (∀ values {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.validate caps env = .ok ()) → ∀ item ∈ values,
        Reaches layout env [] (lowerBytes32VectorFields values) (.bytes item)) ∧
    (∀ (expression : Expr .opaqueString) {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ opaqueStringParts expression,
        Reaches layout env [] (lowerOpaqueString expression) part) := by
  apply lowerOpaqueBytes.mutual_induct
    (motive1 := fun expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ opaqueBytesParts expression,
        Reaches layout env [] (lowerOpaqueBytes expression) part)
    (motive2 := fun _ expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ valueParts expression,
        Reaches layout env [] (lowerExpr expression) part)
    (motive3 := fun fields values => ∀ {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.2.validate caps env = .ok ()) → ∀ item ∈ values,
        Reaches layout env [] (lowerFabHashFields fields values) (fieldPart item))
    (motive4 := fun shape value => ∀ {env : TypeEnv} {caps : Capabilities},
      value.2.validate caps env = .ok () →
        Reaches layout env [] (lowerFabHashField shape value) (fieldPart value))
    (motive5 := fun _ expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ bytesParts expression,
        Reaches layout env [] (lowerBytes expression) part)
    (motive6 := fun values => ∀ {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.validate caps env = .ok ()) → ∀ item ∈ values,
        Reaches layout env [] (lowerNativeVectorFields values) (.value item))
    (motive7 := fun values => ∀ {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.validate caps env = .ok ()) → ∀ item ∈ values,
        Reaches layout env [] (lowerBytes32VectorFields values) (.bytes item))
    (motive8 := fun expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → ∀ part ∈ opaqueStringParts expression,
        Reaches layout env [] (lowerOpaqueString expression) part)
  all_goals intros
  all_goals try
    rename_i member
    simp only [valueParts, bytesParts, opaqueBytesParts, opaqueStringParts, *,
      List.not_mem_nil] at member
    done
  all_goals try
    rename_i valid _ member
    simp only [valueParts, bytesParts, opaqueBytesParts, opaqueStringParts, *, List.mem_cons,
      List.not_mem_nil, or_false] at member
    parts valid
    simp only [lowerExpr, lowerBytes, lowerOpaqueBytes, lowerOpaqueString, *]
    first
      | (subst member; reach fab)
      | (rcases member with rfl | rfl | rfl <;> reach fab)
      | (rcases member with rfl | rfl <;> reach fab)
      | contradiction
  case case6 | case156 =>
    rename_i valid _ member
    simp only [opaqueBytesParts, opaqueStringParts, List.mem_cons, List.not_mem_nil,
      or_false] at member
    parts valid
    simp only [lowerOpaqueBytes, lowerOpaqueString]
    rcases member with rfl | rfl
    · reach fab
    · refine Reaches.scope _ (ty := .bool) (by simp) (keeps_lowerExpr fab _) (still_lowerExpr _)
        (fun _ here => typed_expression fab _ (by assumption) here) ?_
      reach fab
  case case7 | case67 =>
    rename_i valid _ member
    simp only [opaqueBytesParts, valueParts, List.mem_cons, List.not_mem_nil, or_false] at member
    parts valid
    simp only [lowerOpaqueBytes, lowerExpr]
    rcases member with rfl | rfl
    · reach fab
    · refine Reaches.scope _ (ty := .opaqueBytes) (by simp) (keeps_lowerOpaqueBytes fab _)
        (still_lowerOpaqueBytes _) (fun _ _ => Typed.silent (by simp)) ?_
      reach fab
  case case157 | case68 =>
    rename_i valid _ member
    simp only [opaqueStringParts, valueParts, List.mem_cons, List.not_mem_nil, or_false] at member
    parts valid
    simp only [lowerOpaqueString, lowerExpr]
    rcases member with rfl | rfl
    · reach fab
    · refine Reaches.scope _ (ty := .opaqueString) (by simp) (keeps_lowerOpaqueString fab _)
        (still_lowerOpaqueString _) (fun _ _ => Typed.silent (by simp)) ?_
      reach fab
  case case66 | case143 =>
    rename_i valid _ member
    simp only [bytesParts, valueParts, List.mem_cons, List.not_mem_nil, or_false] at member
    parts valid
    simp only [lowerBytes, lowerExpr]
    rcases member with rfl | rfl
    · reach fab
    · refine Reaches.byteScope fab _ (by assumption) ?_
      reach fab
  case case69 =>
    rename_i first _ _ _ _ valid _ member
    simp only [valueParts, *, List.mem_cons, List.not_mem_nil,
      or_false] at member
    parts valid
    simp only [lowerExpr, *]
    rcases member with rfl | rfl
    · reach fab
    · refine Reaches.scope _ ?_ (keeps_lowerExpr fab _) (still_lowerExpr _)
        (fun _ here => typed_expression fab _ (by assumption) here) ?_
      · intro _ same; subst same; exact first _ _ rfl (HEq.refl _)
      · reach fab
  case case16 =>
    rename_i valid _ member
    simp only [valueParts, List.mem_cons, List.not_mem_nil, or_false] at member
    parts valid
    subst member
    rcases ‹_ ∨ _› with valid | valid
    all_goals
      parts valid
      simp only [lowerExpr]
      reach fab
  case case63 =>
    rename_i valid _ member
    simp only [valueParts, List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    unfold Expr.validate at valid
    split at valid
    case h_3 => simp [throw_ok, seq_ok] at valid
    all_goals
      parts valid
      simp only [lowerExpr]
      reach fab
  case case99 =>
    rename_i valid item member
    simp only [List.forall_mem_cons] at valid
    simp only [lowerFabHashFields]
    rcases List.mem_cons.mp member with rfl | member
    · refine Reaches.head ?_ fun _ => ?_
      · apply_assumption
        exact valid.1
      · adds
    · refine Reaches.tail (keeps_lowerFabHashField fab _ _) (by still) fun _ => ?_
      refine Reaches.head ?_ fun _ => ?_
      · refine Reaches.fewer (others := []) ?_ (by simp)
        apply_assumption
        · exact valid.2
        · exact member
      · adds
  case case100 =>
    simp only [lowerFabHashFields, *]
    exact Reaches.rejected fun _ => by adds
  case case101 | case102 | case103 | case104 | case105 | case106 | case107 =>
    rename_i valid
    simp only [lowerFabHashField, fieldPart, *]
    reach fab
  case case108 | case109 =>
    rename_i valid
    simp only [lowerFabHashField, fieldPart]
    split <;> first
      | reach fab
      | exact Reaches.rejected fun _ => by adds
  case case110 =>
    simp only [lowerFabHashField, *]
    exact Reaches.rejected fun _ => by adds
  case case148 =>
    rename_i valid item member
    simp only [List.forall_mem_cons] at valid
    simp only [lowerNativeVectorFields]
    rcases List.mem_cons.mp member with rfl | member
    · exact Reaches.head (Reaches.value valid.1) fun _ => by adds
    · refine Reaches.tail (keeps_lowerExpr fab _) (by still) fun _ => Reaches.head ?_ fun _ => ?_
      · refine Reaches.fewer (others := []) ?_ (by simp)
        apply_assumption
        · exact valid.2
        · exact member
      · adds
  case case150 =>
    rename_i valid item member
    simp only [List.forall_mem_cons] at valid
    simp only [lowerBytes32VectorFields]
    rcases List.mem_cons.mp member with rfl | member
    · exact Reaches.head (Reaches.bytes valid.1) fun _ => by adds
    · refine Reaches.tail (keeps_lowerBytes fab _) (by still) fun _ => ?_
      refine Reaches.tail (by keep) (by still) fun _ => Reaches.head ?_ fun _ => ?_
      · refine Reaches.fewer (others := []) ?_ (by simp)
        apply_assumption
        · exact valid.2
        · exact member
      · adds
  case case41 | case43 | case45 | case47 | case49 =>
    simp only [lowerExpr, *]
    exact Reaches.rejected fun _ => by adds
  case case121 | case123 | case124 | case126 | case133 | case135 | case136 | case138 =>
    simp only [lowerBytes, *]
    exact Reaches.rejected fun _ => by adds
  case case40 | case44 | case130 | case132 =>
    rename_i valid _ member
    parts valid
    have members := GenericStateExpressionChildren.validateList_members _ _ _ (by assumption)
    simp only [lowerExpr, lowerBytes]
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
    refine Reaches.head ?_ fun _ => ?_
    · apply_assumption
      · exact members
      · exact inside
    · adds
  case case144 =>
    rename_i other _ _ _ _ valid _ member
    simp only [bytesParts, *, List.mem_cons, List.not_mem_nil, or_false] at member
    parts valid
    simp only [lowerBytes, *]
    rcases member with rfl | rfl
    · reach fab
    · refine Reaches.scope _ ?_ (keeps_lowerExpr fab _) (still_lowerExpr _)
        (fun _ here => typed_expression fab _ (by assumption) here) ?_
      · intro _ same; subst same; exact other _ _ rfl (HEq.refl _)
      · reach fab
  case case46 =>
    rename_i valid _ member
    parts valid
    have members := validateFabHashValues_members _ _ _ (by assumption)
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
    simp only [lowerExpr, *]
    refine Reaches.head ?_ fun _ => ?_
    · apply_assumption
      · exact members
      · exact inside
    · adds
  case case122 | case125 | case134 =>
    rename_i checked _ accepted _ _ _ valid _ member
    parts valid
    have members := validateFabHashValues_members _ _ _ (by assumption)
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
    simp only [lowerBytes, checked, accepted, pure_bind]
    refine Reaches.head ?_ fun _ => ?_
    · apply_assumption
      · exact members
      · exact inside
    · adds
  case case42 =>
    rename_i checked _ accepted _ _ _ valid _ member
    simp only [Expr.validate, seq_ok, ite_ok, throw_ok, checked, accepted, ok_bind, false_and,
      and_false, or_false] at valid
    open_links
    have members := validateFabHashValues_members _ _ _ (by assumption)
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
    simp only [lowerExpr, checked, accepted, pure_bind]
    split
    case isFalse over => exact absurd ‹_› over
    refine Reaches.head ?_ fun _ => ?_
    · apply_assumption
      · exact members
      · exact inside
    · adds
  case case48 | case137 =>
    rename_i checked shape accepted _ _ _ _ valid _ member
    simp only [Expr.validate, seq_ok, ite_ok, throw_ok, checked, accepted, ok_bind, false_and,
      and_false, or_false] at valid
    open_links
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerExpr, lowerBytes, checked, accepted, pure_bind]
    split
    case isFalse over => exact absurd ‹_› over
    rcases List.mem_cons.mp member with rfl | member
    · reach fab
    · obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
      refine Reaches.tail (by keeps_step fab) (by still) fun _ => ?_
      have fields : ∀ names, Reaches layout _ names (lowerFabHashFields shape _)
          (fieldPart item) :=
        fun _ => Reaches.fewer (others := []) (by
          apply_assumption
          · exact members
          · exact inside) (by simp)
      first
        | exact Reaches.head (fields _) fun _ => by adds
        | exact Reaches.tail (by keep) (by still) fun _ => Reaches.head (fields _) fun _ => by adds

/-- The compiler lowers each direct part of an expression where the part is
valid and in scope, on the way to the same rows. -/
theorem Visited.part (fab : FabLayouts layout) {final : LowerState} (clean : ¬ Rejected final)
    {part whole : Part} (visited : Visited layout final whole) (direct : part ∈ whole.parts) :
    Visited layout final part := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  have reaches : Reaches layout env [] whole.lower part := by
    cases whole with
    | value expression =>
      exact Reaches.head ((lowering_reaches fab).2.1 expression valid part direct)
        fun _ => adds_pure _
    | bytes expression =>
      exact Reaches.head ((lowering_reaches fab).2.2.2.2.1 expression valid part direct)
        fun _ => adds_pure _
    | opaqueBytes expression =>
      exact Reaches.head ((lowering_reaches fab).1 expression valid part direct)
        fun _ => adds_pure _
    | opaqueString expression =>
      exact Reaches.head ((lowering_reaches fab).2.2.2.2.2.2.2 expression valid part direct)
        fun _ => adds_pure _
  exact ((reaches state here (by simp)).resolve_right fun rejected =>
    clean (rejected.grows grows)).grows grows

/-- The same at any depth. -/
theorem Visited.inside (fab : FabLayouts layout) {final : LowerState} (clean : ¬ Rejected final)
    {part whole : Part} (inside : Inside part whole) (visited : Visited layout final whole) :
    Visited layout final part := by
  induction inside with
  | whole => exact visited
  | under _ direct ih => exact ih (visited.part fab clean direct)

end Lowering

end Noctium.Verification.ReuseTwin
