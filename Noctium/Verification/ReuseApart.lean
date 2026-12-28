import Noctium.Verification.ReuseLocal

/-! Every valid source expression lowers the same way with reuse and without:
the rows without reuse accept the same assignments up to the names, and the
results are paired. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow ReuseLowering ReuseCompiled

open Noctium.Backend.Zkir.Internal (lowerOpaqueBytes lowerOpaqueString lowerBytes lowerFabHashField lowerFabHashFields
  lowerBytes32VectorFields lowerNativeVectorFields rejectLowering fabHashAlignmentAtoms
  bytesAlignmentAtom lowerPersistentHash lowerAlignedDigest selectOperands encodeForeign
  byteChunks alignedBytes32Value)

theorem ok_bind {value : α} {next : α → Except ε β} :
    (.ok value : Except ε α) >>= next = next value := rfl

theorem error_bind {message : ε} {next : α → Except ε β} :
    (.error message : Except ε α) >>= next = .error message := rfl

/-- The facts and children of one accepted expression. -/
local macro "parts " valid:ident : tactic => `(tactic| (
  try simp only [Expr.validate, seq_ok, ite_ok, throw_ok, false_and, and_false, false_or, or_false,
    reduceCtorEq] at $valid:ident
  open_links))

/-- Close a goal whose left side spells out one row that nothing reuses. -/
local macro "free_shape" : tactic => `(tactic| (funext state; rfl))

set_option maxHeartbeats 2000000 in
private theorem lowering_twin (fab : FabLayouts layout) :
    (∀ (expression : Expr .opaqueBytes) {env : TypeEnv} {caps : Capabilities},
        expression.validate caps env = .ok () →
      Twin layout (Here layout env) Nothing (lowerOpaqueBytes expression)
        (ReuseFree.lowerOpaqueBytes expression)) ∧
    (∀ {ty} (expression : Expr ty) {env : TypeEnv} {caps : Capabilities},
        expression.validate caps env = .ok () →
      Twin layout (Here layout env) Nothing (lowerExpr expression)
        (ReuseFree.lowerExpr expression)) ∧
    (∀ fields values {env : TypeEnv} {caps : Capabilities},
        (∀ item ∈ values, item.2.validate caps env = .ok ()) →
      Twin layout (Here layout env) Nothing (lowerFabHashFields fields values)
        (ReuseFree.lowerFabHashFields fields values)) ∧
    (∀ shape value {env : TypeEnv} {caps : Capabilities}, value.2.validate caps env = .ok () →
      Twin layout (Here layout env) Nothing (lowerFabHashField shape value)
        (ReuseFree.lowerFabHashField shape value)) ∧
    (∀ {length} (expression : Expr (.bytes length)) {env : TypeEnv} {caps : Capabilities},
        expression.validate caps env = .ok () →
      Twin layout (Here layout env) Nothing (lowerBytes expression)
        (ReuseFree.lowerBytes expression)) ∧
    (∀ values {env : TypeEnv} {caps : Capabilities},
        (∀ item ∈ values, item.validate caps env = .ok ()) →
      Twin layout (Here layout env) Nothing (lowerNativeVectorFields values)
        (ReuseFree.lowerNativeVectorFields values)) ∧
    (∀ values {env : TypeEnv} {caps : Capabilities},
        (∀ item ∈ values, item.validate caps env = .ok ()) →
      Twin layout (Here layout env) Nothing (lowerBytes32VectorFields values)
        (ReuseFree.lowerBytes32VectorFields values)) ∧
    (∀ (expression : Expr .opaqueString) {env : TypeEnv} {caps : Capabilities},
        expression.validate caps env = .ok () →
      Twin layout (Here layout env) Nothing (lowerOpaqueString expression)
        (ReuseFree.lowerOpaqueString expression)) := by
  apply lowerOpaqueBytes.mutual_induct
    (motive1 := fun expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → Twin layout (Here layout env) Nothing
        (lowerOpaqueBytes expression) (ReuseFree.lowerOpaqueBytes expression))
    (motive2 := fun _ expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → Twin layout (Here layout env) Nothing
        (lowerExpr expression) (ReuseFree.lowerExpr expression))
    (motive3 := fun fields values => ∀ {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.2.validate caps env = .ok ()) → Twin layout (Here layout env) Nothing
        (lowerFabHashFields fields values) (ReuseFree.lowerFabHashFields fields values))
    (motive4 := fun shape value => ∀ {env : TypeEnv} {caps : Capabilities},
      value.2.validate caps env = .ok () → Twin layout (Here layout env) Nothing
        (lowerFabHashField shape value) (ReuseFree.lowerFabHashField shape value))
    (motive5 := fun _ expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → Twin layout (Here layout env) Nothing
        (lowerBytes expression) (ReuseFree.lowerBytes expression))
    (motive6 := fun values => ∀ {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.validate caps env = .ok ()) → Twin layout (Here layout env) Nothing
        (lowerNativeVectorFields values) (ReuseFree.lowerNativeVectorFields values))
    (motive7 := fun values => ∀ {env : TypeEnv} {caps : Capabilities},
      (∀ item ∈ values, item.validate caps env = .ok ()) → Twin layout (Here layout env) Nothing
        (lowerBytes32VectorFields values) (ReuseFree.lowerBytes32VectorFields values))
    (motive8 := fun expression => ∀ {env : TypeEnv} {caps : Capabilities},
      expression.validate caps env = .ok () → Twin layout (Here layout env) Nothing
        (lowerOpaqueString expression) (ReuseFree.lowerOpaqueString expression))
  all_goals intros
  case case1 | case3 | case4 | case8 | case9 =>
    rename_i valid
    parts valid
    simp only [lowerOpaqueBytes, ReuseFree.lowerOpaqueBytes, *]
    twin_inner
  case case151 | case153 | case154 | case158 | case159 =>
    rename_i valid
    parts valid
    simp only [lowerOpaqueString, ReuseFree.lowerOpaqueString, *]
    twin_inner
  case case10 | case11 | case12 | case13 | case14 | case15 | case17 | case18 | case19
      | case20 | case21 | case22 | case23 | case25 | case26 | case27 | case28 | case29
      | case30 | case36 | case37 | case38 | case39 | case41 | case45 | case47
      | case52 | case53 | case54 | case55 | case56 | case57 | case58 | case59 | case60 | case62
      | case64 | case65 | case70 | case71 | case72 | case73 | case74
      | case77 | case78 | case79 | case80 | case81 | case82 | case83 | case84 | case85 | case86
      | case87 | case88 | case89 | case90 | case91 | case92 | case93 | case94 | case95 | case96 | case97 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr, *]
    twin_inner
  case case2 => simp only [lowerOpaqueBytes, ReuseFree.lowerOpaqueBytes]; exact twin_reference _
  case case152 => simp only [lowerOpaqueString, ReuseFree.lowerOpaqueString]; exact twin_reference _
  case case31 | case32 | case33 =>
    simp only [lowerExpr, ReuseFree.lowerExpr]
    first | exact twin_typedReference _ _ | exact twin_reference _
  case case111 => simp only [lowerBytes, ReuseFree.lowerBytes]; exact twin_byteReference _ _
  case case5 | case155 | case75 =>
    rename_i valid
    parts valid
    simp only [lowerOpaqueBytes, ReuseFree.lowerOpaqueBytes, lowerOpaqueString,
      ReuseFree.lowerOpaqueString, lowerExpr, ReuseFree.lowerExpr]
    refine Twin.condition fab (by assumption) (by apply_assumption; assumption) fun _ _ => ?_
    refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
    refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
    exact Twin.use twin_select fun _ _ held =>
      ⟨held.2.2.1, held.2.1, held.1, held.2.2.2.1⟩
  case case6 | case156 =>
    rename_i valid
    parts valid
    simp only [lowerOpaqueBytes, ReuseFree.lowerOpaqueBytes, lowerOpaqueString,
      ReuseFree.lowerOpaqueString]
    refine Twin.local fab _ (ty := .bool) (by simp) (by assumption) ?_ ?_
    all_goals apply_assumption; assumption
  case case7 | case67 =>
    rename_i valid
    parts valid
    simp only [lowerOpaqueBytes, ReuseFree.lowerOpaqueBytes, lowerExpr, ReuseFree.lowerExpr]
    refine Twin.localOpaque _ (ty := .opaqueBytes) (by simp) (by still) ?_ ?_
    all_goals apply_assumption; assumption
  case case157 | case68 =>
    rename_i valid
    parts valid
    simp only [lowerOpaqueString, ReuseFree.lowerOpaqueString, lowerExpr, ReuseFree.lowerExpr]
    refine Twin.localOpaque _ (ty := .opaqueString) (by simp) (by still) ?_ ?_
    all_goals apply_assumption; assumption
  case case66 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    exact Twin.localBytes fab _ (by assumption) (by apply_assumption; assumption)
      (by apply_assumption; assumption)
  case case143 =>
    rename_i valid
    parts valid
    simp only [lowerBytes, ReuseFree.lowerBytes]
    exact Twin.localBytes fab _ (by assumption) (by apply_assumption; assumption)
      (by apply_assumption; assumption)
  case case69 =>
    rename_i other _ _ _ _ valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr, *]
    refine Twin.local fab _ ?_ (by assumption) ?_ ?_
    · intro _ same; subst same; exact other _ _ rfl (HEq.refl _)
    all_goals apply_assumption; assumption
  case case144 =>
    rename_i other _ _ _ _ valid
    parts valid
    simp only [lowerBytes, ReuseFree.lowerBytes, *]
    refine Twin.local fab _ ?_ (by assumption) ?_ ?_
    · intro _ same; subst same; exact other _ _ rfl (HEq.refl _)
    all_goals apply_assumption; assumption
  case case61 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    twin_inner
  case case112 | case114 | case115 | case116 | case117 | case118 | case119 | case120
      | case121 | case124 | case133 | case136 | case146 | case127 | case129 | case131
          | case139 | case141 | case145 =>
    rename_i valid
    parts valid
    simp only [lowerBytes, ReuseFree.lowerBytes, *]
    twin_inner
  case case140 =>
    rename_i valid
    parts valid
    simp only [lowerBytes, ReuseFree.lowerBytes]
    refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
    split
    · exact Twin.pure fun _ _ held => widened_linked held.1
    · twin_inner
  case case35 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
    split
    · exact Twin.use (twin_fixedByteAt _ _) fun _ _ held => widened_linked held.1
    · twin_inner
  case case16 =>
    rename_i valid
    parts valid
    rcases ‹_ ∨ _› with valid | valid
    all_goals
      parts valid
      simp only [lowerExpr, ReuseFree.lowerExpr]
      twin_inner
  case case24 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    repeat
      first
        | exact Twin.use (twin_pick _ _ _ _) fun _ _ held => held.1
        | refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
  case case63 =>
    rename_i valid
    unfold Expr.validate at valid
    split at valid
    case h_3 => simp [throw_ok, seq_ok] at valid
    all_goals
      parts valid
      simp only [lowerExpr, ReuseFree.lowerExpr]
      twin_inner
  case case34 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    refine Twin.after (by still) (by twin_inner) fun first second => ?_
    refine Twin.given (fun _ state held => operand_shape (state := state) held.1)
      fun ⟨packed, count⟩ => ?_
    rw [packed, count]
    twin_inner
  case case40 | case44 =>
    rename_i valid
    parts valid
    have members := GenericStateExpressionChildren.validateList_members _ _ _ (by assumption)
    simp only [lowerExpr, ReuseFree.lowerExpr]
    refine Twin.after (by still) (by twin_inner) fun operands others => ?_
    first
      | exact Twin.shaped (by cached_shape ("hash_to_curve", operands, none)) (by free_shape)
          (Twin.use (twin_hashRow "hash_to_curve" (by decide) operands others)
            fun _ _ held => held.1)
      | exact Twin.shaped (by cached_shape ("transient_hash", operands, none)) (by free_shape)
          (Twin.use (twin_hashRow "transient_hash" (by decide) operands others)
            fun _ _ held => held.1)
  case case46 =>
    rename_i valid
    parts valid
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerExpr, ReuseFree.lowerExpr, *]
    refine Twin.after (by still) (by twin_inner) fun operands others => ?_
    exact Twin.shaped (by cached_shape ("transient_hash", operands, none)) (by free_shape)
      (Twin.use (twin_hashRow "transient_hash" (by decide) operands others)
        fun _ _ held => held.1)
  case case50 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    refine Twin.after (by still) (by twin_inner) fun scalar other => ?_
    exact Twin.shaped (by cached_shape ("ec_mul_generator", [scalar], none)) (by free_shape)
      (Twin.use twin_jubjubGeneratorRow fun _ _ held => held.1)
  case case51 =>
    rename_i valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    refine Twin.after (by still) (by twin_inner) fun point _ => ?_
    refine Twin.after (by still) (by twin_inner) fun scalar _ => ?_
    exact Twin.shaped (by cached_shape ("ec_mul", [point, scalar], none)) (by free_shape)
      (Twin.use twin_jubjubMulRow fun _ _ held => ⟨held.2.1, held.1⟩)
  case case76 =>
    rename_i domain _ _ _ _ _ _ valid
    parts valid
    simp only [lowerExpr, ReuseFree.lowerExpr]
    refine Twin.after (by still) (by twin_inner) fun a _ => ?_
    refine Twin.after (by still) (by twin_inner) fun b _ => ?_
    exact Twin.shaped (by cached_shape ("transient_hash", [fieldImmediate domain, a, b], none))
      (by free_shape) (Twin.use (twin_hashRow "transient_hash" (by decide)
        [fieldImmediate domain, a, b] [fieldImmediate domain, _, _]) fun _ _ held =>
          .cons (by links) (.cons held.2.1 (.cons held.1 .nil)))
  case case98 | case99 | case100 =>
    rename_i valid
    try simp only [List.forall_mem_cons] at valid
    try obtain ⟨_, _⟩ := valid
    simp only [lowerFabHashFields, ReuseFree.lowerFabHashFields, *]
    twin_inner
  case case101 | case102 | case103 | case104 | case105 | case106 | case107 | case108 | case109
      | case110 =>
    rename_i valid
    simp only [lowerFabHashField, ReuseFree.lowerFabHashField, *]
    twin_inner
  case case147 | case148 =>
    rename_i valid
    try simp only [List.forall_mem_cons] at valid
    try obtain ⟨_, _⟩ := valid
    simp only [lowerNativeVectorFields, ReuseFree.lowerNativeVectorFields]
    twin_inner
  case case149 | case150 =>
    rename_i valid
    try simp only [List.forall_mem_cons] at valid
    try obtain ⟨_, _⟩ := valid
    simp only [lowerBytes32VectorFields, ReuseFree.lowerBytes32VectorFields]
    twin_inner
  case case130 | case132 =>
    rename_i valid
    parts valid
    have members := GenericStateExpressionChildren.validateList_members _ _ _ (by assumption)
    simp only [lowerBytes, ReuseFree.lowerBytes]
    twin_inner
  case case113 =>
    rename_i valid
    parts valid
    simp only [lowerBytes, ReuseFree.lowerBytes]
    refine Twin.after (by still) (by twin_inner) fun first second => ?_
    refine Twin.after (by still) (Twin.use (twin_copies _ _) fun _ _ held => held.1.2) fun _ _ => ?_
    exact Twin.pure fun _ _ held => ⟨held.2.1.1, held.1⟩
  case case43 | case49 | case138 =>
    rename_i checked refused _ _ _ valid
    simp [Expr.validate, seq_ok, ite_ok, throw_ok, ok_bind, error_bind, *] at valid
  case case42 =>
    rename_i checked _ accepted _ _ _ valid
    simp only [Expr.validate, seq_ok, ite_ok, throw_ok, checked, accepted, ok_bind, false_and,
      and_false, or_false] at valid
    open_links
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerExpr, ReuseFree.lowerExpr, *, pure_bind]
    split
    case isFalse over => exact absurd ‹_› over
    all_goals
      refine Twin.after (by still) (by twin_inner) fun operands others => ?_
      exact Twin.shaped (by cached_shape ("hash_to_curve", operands, none)) (by free_shape)
        (Twin.use (twin_hashRow "hash_to_curve" (by decide) operands others)
          fun _ _ held => held.1)
  case case48 =>
    rename_i checked _ accepted _ _ _ _ valid
    simp only [Expr.validate, seq_ok, ite_ok, throw_ok, checked, accepted, ok_bind, false_and,
      and_false, or_false] at valid
    open_links
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerExpr, ReuseFree.lowerExpr, *, pure_bind]
    split
    case isFalse over => exact absurd ‹_› over
    all_goals
      refine Twin.after (by still) (by twin_inner) fun opening other => ?_
      refine Twin.after (by still) (by twin_inner) fun operands others => ?_
      exact Twin.shaped (by cached_shape ("transient_hash", opening :: operands, none))
        (by free_shape) (Twin.use (twin_hashRow "transient_hash" (by decide) (opening :: operands)
          (other :: others)) fun _ _ held => .cons held.2.1 held.1)
  case case122 =>
    rename_i valid _ accepted _ _ _ checked
    parts checked
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerBytes, ReuseFree.lowerBytes, valid, accepted, pure_bind]
    refine Twin.after (by still) (by twin_inner) fun operands others => ?_
    exact Twin.use (twin_sha512Fab (clean := True) _ _ operands others fun _ =>
      fab.hash _ _ _ _ _ valid accepted) fun _ _ held => ⟨held.1, .inr trivial⟩
  case case125 =>
    rename_i valid _ accepted _ _ _ checked
    parts checked
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerBytes, ReuseFree.lowerBytes, valid, accepted, pure_bind]
    refine Twin.after (by still) (by twin_inner) fun operands others => ?_
    exact Twin.use (twin_keccak256Fab (clean := True) _ _ operands others fun _ =>
      fab.hash _ _ _ _ _ valid accepted) fun _ _ held => ⟨held.1, .inr trivial⟩
  case case123 | case126 =>
    rename_i valid _ refused _ _ _ checked
    parts checked
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerBytes, ReuseFree.lowerBytes, valid, refused, pure_bind]
    refine Twin.rejected (Twin.after (by still) (by twin_inner)
      fun operands others => ?_)
    first
      | exact Twin.use (twin_sha512Fab (clean := False) _ _ operands others False.elim)
          fun _ _ held => ⟨held.1, .inl held.2⟩
      | exact Twin.use (twin_keccak256Fab (clean := False) _ _ operands others False.elim)
          fun _ _ held => ⟨held.1, .inl held.2⟩
  case case128 =>
    rename_i valid
    parts valid
    simp only [lowerBytes, ReuseFree.lowerBytes]
    refine Twin.after (by still) (by twin_inner) fun point _ => ?_
    refine Twin.afterFact (fact := fun fields _ => fields.length = 5) (by still)
      (by twin_inner) (fun state _ => encodePoint_five point state) (fun _ _ _ held _ => held)
      fun fields others => ?_
    exact Twin.use (twin_pointDigest fields others) fun _ _ held => ⟨held.1, .inr held.2.1⟩
  case case134 =>
    rename_i valid _ accepted _ _ _ checked
    parts checked
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerBytes, ReuseFree.lowerBytes, valid, accepted, pure_bind]
    refine Twin.after (by still) (by twin_inner) fun operands others => ?_
    refine Twin.after (by still) (Twin.use (twin_persistentHash (clean := True) _ operands others _
      fun _ => ?_) fun _ _ held => ⟨held.1, .inr trivial⟩) fun _ _ => by twin_inner
    rw [alignment_fab]
    exact fab.hash _ _ _ _ _ valid accepted
  case case135 =>
    rename_i valid _ refused _ _ _ checked
    parts checked
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerBytes, ReuseFree.lowerBytes, valid, refused, pure_bind]
    refine Twin.rejected (Twin.after (by still) (by twin_inner)
      fun operands others => ?_)
    exact Twin.after (by still) (Twin.use (twin_persistentHash (clean := False) _ operands others _
      False.elim) fun _ _ held => ⟨held.1, .inl held.2⟩) fun _ _ => by twin_inner
  case case137 =>
    rename_i valid _ accepted _ _ _ _ checked
    simp only [Expr.validate, seq_ok, ite_ok, throw_ok, valid, accepted, ok_bind, false_and,
      and_false, or_false] at checked
    open_links
    have members := validateFabHashValues_members _ _ _ (by assumption)
    simp only [lowerBytes, ReuseFree.lowerBytes, valid, accepted, pure_bind]
    split
    case isFalse over => exact absurd ‹_› over
    all_goals
      refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
      refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
      refine Twin.after (by still) (by twin_inner) fun operands others => ?_
      refine Twin.after (by still) (Twin.use (twin_persistentHash (clean := True) _ _ _ _
        fun _ => ?_) fun _ _ held => ⟨by links, .inr trivial⟩) fun _ _ => by twin_inner
      rw [alignment_commit]
      exact fab.commit _ _ _ _ _ valid accepted
  case case142 =>
    rename_i valid
    parts valid
    simp only [lowerBytes, ReuseFree.lowerBytes]
    refine Twin.condition fab (by assumption) (by apply_assumption; assumption) fun bit _ => ?_
    refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
    refine Twin.after (by still) (by twin_inner) fun yes _ => ?_
    refine Twin.after (by still) (by twin_inner) fun _ _ => ?_
    refine Twin.after (by still) (by twin_inner) fun no _ => ?_
    exact Twin.after (by still) (Twin.use (twin_selectChunks _ _ _ _ _ _) fun _ _ held =>
      ⟨held.2.2.2.2.1, held.2.2.2.2.2.1, held.2.2.1, held.1⟩) fun _ _ => by twin_inner

section Exports

variable {length : Nat} {ty : Ty} (fab : FabLayouts layout)
include fab

theorem twin_lowerExpr {value : Expr ty} (valid : value.validate caps env = .ok ()) :
    Twin layout (Here layout env) context (lowerExpr value) (ReuseFree.lowerExpr value) :=
  ((lowering_twin fab).2.1 value valid).inner

theorem twin_lowerBytes {value : Expr (.bytes length)} (valid : value.validate caps env = .ok ()) :
    Twin layout (Here layout env) context (lowerBytes value) (ReuseFree.lowerBytes value) :=
  ((lowering_twin fab).2.2.2.2.1 value valid).inner

theorem twin_lowerOpaqueBytes {value : Expr .opaqueBytes}
    (valid : value.validate caps env = .ok ()) : Twin layout (Here layout env) context
      (lowerOpaqueBytes value) (ReuseFree.lowerOpaqueBytes value) :=
  ((lowering_twin fab).1 value valid).inner

theorem twin_lowerOpaqueString {value : Expr .opaqueString}
    (valid : value.validate caps env = .ok ()) : Twin layout (Here layout env) context
      (lowerOpaqueString value) (ReuseFree.lowerOpaqueString value) :=
  ((lowering_twin fab).2.2.2.2.2.2.2 value valid).inner

end Exports

end Noctium.Verification.ReuseTwin
