import Noctium.Verification.ReuseScopes

/-! Every expression the compiler lowers keeps the cache trace. -/
namespace Noctium.Verification.ReuseLowering

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseHelpers ReuseTactic

open Noctium.Backend.Zkir.Internal (lowerOpaqueBytes lowerOpaqueString lowerBytes lowerFabHashField lowerFabHashFields
  lowerBytes32VectorFields lowerNativeVectorFields rejectLowering fabHashAlignmentAtoms
  bytesAlignmentAtom lowerPersistentHash bytes32Alignment nativeFieldAlignment
  bytes32VectorAlignment nativeFieldVectorAlignment lowerAlignedDigest)

variable {layout : String → Json}

/-- The alignment recorded for a type fingerprint is the one the compiler
computes for any value of that type. Fingerprints spell out the whole type, so
such a map exists. -/
structure FabLayouts (layout : String → Json) : Prop where
  hash : ∀ environment type values compiled fields,
    validateFabHashLayout environment type values = .ok compiled →
    fabHashLayoutFields compiled = .ok fields →
    layout ("fab:" ++ type.fingerprint environment) =
      Json.arr (fields.flatMap fun field => fabHashAlignmentAtoms field.2).toArray
  commit : ∀ environment type values compiled fields,
    validateFabCommitLayout environment type values = .ok compiled →
    fabCommitHashLayoutFields compiled = .ok fields →
    layout ("fab-commit:" ++ type.fingerprint environment) =
      Json.arr (#[bytesAlignmentAtom 32] ++
        (fields.flatMap fun field => fabHashAlignmentAtoms field.2).toArray)

/-- Finish with a helper's own lemma. -/
macro "ends " rule:term : tactic => `(tactic| (refine Keeps.weaken $rule ?_; held_names))

set_option maxHeartbeats 700000 in
private theorem lowering_keeps (fab : FabLayouts layout) :
    (∀ value : Expr .opaqueBytes, Keeps True layout [] (lowerOpaqueBytes value)) ∧
    (∀ {ty} (value : Expr ty), Keeps True layout [] (lowerExpr value)) ∧
    (∀ fields values, Keeps True layout [] (lowerFabHashFields fields values)) ∧
    (∀ shape value, Keeps True layout [] (lowerFabHashField shape value)) ∧
    (∀ {length} (value : Expr (.bytes length)), Keeps True layout [] (lowerBytes value)) ∧
    (∀ values, Keeps True layout [] (lowerNativeVectorFields values)) ∧
    (∀ values, Keeps True layout [] (lowerBytes32VectorFields values)) ∧
    (∀ value : Expr .opaqueString, Keeps True layout [] (lowerOpaqueString value)) := by
  apply lowerOpaqueBytes.mutual_induct
    (motive1 := fun expression => Keeps True layout [] (lowerOpaqueBytes expression))
    (motive2 := fun _ expression => Keeps True layout [] (lowerExpr expression))
    (motive3 := fun fields values => Keeps True layout [] (lowerFabHashFields fields values))
    (motive4 := fun shape value => Keeps True layout [] (lowerFabHashField shape value))
    (motive5 := fun _ expression => Keeps True layout [] (lowerBytes expression))
    (motive6 := fun values => Keeps True layout [] (lowerNativeVectorFields values))
    (motive7 := fun values => Keeps True layout [] (lowerBytes32VectorFields values))
    (motive8 := fun expression => Keeps True layout [] (lowerOpaqueString expression))
  all_goals intros
  case case1 | case3 | case4 | case5 | case8 | case9 => (simp only [lowerOpaqueBytes, *]; keep)
  case case151 | case153 | case154 | case155 | case158 | case159 =>
    simp only [lowerOpaqueString, *]
    keep
  case case10 | case11 | case12 | case13 | case14 | case15 | case16 | case17 | case18 | case19
      | case20 | case21 | case22 | case23 | case24 | case25 | case26 | case27 | case28 | case29
      | case30 | case34 | case35 | case36 | case37 | case38 | case39 | case41 | case45 | case47
      | case52 | case53 | case54 | case55 | case56 | case57 | case58 | case59 | case60 | case62
      | case63 | case64 | case65 | case70 | case71 | case72 | case73 | case74 | case75
      | case77 | case78 | case79 | case80 | case81 | case82 | case83 | case84 | case85 | case86
      | case87 | case88 | case89 | case90 | case91 | case92 | case93 | case94 | case95 | case96 | case97 =>
    simp only [lowerExpr, *]
    keep
  case case2 => simp only [lowerOpaqueBytes]; exact keeps_reference _
  case case6 | case7 =>
    simp only [lowerOpaqueBytes]
    refine Keeps.bind (by assumption) fun value => ?_
    ends (keeps_scope _ value (by assumption))
  case case152 => simp only [lowerOpaqueString]; exact keeps_reference _
  case case156 | case157 =>
    simp only [lowerOpaqueString]
    refine Keeps.bind (by assumption) fun value => ?_
    ends (keeps_scope _ value (by assumption))
  case case31 | case32 | case33 =>
    simp only [lowerExpr]
    first | exact keeps_typedReference _ _ | exact keeps_reference _
  case case61 =>
    simp only [lowerExpr]
    refine Keeps.bind (by assumption) fun first => Keeps.bind (by keep) fun second => ?_
    ends (keeps_nativeUIntAdd _ _ _ first second)
  case case66 =>
    simp only [lowerExpr]
    refine Keeps.bind (by assumption) fun value => ?_
    ends (keeps_byteScope _ value (by assumption))
  case case67 | case68 | case69 =>
    simp only [lowerExpr, *]
    refine Keeps.bind (by assumption) fun value => ?_
    ends (keeps_scope _ value (by assumption))
  case case40 =>
    simp only [lowerExpr]
    refine Keeps.bind (by assumption) fun operands => ?_
    ends (keeps_shaped (keeps_hashRow "hash_to_curve" (by decide) operands)
      (by cached_shape ("hash_to_curve", operands, none)))
  case case44 | case46 =>
    simp only [lowerExpr, *]
    refine Keeps.bind (by assumption) fun operands => ?_
    ends (keeps_shaped (keeps_hashRow "transient_hash" (by decide) operands)
      (by cached_shape ("transient_hash", operands, none)))
  case case50 =>
    simp only [lowerExpr]
    refine Keeps.bind (by assumption) fun scalar => ?_
    ends (keeps_shaped (keeps_jubjubGeneratorRow scalar)
      (by cached_shape ("ec_mul_generator", [scalar], none)))
  case case51 =>
    simp only [lowerExpr]
    refine Keeps.bind (by assumption) fun point => Keeps.bind (by keep) fun scalar => ?_
    ends (keeps_shaped (keeps_jubjubMulRow point scalar)
      (by cached_shape ("ec_mul", [point, scalar], none)))
  case case76 domain _ _ _ _ =>
    simp only [lowerExpr]
    refine Keeps.bind (by assumption) fun a => Keeps.bind (by keep) fun b => ?_
    ends (keeps_shaped (keeps_hashRow "transient_hash" (by decide) [fieldImmediate domain, a, b])
      (by cached_shape ("transient_hash", [fieldImmediate domain, a, b], none)))
  case case111 => simp only [lowerBytes]; exact keeps_byteReference _ _
  case case143 =>
    simp only [lowerBytes]
    refine Keeps.bind (by assumption) fun value => ?_
    ends (keeps_byteScope _ value (by assumption))
  case case144 =>
    simp only [lowerBytes, *]
    refine Keeps.bind (by assumption) fun value => ?_
    ends (keeps_scope _ value (by assumption))
  case case112 | case114 | case115 | case116 | case117 | case118 | case119 | case120
      | case121 | case124 | case133 | case136 | case146 | case127 | case129 | case130 | case131
          | case132 | case139 | case140 | case141 | case145 =>
    simp only [lowerBytes, *]
    keep
  case case113 =>
    simp only [lowerBytes]
    refine Keeps.bind (by assumption) fun operand => ?_
    refine Keeps.bind (Keeps.mapTexts fun value member => (keeps_copy value).weaken ?_) fun _ =>
      by keep
    held_names
  case case98 | case99 | case100 => (simp only [lowerFabHashFields, *]; keep)
  case case101 | case102 | case103 | case104 | case105 | case106 | case107 | case110 =>
    simp only [lowerFabHashField]
    keep
  case case147 | case148 => (simp only [lowerNativeVectorFields]; keep)
  case case149 | case150 => (simp only [lowerBytes32VectorFields]; keep)
  case case108 | case109 =>
    simp only [lowerFabHashField, *]
    keep
  case case122 environment type values compiled valid fields accepted payload =>
    simp only [lowerBytes, valid, accepted, pure_bind]
    refine Keeps.bind (payload fields) fun operands => ?_
    refine (keeps_sha512Fab _ _ operands fun _ => ?_).fewer (by held_names)
    exact fab.hash _ _ _ _ _ valid accepted
  case case123 environment type values compiled valid message refused payload =>
    simp only [lowerBytes, valid, refused, pure_bind]
    refine keeps_rejected (Keeps.bind ((payload []).weaken (by simp)) fun operands => ?_)
    exact (keeps_sha512Fab _ _ operands False.elim).fewer (by held_names)
  case case125 environment type values compiled valid fields accepted payload =>
    simp only [lowerBytes, valid, accepted, pure_bind]
    refine Keeps.bind (payload fields) fun operands => ?_
    refine (keeps_keccak256Fab _ _ operands fun _ => ?_).fewer (by held_names)
    exact fab.hash _ _ _ _ _ valid accepted
  case case126 environment type values compiled valid message refused payload =>
    simp only [lowerBytes, valid, refused, pure_bind]
    refine keeps_rejected (Keeps.bind ((payload []).weaken (by simp)) fun operands => ?_)
    exact (keeps_keccak256Fab _ _ operands False.elim).fewer (by held_names)
  case case128 =>
    simp only [lowerBytes]
    refine Keeps.bind (by assumption) fun point => ?_
    refine Keeps.bindKnown (fact := fun fields => fields.length = 5) (by keep)
      (fun state => .inr (encodePoint_five point state)) fun fields => ?_
    exact (keeps_pointDigest fields).fewer (by held_names)
  case case134 environment type values compiled valid fields accepted payload =>
    simp only [lowerBytes, valid, accepted, pure_bind]
    refine Keeps.bind (payload fields) fun operands => ?_
    refine Keeps.bind ((keeps_persistentHash _ _ operands fun _ => ?_).fewer (by held_names))
      fun _ => by keep
    rw [alignment_fab]
    exact fab.hash _ _ _ _ _ valid accepted
  case case135 environment type values compiled valid message refused payload =>
    simp only [lowerBytes, valid, refused, pure_bind]
    refine keeps_rejected (Keeps.bind ((payload []).weaken (by simp)) fun operands => ?_)
    refine Keeps.bind ((keeps_persistentHash _ _ operands False.elim).fewer (by held_names))
      fun _ => by keep
  case case142 =>
    simp only [lowerBytes]
    refine Keeps.bind (by assumption) fun bit => Keeps.bind (by keep) fun yes =>
      Keeps.bind (by keep) fun yes => Keeps.bind (by keep) fun no =>
      Keeps.bind (by keep) fun no => ?_
    refine Keeps.bind ((keeps_selectChunks bit yes no).weaken (by held_names)) fun _ => by keep
  case case42 environment type values compiled valid fields accepted payload =>
    simp only [lowerExpr, valid, accepted, pure_bind]
    split
    all_goals try refine Keeps.bind (keeps_reject _) fun _ => ?_
    all_goals
      refine Keeps.bind ((payload fields).weaken (by simp)) fun operands => ?_
      ends (keeps_shaped (keeps_hashRow "hash_to_curve" (by decide) operands)
        (by cached_shape ("hash_to_curve", operands, none)))
  case case43 environment type values compiled valid message refused payload =>
    simp only [lowerExpr, valid, refused, pure_bind]
    refine keeps_rejected ?_
    split
    all_goals try refine Keeps.bind (keeps_reject _) fun _ => ?_
    all_goals
      refine Keeps.bind ((payload []).weaken (by simp)) fun operands => ?_
      ends (keeps_shaped (keeps_hashRow "hash_to_curve" (by decide) operands)
        (by cached_shape ("hash_to_curve", operands, none)))
  case case48 environment type opening values compiled valid fields accepted first payload =>
    simp only [lowerExpr, valid, accepted, pure_bind]
    split
    all_goals try refine Keeps.bind (keeps_reject _) fun _ => ?_
    all_goals
      refine Keeps.bind (first.weaken (by simp)) fun opening => ?_
      refine Keeps.bind ((payload fields).weaken (by simp)) fun operands => ?_
      ends (keeps_shaped (keeps_hashRow "transient_hash" (by decide) (opening :: operands))
        (by cached_shape ("transient_hash", opening :: operands, none)))
  case case49 environment type opening values compiled valid message refused first payload =>
    simp only [lowerExpr, valid, refused, pure_bind]
    refine keeps_rejected ?_
    split
    all_goals try refine Keeps.bind (keeps_reject _) fun _ => ?_
    all_goals
      refine Keeps.bind (first.weaken (by simp)) fun opening => ?_
      refine Keeps.bind ((payload []).weaken (by simp)) fun operands => ?_
      ends (keeps_shaped (keeps_hashRow "transient_hash" (by decide) (opening :: operands))
        (by cached_shape ("transient_hash", opening :: operands, none)))
  case case137 environment type opening values compiled valid fields accepted first payload =>
    simp only [lowerBytes, valid, accepted, pure_bind]
    split
    all_goals try refine Keeps.bind (keeps_reject _) fun _ => ?_
    all_goals
      refine Keeps.bind (first.weaken (by simp)) fun opening => Keeps.bind (by keep) fun chunks =>
          ?_
      refine Keeps.bind ((payload fields).weaken (by simp)) fun operands => ?_
      refine Keeps.bind ((keeps_persistentHash _ _ _ fun _ => ?_).fewer (by held_names))
        fun _ => by keep
      rw [alignment_commit]
      exact fab.commit _ _ _ _ _ valid accepted
  case case138 environment type opening values compiled valid message refused first payload =>
    simp only [lowerBytes, valid, refused, pure_bind]
    refine keeps_rejected ?_
    split
    all_goals try refine Keeps.bind (keeps_reject _) fun _ => ?_
    all_goals
      refine Keeps.bind (first.weaken (by simp)) fun opening => Keeps.bind (by keep) fun chunks =>
          ?_
      refine Keeps.bind ((payload []).weaken (by simp)) fun operands => ?_
      refine Keeps.bind ((keeps_persistentHash _ _ _ False.elim).fewer (by held_names))
        fun _ => by keep

theorem keeps_lowerExpr (fab : FabLayouts layout) (value : Expr ty) :
    Keeps True layout [] (lowerExpr value) :=
  (lowering_keeps fab).2.1 value

theorem keeps_lowerBytes (fab : FabLayouts layout) (value : Expr (.bytes length)) :
    Keeps True layout [] (lowerBytes value) :=
  (lowering_keeps fab).2.2.2.2.1 value

theorem keeps_lowerOpaqueBytes (fab : FabLayouts layout) (value : Expr .opaqueBytes) :
    Keeps True layout [] (lowerOpaqueBytes value) :=
  (lowering_keeps fab).1 value

theorem keeps_lowerOpaqueString (fab : FabLayouts layout) (value : Expr .opaqueString) :
    Keeps True layout [] (lowerOpaqueString value) :=
  (lowering_keeps fab).2.2.2.2.2.2.2 value

theorem keeps_lowerFabHashFields (fab : FabLayouts layout) (fields : List (String × Types.Layout))
    (values : List (Sigma Expr)) : Keeps True layout [] (lowerFabHashFields fields values) :=
  (lowering_keeps fab).2.2.1 fields values

theorem keeps_lowerNativeVectorFields (fab : FabLayouts layout) (values : List (Expr .native)) :
    Keeps True layout [] (lowerNativeVectorFields values) :=
  (lowering_keeps fab).2.2.2.2.2.1 values

theorem keeps_lowerBytes32VectorFields (fab : FabLayouts layout)
    (values : List (Expr (.bytes 32))) : Keeps True layout [] (lowerBytes32VectorFields values) :=
  (lowering_keeps fab).2.2.2.2.2.2.1 values

theorem keeps_lowerFabHashField (fab : FabLayouts layout) (shape : Types.Layout)
    (value : Sigma Expr) : Keeps True layout [] (lowerFabHashField shape value) :=
  (lowering_keeps fab).2.2.2.1 shape value

end Noctium.Verification.ReuseLowering
