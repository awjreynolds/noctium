import Noctium.Backend.Zkir.BytesExpressionCapacity

namespace Noctium.Backend.Zkir

open Lean
open Internal

theorem lowerExpr_jubjubScalarFromNative_preservesOutputCapacityFrame
    (value : Expr .native)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubScalarFromNative value)) := by
  simp only [lowerExpr]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerJubjubScalarFromNative_preservesOutputCapacityFrame)

theorem lowerExpr_jubjubScalarToNative_preservesOutputCapacityFrame
    (value : Expr .jubjubScalar)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubScalarToNative value)) := by
  simp only [lowerExpr]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerJubjubScalarToNative_preservesOutputCapacityFrame)

theorem lowerExpr_jubjubMulGenerator_preservesOutputCapacityFrame
    (scalar : Expr .jubjubScalar)
    (scalarFrame : PreservesOutputCapacityFrame (lowerExpr scalar)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubMulGenerator scalar)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ scalarFrame
  intro scalar
  exact cachedJubjubOutput_preservesOutputCapacityFrame
    ("ec_mul_generator", [scalar], none) "ec_mul_generator"
    (fun output => [("scalar", toJson scalar), ("output", toJson output)])
    (by
      intro output
      apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
      all_goals
        simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
          Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
          Lean.ToJson.toJson]
        rfl)

theorem lowerExpr_jubjubMul_preservesOutputCapacityFrame
    (point : Expr .jubjubPoint) (scalar : Expr .jubjubScalar)
    (pointFrame : PreservesOutputCapacityFrame (lowerExpr point))
    (scalarFrame : PreservesOutputCapacityFrame (lowerExpr scalar)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubMul point scalar)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ pointFrame
  intro loweredPoint
  apply bind_preservesOutputCapacityFrame _ _ scalarFrame
  intro loweredScalar
  exact cachedJubjubOutput_preservesOutputCapacityFrame
    ("ec_mul", [loweredPoint, loweredScalar], none) "ec_mul"
    (fun output => [("a", toJson loweredPoint), ("scalar", toJson loweredScalar),
      ("output", toJson output)])
    (by
      intro output
      apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
      all_goals
        simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
          Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem,
          Lean.ToJson.toJson]
        rfl)

theorem lowerExpr_jubjubAdd_preservesOutputCapacityFrame
    (left right : Expr .jubjubPoint)
    (leftFrame : PreservesOutputCapacityFrame (lowerExpr left))
    (rightFrame : PreservesOutputCapacityFrame (lowerExpr right)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubAdd left right)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ leftFrame
  intro loweredLeft
  apply bind_preservesOutputCapacityFrame _ _ rightFrame
  intro loweredRight
  exact ordinaryBinary_preservesOutputCapacityFrame "add" loweredLeft loweredRight
    ⟨by decide, by decide, by decide⟩

theorem lowerExpr_jubjubNeg_preservesOutputCapacityFrame
    (point : Expr .jubjubPoint)
    (pointFrame : PreservesOutputCapacityFrame (lowerExpr point)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubNeg point)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ pointFrame
  intro loweredPoint
  exact ordinaryUnary_preservesOutputCapacityFrame "neg" loweredPoint
    ⟨by decide, by decide, by decide⟩

theorem lowerExpr_jubjubCoordinate_preservesOutputCapacityFrame
    (point : Expr .jubjubPoint) (index : Nat)
    (pointFrame : PreservesOutputCapacityFrame (lowerExpr point)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubCoordinate point index)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ pointFrame
  intro loweredPoint
  apply bind_preservesOutputCapacityFrame _ _
    (lowerPointCoordinates_preservesOutputCapacityFrame loweredPoint)
  intro coordinates
  split
  · exact pure_preservesOutputCapacityFrame _
  · exact pure_preservesOutputCapacityFrame _
  · exact rejectThenPure_preservesOutputCapacityFrame _ _

theorem lowerExpr_jubjubFromCoordinates_preservesOutputCapacityFrame
    (x y : Expr .native)
    (xFrame : PreservesOutputCapacityFrame (lowerExpr x))
    (yFrame : PreservesOutputCapacityFrame (lowerExpr y)) :
    PreservesOutputCapacityFrame (lowerExpr (.jubjubFromCoordinates x y)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ xFrame
  intro loweredX
  apply bind_preservesOutputCapacityFrame _ _ yFrame
  intro loweredY
  exact lowerPointFromCoordinates_preservesOutputCapacityFrame loweredX loweredY

theorem lowerBytes_copyValue_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.copyValue value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operands
  apply bind_preservesOutputCapacityFrame _ _
    (listMapM_preservesOutputCapacityFrame operands.values
      (fun value => unary "copy" value "val")
      (by intro value; exact copyVal_preservesOutputCapacityFrame value))
  intro copied
  exact pure_preservesOutputCapacityFrame {operands with values := copied}

theorem lowerBytes_sha256_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.sha256 value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operands
  split
  · apply bind_preservesOutputCapacityFrame _ _
      (alignedBytes32Fields_preservesOutputCapacityFrame operands.values)
    rintro ⟨highByte, low31⟩
    apply bind_preservesOutputCapacityFrame _ _
      (lowerPersistentHash_preservesOutputCapacityFrame
        "bytes32" bytes32Alignment [highByte, low31])
    intro outputs
    exact pure_preservesOutputCapacityFrame ({values := outputs, packed := true} : ByteOperands)
  · exact lowerFixedByteHash_preservesOutputCapacityFrame
      "persistent_hash" length 32 operands ⟨by decide, by decide, by decide⟩

theorem lowerBytes_keccak256_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.keccak256 value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operands
  exact lowerFixedByteHash_preservesOutputCapacityFrame
    "keccak256" length 32 operands ⟨by decide, by decide, by decide⟩

theorem lowerBytes_keccak256Secp256k1Point_preservesOutputCapacityFrame
    (value : Expr (.foreign (.point .secp256k1)))
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerBytes (.keccak256Secp256k1Point value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro point
  apply bind_preservesOutputCapacityFrame _ _
    (encodeForeign_preservesOutputCapacityFrame (.point .secp256k1) point)
  intro fields
  exact lowerAlignedDigest_preservesOutputCapacityFrame "keccak256" 32
    (Json.arr (fabHashAlignmentAtoms (.curve (.foreign (.point .secp256k1)))).toArray)
    fields ("keccak256", fields, some 96) ⟨by decide, by decide, by decide⟩

theorem lowerBytes_persistentHashNative_preservesOutputCapacityFrame
    (value : Expr .native)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerBytes (.persistentHashNative value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro native
  apply bind_preservesOutputCapacityFrame _ _
    (lowerPersistentHash_preservesOutputCapacityFrame
      "native-field" nativeFieldAlignment [native])
  intro outputs
  exact pure_preservesOutputCapacityFrame ({values := outputs, packed := true} : ByteOperands)

theorem lowerExpr_foreignFromBytes_preservesOutputCapacityFrame {kind : Foreign.Kind} {length : Nat}
    (value : Expr (.bytes length))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame
      (lowerExpr (.foreignFromBytes (kind := kind) (length := length) value)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operands
  exact lowerForeignFromBytes_preservesOutputCapacityFrame kind length operands

theorem Internal.lowerExprSingleton_preservesOutputCapacityFrame
    (expression : Expr ty)
    (expressionFrame : PreservesOutputCapacityFrame (lowerExpr expression)) :
    PreservesOutputCapacityFrame (do
      let value ← lowerExpr expression
      pure [value]) := by
  apply bind_preservesOutputCapacityFrame _ _ expressionFrame
  intro value
  exact pure_preservesOutputCapacityFrame [value]

theorem lowerFabHashField_preservesOutputCapacityFrame
    (layout : Types.Layout) (value : Sigma Expr)
    (exprFrame : ∀ {ty : Ty} (expression : Expr ty),
      value = (⟨ty, expression⟩ : Sigma Expr) →
        PreservesOutputCapacityFrame (lowerExpr expression))
    (bytesFrame : ∀ {length : Nat} (expression : Expr (.bytes length)),
      value = (⟨.bytes length, expression⟩ : Sigma Expr) →
        PreservesOutputCapacityFrame (lowerBytes expression)) :
    PreservesOutputCapacityFrame (lowerFabHashField layout value) := by
  fun_cases lowerFabHashField layout value
  case case1 layoutLength sourceLength expression =>
    apply bind_preservesOutputCapacityFrame _ _ (bytesFrame expression rfl)
    intro bytes
    split
    · split
      · apply bind_preservesOutputCapacityFrame _ _
          (alignedBytes32Value_preservesOutputCapacityFrame _ bytes.values)
        intro chunks
        rcases chunks with ⟨highByte, low31⟩
        exact pure_preservesOutputCapacityFrame [highByte, low31]
      · apply bind_preservesOutputCapacityFrame _ _
          (alignedBytes32Fields_preservesOutputCapacityFrame bytes.values)
        intro chunks
        rcases chunks with ⟨highByte, low31⟩
        exact pure_preservesOutputCapacityFrame [highByte, low31]
    · apply bind_preservesOutputCapacityFrame _ _
        (byteChunks_preservesOutputCapacityFrame layoutLength bytes)
      intro chunks
      exact pure_preservesOutputCapacityFrame chunks.reverse
  case case2 expression =>
    exact lowerExprSingleton_preservesOutputCapacityFrame expression
      (exprFrame expression rfl)
  case case3 expression =>
    exact lowerExprSingleton_preservesOutputCapacityFrame expression
      (exprFrame expression rfl)
  case case4 maximum expression =>
    exact lowerExprSingleton_preservesOutputCapacityFrame expression
      (exprFrame expression rfl)
  case case5 id maximum tagMaximum padding variants valueMaximum expression =>
    exact lowerExprSingleton_preservesOutputCapacityFrame expression
      (exprFrame expression rfl)
  case case6 expression =>
    apply bind_preservesOutputCapacityFrame _ _ (exprFrame expression rfl)
    intro scalar
    apply bind_preservesOutputCapacityFrame _ _
      (lowerJubjubScalarToNative_preservesOutputCapacityFrame scalar)
    intro encoded
    exact pure_preservesOutputCapacityFrame [encoded]
  case case7 expression =>
    apply bind_preservesOutputCapacityFrame _ _ (exprFrame expression rfl)
    intro point
    apply bind_preservesOutputCapacityFrame _ _
      (lowerPointCoordinates_preservesOutputCapacityFrame point)
    intro coordinates
    rcases coordinates with ⟨x, y⟩
    exact pure_preservesOutputCapacityFrame [x, y]
  case case8 expected actual expression _ equal =>
    change PreservesOutputCapacityFrame (do
      let lowered ← lowerExpr expression
      encodeForeign actual lowered)
    apply bind_preservesOutputCapacityFrame _ _ (exprFrame expression rfl)
    intro lowered
    exact encodeForeign_preservesOutputCapacityFrame actual lowered
  case case9 expected actual expression _ equal =>
    change PreservesOutputCapacityFrame (do
      rejectLowering "mixed FAB curve type differs from its checked layout"
      let lowered ← lowerExpr expression
      encodeForeign actual lowered)
    apply bind_preservesOutputCapacityFrame _ _
      (emit_preservesOutputCapacityFrame "noctium_invalid_lowering"
        [("message", toJson "mixed FAB curve type differs from its checked layout")])
    intro ignored
    apply bind_preservesOutputCapacityFrame _ _ (exprFrame expression rfl)
    intro lowered
    exact encodeForeign_preservesOutputCapacityFrame actual lowered
  case case10 layout value =>
    exact rejectThenPure_preservesOutputCapacityFrame
      "mixed FAB field type differs from its checked layout" []

private theorem lowerFabHashFields_preservesOutputCapacityFrame
    (fields : List (String × Types.Layout)) (values : List (Sigma Expr))
    (exprFrame : ∀ {ty : Ty} (expression : Expr ty),
      (⟨ty, expression⟩ : Sigma Expr) ∈ values →
        PreservesOutputCapacityFrame (lowerExpr expression))
    (bytesFrame : ∀ {length : Nat} (expression : Expr (.bytes length)),
      (⟨.bytes length, expression⟩ : Sigma Expr) ∈ values →
        PreservesOutputCapacityFrame (lowerBytes expression)) :
    PreservesOutputCapacityFrame (lowerFabHashFields fields values) := by
  induction fields generalizing values with
  | nil =>
    cases values with
    | nil =>
      simp only [lowerFabHashFields]
      exact pure_preservesOutputCapacityFrame []
    | cons value rest =>
      simp only [lowerFabHashFields]
      exact rejectThenPure_preservesOutputCapacityFrame
        "mixed FAB field count differs from its checked layout" []
  | cons field fields ih =>
    cases values with
    | nil =>
      simp only [lowerFabHashFields]
      exact rejectThenPure_preservesOutputCapacityFrame
        "mixed FAB field count differs from its checked layout" []
    | cons value rest =>
      simp only [lowerFabHashFields]
      apply bind_preservesOutputCapacityFrame _ _
        (lowerFabHashField_preservesOutputCapacityFrame field.2 value
          (by
            intro ty expression equal
            subst value
            exact exprFrame expression (by simp))
          (by
            intro length expression equal
            subst value
            exact bytesFrame expression (by simp)))
      intro aligned
      apply bind_preservesOutputCapacityFrame _ _
      · apply ih
        · intro ty expression member
          exact exprFrame expression (List.mem_cons_of_mem value member)
        · intro length expression member
          exact bytesFrame expression (List.mem_cons_of_mem value member)
      · intro restFields
        exact pure_preservesOutputCapacityFrame (aligned ++ restFields)

end Noctium.Backend.Zkir
