import Noctium.Backend.Zkir.ForeignCapacity
import Noctium.Backend.Zkir.Expression

namespace Noctium.Backend.Zkir

open Lean
open Internal

theorem lowerBytes_reverse_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.reverseBytes value)) := by
  simp only [lowerBytes]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerFixedReverse_preservesOutputCapacityFrame length)

theorem lowerBytes_reverse32_preservesOutputCapacityFrame (value : Expr (.bytes 32))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.reverseBytes32 value)) := by
  simp only [lowerBytes]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerFixedReverse_preservesOutputCapacityFrame 32)

theorem lowerBytes_slice_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length)) (start stop : Nat)
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.sliceBytes value start stop)) := by
  simp only [lowerBytes]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerFixedSlice_preservesOutputCapacityFrame length start stop)

theorem lowerBytes_concat_preservesOutputCapacityFrame {leftLength rightLength : Nat}
    (left : Expr (.bytes leftLength)) (right : Expr (.bytes rightLength))
    (leftFrame : PreservesOutputCapacityFrame (lowerBytes left))
    (rightFrame : PreservesOutputCapacityFrame (lowerBytes right)) :
    PreservesOutputCapacityFrame (lowerBytes (.concatBytes left right)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ leftFrame
  intro leftBytes
  exact bind_preservesOutputCapacityFrame _ _ rightFrame
    (lowerFixedConcat_preservesOutputCapacityFrame leftLength rightLength leftBytes)

theorem lowerBytes_toBytes32_preservesOutputCapacityFrame (value : Expr ty)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerBytes (.toBytes32 value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro input
  split
  · exact pure_preservesOutputCapacityFrame _
  · apply bind_preservesOutputCapacityFrame _ _ (lowerToBytes32_preservesOutputCapacityFrame input)
    intro _
    exact pure_preservesOutputCapacityFrame _

theorem lowerExpr_fromBytes32_preservesOutputCapacityFrame (target : Ty)
    (value : Expr (.bytes 32))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerExpr (.fromBytes32 (target := target) value)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operands
  exact lowerFromBytes32_preservesOutputCapacityFrame target operands.values

theorem lowerExpr_fromBytes_preservesOutputCapacityFrame (target : Ty) {length : Nat}
    (value : Expr (.bytes length))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerExpr (.fromBytes (target := target) value)) := by
  simp only [lowerExpr]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerFromBytes_preservesOutputCapacityFrame target length)

theorem lowerExpr_toBytes32At_preservesOutputCapacityFrame (value : Expr ty) (index : Nat)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.bytesAt (.toBytes32 value) index)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro input
  split
  · exact lowerFixedByteAt_preservesOutputCapacityFrame 32 index _
  · exact bind_preservesOutputCapacityFrame _ _ (lowerToBytes32Bytes_preservesOutputCapacityFrame input)
      (lowerRawFixedByteAt_preservesOutputCapacityFrame 32 index)

theorem lowerExpr_reverseBytes32At_preservesOutputCapacityFrame
    (value : Expr (.bytes 32)) (index : Nat)
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerExpr (.bytesAt (.reverseBytes32 value) index)) := by
  simp only [lowerExpr]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerReversedBytes32ByteAt_preservesOutputCapacityFrame index)

theorem lowerBytes_foreignToBytes_preservesOutputCapacityFrame {kind : Foreign.Kind}
    (value : Expr (.foreign kind))
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerBytes (.foreignToBytes value)) := by
  simp only [lowerBytes]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerForeignToBytes_preservesOutputCapacityFrame kind)

theorem lowerNativeVectorFields_preservesOutputCapacityFrame
    (values : List (Expr .native))
    (memberFrame : ∀ value ∈ values,
      PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerNativeVectorFields values) := by
  induction values with
  | nil =>
    simp only [lowerNativeVectorFields]
    exact pure_preservesOutputCapacityFrame []
  | cons value rest ih =>
    simp only [lowerNativeVectorFields]
    apply bind_preservesOutputCapacityFrame _ _ (memberFrame value (by simp))
    intro first
    apply bind_preservesOutputCapacityFrame _ _
    · apply ih
      intro item itemMem
      exact memberFrame item (List.mem_cons_of_mem value itemMem)
    · intro tail
      exact pure_preservesOutputCapacityFrame (first :: tail)

theorem lowerBytes32VectorFields_preservesOutputCapacityFrame
    (values : List (Expr (.bytes 32)))
    (memberFrame : ∀ value ∈ values,
      PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes32VectorFields values) := by
  induction values with
  | nil =>
    simp only [lowerBytes32VectorFields]
    exact pure_preservesOutputCapacityFrame []
  | cons value rest ih =>
    simp only [lowerBytes32VectorFields]
    apply bind_preservesOutputCapacityFrame _ _ (memberFrame value (by simp))
    intro operands
    apply bind_preservesOutputCapacityFrame _ _
      (alignedBytes32Value_preservesOutputCapacityFrame value operands.values)
    intro chunks
    rcases chunks with ⟨highByte, low31⟩
    apply bind_preservesOutputCapacityFrame _ _
    · apply ih
      intro item itemMem
      exact memberFrame item (List.mem_cons_of_mem value itemMem)
    · intro tail
      exact pure_preservesOutputCapacityFrame ([highByte, low31] ++ tail)

theorem lowerBytes_persistentHashVector32_preservesOutputCapacityFrame
    (values : List (Expr (.bytes 32)))
    (members : ∀ value ∈ values, PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.persistentHashVector32 values)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _
    (lowerBytes32VectorFields_preservesOutputCapacityFrame values members)
  intro operands
  split
  all_goals
    apply bind_preservesOutputCapacityFrame _ _
      (lowerPersistentHash_preservesOutputCapacityFrame _ _ _)
    intro _
    exact pure_preservesOutputCapacityFrame _

theorem lowerBytes_persistentHashNativeVector_preservesOutputCapacityFrame
    (values : List (Expr .native))
    (members : ∀ value ∈ values, PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerBytes (.persistentHashNativeVector values)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _
    (lowerNativeVectorFields_preservesOutputCapacityFrame values members)
  intro operands
  split
  all_goals
    apply bind_preservesOutputCapacityFrame _ _
      (lowerPersistentHash_preservesOutputCapacityFrame _ _ _)
    intro _
    exact pure_preservesOutputCapacityFrame _

theorem lowerExpr_boolAnd_preservesOutputCapacityFrame (left right : Expr .bool)
    (leftFrame : PreservesOutputCapacityFrame (lowerExpr left))
    (rightFrame : PreservesOutputCapacityFrame (lowerExpr right)) :
    PreservesOutputCapacityFrame (lowerExpr (.boolAnd left right)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ leftFrame
  intro a
  apply bind_preservesOutputCapacityFrame _ _ rightFrame
  intro b
  exact lowerBoolGate_preservesOutputCapacityFrame "and" a b ⟨by decide, by decide, by decide⟩

theorem lowerExpr_boolOr_preservesOutputCapacityFrame (left right : Expr .bool)
    (leftFrame : PreservesOutputCapacityFrame (lowerExpr left))
    (rightFrame : PreservesOutputCapacityFrame (lowerExpr right)) :
    PreservesOutputCapacityFrame (lowerExpr (.boolOr left right)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ leftFrame
  intro a
  apply bind_preservesOutputCapacityFrame _ _ rightFrame
  intro b
  exact lowerBoolGate_preservesOutputCapacityFrame "or" a b ⟨by decide, by decide, by decide⟩

theorem lowerExpr_boolXor_preservesOutputCapacityFrame (left right : Expr .bool)
    (leftFrame : PreservesOutputCapacityFrame (lowerExpr left))
    (rightFrame : PreservesOutputCapacityFrame (lowerExpr right)) :
    PreservesOutputCapacityFrame (lowerExpr (.boolXor left right)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ leftFrame
  intro a
  apply bind_preservesOutputCapacityFrame _ _ rightFrame
  intro b
  split
  · exact ordinaryUnary_preservesOutputCapacityFrame "not" b ⟨by decide, by decide, by decide⟩
  · exact ordinaryUnary_preservesOutputCapacityFrame "not" a ⟨by decide, by decide, by decide⟩
  · exact lowerBoolGate_preservesOutputCapacityFrame "xor" a b ⟨by decide, by decide, by decide⟩

theorem lowerExpr_cast_preservesOutputCapacityFrame (target : Ty) (value : Expr source)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.cast target value)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro output
  cases target <;> try exact rejectThenPure_preservesOutputCapacityFrame _ _
  · exact pure_preservesOutputCapacityFrame output
  · apply bind_preservesOutputCapacityFrame _ _
      (ordinaryBinary_preservesOutputCapacityFrame "test_eq" output "0x00"
        ⟨by decide, by decide, by decide⟩)
    intro zero
    exact ordinaryUnary_preservesOutputCapacityFrame "not" zero ⟨by decide, by decide, by decide⟩
  · apply bind_preservesOutputCapacityFrame _ _ (constrainUnsigned_preservesOutputCapacityFrame _ output)
    intro _
    exact pure_preservesOutputCapacityFrame output

theorem lowerExpr_inv_preservesOutputCapacityFrame (value : Expr ty)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.inv value)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operand
  have tailFrame (nonzeroOperand : String) := bind_preservesOutputCapacityFrame _
    (fun isZero => do
      let isNonzero ← unary "not" isZero
      emit "assert" [("cond", toJson isNonzero)]
      unary "inv" operand)
    (ordinaryBinary_preservesOutputCapacityFrame "test_eq" nonzeroOperand "0x00"
      ⟨by decide, by decide, by decide⟩) (by
        intro isZero
        apply bind_preservesOutputCapacityFrame _ _
          (ordinaryUnary_preservesOutputCapacityFrame "not" isZero ⟨by decide, by decide, by decide⟩)
        intro isNonzero
        apply bind_preservesOutputCapacityFrame _ _
          (emit_preservesOutputCapacityFrame "assert" [("cond", toJson isNonzero)])
        intro _
        exact ordinaryUnary_preservesOutputCapacityFrame "inv" operand ⟨by decide, by decide, by decide⟩)
  cases ty
  all_goals
    first
    | simpa only [pure_bind] using tailFrame operand
    | exact bind_preservesOutputCapacityFrame _ _
        (lowerJubjubScalarToNative_preservesOutputCapacityFrame operand) tailFrame
    | apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
      intro _
      simpa only [pure_bind] using tailFrame operand

theorem lowerExpr_hashToCurve_preservesOutputCapacityFrame (values : List (Expr .native))
    (members : ∀ value ∈ values, PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.hashToCurve values)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _
    (lowerNativeVectorFields_preservesOutputCapacityFrame values members)
  intro operands
  apply cachedScalarOutput_preservesOutputCapacityFrame
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem lowerExpr_transientHash_preservesOutputCapacityFrame (values : List (Expr .native))
    (members : ∀ value ∈ values, PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.transientHash values)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _
    (lowerNativeVectorFields_preservesOutputCapacityFrame values members)
  intro operands
  apply cachedScalarOutput_preservesOutputCapacityFrame
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem lowerExpr_foreignUnary_preservesOutputCapacityFrame (op : Foreign.UnaryOp)
    (value : Expr (.foreign op.inputKind))
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.foreignUnary op value)) := by
  simp only [lowerExpr]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame (lowerForeignUnary_preservesOutputCapacityFrame op)

theorem lowerExpr_foreignBinary_preservesOutputCapacityFrame (op : Foreign.BinaryOp)
    (left : Expr (.foreign op.leftKind)) (right : Expr (.foreign op.rightKind))
    (leftFrame : PreservesOutputCapacityFrame (lowerExpr left))
    (rightFrame : PreservesOutputCapacityFrame (lowerExpr right)) :
    PreservesOutputCapacityFrame (lowerExpr (.foreignBinary op left right)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ leftFrame
  intro a
  exact bind_preservesOutputCapacityFrame _ _ rightFrame (lowerForeignBinary_preservesOutputCapacityFrame op a)

theorem lowerExpr_foreignEncodedField_preservesOutputCapacityFrame {kind : Foreign.Kind}
    (value : Expr (.foreign kind)) (index : Nat)
    (valueFrame : PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerExpr (.foreignEncodedField value index)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro output
  apply bind_preservesOutputCapacityFrame _ _ (encodeForeign_preservesOutputCapacityFrame kind output)
  intro fields
  split
  · exact pure_preservesOutputCapacityFrame _
  · exact rejectThenPure_preservesOutputCapacityFrame _ _

theorem Internal.cachedJubjubOutput_preservesOutputCapacityFrame
    (key : ExpressionKey) (opcode : String) (fields : String → List (String × Json))
    (outputCount : ∀ output,
      Native.outputDefinitionsInInstruction (instruction opcode (fields output)) = 1) :
    PreservesOutputCapacityFrame (do
      if let some existing := (← get).expressions.lookup key then return existing
      let output ← fresh
      emit opcode (fields output)
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output) := by
  exact cachedScalarOutput_preservesOutputCapacityFrame key opcode fields outputCount

end Noctium.Backend.Zkir
