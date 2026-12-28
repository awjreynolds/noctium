import Noctium.Backend.Zkir.BytesCapacity
import Noctium.Backend.Zkir.Expression

namespace Noctium.Backend.Zkir

open Lean
open Internal

theorem Internal.lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame
    (name : String) (value : LowerM String)
    (valueFrame : PreservesOutputCapacityFrame value)
    (body : LowerM α) (bodyFrame : PreservesOutputCapacityFrame body) :
    PreservesOutputCapacityFrame (do
      let value ← value
      let aliases := (← get).aliases
      modify fun state => {state with aliases := (name, value) :: aliases}
      let result ← body
      modify fun state => {state with aliases}
      pure result) := by
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro lowered
  have getFrame : PreservesOutputCapacityFrame (get : StateM LowerState LowerState) := by
    intro state
    exact OutputCapacityFrame.refl state
  apply bind_preservesOutputCapacityFrame _ _ getFrame
  intro original
  apply bind_preservesOutputCapacityFrame _ _
    (modify_preservesOutputCapacityFrame
      (fun state => {state with aliases := (name, lowered) :: original.aliases})
      (fun _ => rfl) (fun _ => rfl))
  intro _
  apply bind_preservesOutputCapacityFrame _ _ bodyFrame
  intro result
  apply bind_preservesOutputCapacityFrame _ _
    (modify_preservesOutputCapacityFrame
      (fun state => {state with aliases := original.aliases})
      (fun _ => rfl) (fun _ => rfl))
  intro _
  exact pure_preservesOutputCapacityFrame result

private theorem lowerExpr_letByteAliasEnvironment_preservesOutputCapacityFrame
    (name : String) (value : LowerM ByteOperands)
    (valueFrame : PreservesOutputCapacityFrame value)
    (body : LowerM α) (bodyFrame : PreservesOutputCapacityFrame body) :
    PreservesOutputCapacityFrame (do
      let value ← value
      let byteAliases := (← get).byteAliases
      modify fun state => {state with byteAliases := (name, value) :: byteAliases}
      let result ← body
      modify fun state => {state with byteAliases}
      pure result) := by
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro lowered
  have getFrame : PreservesOutputCapacityFrame (get : StateM LowerState LowerState) := by
    intro state
    exact OutputCapacityFrame.refl state
  apply bind_preservesOutputCapacityFrame _ _ getFrame
  intro original
  apply bind_preservesOutputCapacityFrame _ _
    (modify_preservesOutputCapacityFrame
      (fun state => {state with byteAliases := (name, lowered) :: original.byteAliases})
      (fun _ => rfl) (fun _ => rfl))
  intro _
  apply bind_preservesOutputCapacityFrame _ _ bodyFrame
  intro result
  apply bind_preservesOutputCapacityFrame _ _
    (modify_preservesOutputCapacityFrame
      (fun state => {state with byteAliases := original.byteAliases})
      (fun _ => rfl) (fun _ => rfl))
  intro _
  exact pure_preservesOutputCapacityFrame result

theorem lowerExpr_letE_preservesOutputCapacityFrame {source result : Ty}
    (name : String) (value : Expr source) (body : Expr result)
    (valueFrame : match source, value with
      | .bytes _, value => PreservesOutputCapacityFrame (lowerBytes value)
      | .opaqueBytes, value => PreservesOutputCapacityFrame (lowerOpaqueBytes value)
      | .opaqueString, value => PreservesOutputCapacityFrame (lowerOpaqueString value)
      | _, value => PreservesOutputCapacityFrame (lowerExpr value))
    (bodyFrame : PreservesOutputCapacityFrame (lowerExpr body)) :
    PreservesOutputCapacityFrame (lowerExpr (Expr.letE name value body)) := by
  cases source with
  | bytes length =>
    simp only [lowerExpr]
    exact lowerExpr_letByteAliasEnvironment_preservesOutputCapacityFrame name
      (lowerBytes value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | opaqueBytes =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerOpaqueBytes value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | opaqueString =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerOpaqueString value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | native =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerExpr value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | bool =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerExpr value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | uint maximum =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerExpr value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | jubjubScalar =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerExpr value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | jubjubPoint =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerExpr value) (by simpa using valueFrame) (lowerExpr body) bodyFrame
  | foreign kind =>
    simp only [lowerExpr]
    exact lowerExpr_letAliasEnvironment_preservesOutputCapacityFrame name
      (lowerExpr value) (by simpa using valueFrame) (lowerExpr body) bodyFrame

theorem lowerBytes_letE_preservesOutputCapacityFrame {sourceLength resultLength : Nat}
    (name : String) (value : Expr (.bytes sourceLength)) (body : Expr (.bytes resultLength))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value))
    (bodyFrame : PreservesOutputCapacityFrame (lowerBytes body)) :
    PreservesOutputCapacityFrame (lowerBytes (Expr.letE name value body)) := by
  simp only [lowerBytes]
  exact lowerExpr_letByteAliasEnvironment_preservesOutputCapacityFrame name
    (lowerBytes value) valueFrame (lowerBytes body) bodyFrame

theorem lowerExpr_assertE_preservesOutputCapacityFrame {ty : Ty}
    (condition : Expr .bool) (body : Expr ty)
    (conditionFrame : PreservesOutputCapacityFrame (lowerExpr condition))
    (bodyFrame : PreservesOutputCapacityFrame (lowerExpr body)) :
    PreservesOutputCapacityFrame (lowerExpr (Expr.assertE condition body)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ conditionFrame
  intro lowered
  apply bind_preservesOutputCapacityFrame _ _
    (emit_preservesOutputCapacityFrame "assert" [("cond", toJson lowered)])
  intro _
  exact bodyFrame

theorem lowerBytes_assertE_preservesOutputCapacityFrame {length : Nat}
    (condition : Expr .bool) (body : Expr (.bytes length))
    (conditionFrame : PreservesOutputCapacityFrame (lowerExpr condition))
    (bodyFrame : PreservesOutputCapacityFrame (lowerBytes body)) :
    PreservesOutputCapacityFrame (lowerBytes (Expr.assertE condition body)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ conditionFrame
  intro lowered
  apply bind_preservesOutputCapacityFrame _ _
    (emit_preservesOutputCapacityFrame "assert" [("cond", toJson lowered)])
  intro _
  exact bodyFrame

theorem lowerOpaqueBytes_assertE_preservesOutputCapacityFrame
    (condition : Expr .bool) (body : Expr .opaqueBytes)
    (conditionFrame : PreservesOutputCapacityFrame (lowerExpr condition))
    (bodyFrame : PreservesOutputCapacityFrame (lowerOpaqueBytes body)) :
    PreservesOutputCapacityFrame (lowerOpaqueBytes (Expr.assertE condition body)) := by
  simp only [lowerOpaqueBytes]
  apply bind_preservesOutputCapacityFrame _ _ conditionFrame
  intro lowered
  apply bind_preservesOutputCapacityFrame _ _
    (emit_preservesOutputCapacityFrame "assert" [("cond", toJson lowered)])
  intro _
  exact bodyFrame

theorem lowerOpaqueString_assertE_preservesOutputCapacityFrame
    (condition : Expr .bool) (body : Expr .opaqueString)
    (conditionFrame : PreservesOutputCapacityFrame (lowerExpr condition))
    (bodyFrame : PreservesOutputCapacityFrame (lowerOpaqueString body)) :
    PreservesOutputCapacityFrame (lowerOpaqueString (Expr.assertE condition body)) := by
  simp only [lowerOpaqueString]
  apply bind_preservesOutputCapacityFrame _ _ conditionFrame
  intro lowered
  apply bind_preservesOutputCapacityFrame _ _
    (emit_preservesOutputCapacityFrame "assert" [("cond", toJson lowered)])
  intro _
  exact bodyFrame

theorem Internal.lowerExpr_ref_preservesOutputCapacityFrame {ty : Ty} (name : String) :
    PreservesOutputCapacityFrame (lowerExpr (Expr.ref name : Expr ty)) := by
  cases ty with
  | native | bool | uint _ | foreign _ =>
    simp only [lowerExpr]
    have getFrame : PreservesOutputCapacityFrame (get : LowerM LowerState) := by
      intro state
      exact OutputCapacityFrame.refl state
    apply bind_preservesOutputCapacityFrame _ _ getFrame
    intro snapshot
    exact pure_preservesOutputCapacityFrame
      (snapshot.aliases.lookup name |>.getD ("%input_" ++ name))
  | jubjubScalar | jubjubPoint =>
    simp only [lowerExpr]
    have getFrame : PreservesOutputCapacityFrame (get : LowerM LowerState) := by
      intro state
      exact OutputCapacityFrame.refl state
    apply bind_preservesOutputCapacityFrame _ _ getFrame
    intro snapshot
    cases hit : snapshot.aliases.lookup name with
    | some value => simpa only [hit] using pure_preservesOutputCapacityFrame value
    | none =>
      simpa only [hit] using
        (rejectThenPure_preservesOutputCapacityFrame "unbound typed Jubjub source symbol" "0x00")
  | bytes _ | opaqueBytes | opaqueString =>
    simp only [lowerExpr]
    exact rejectThenPure_preservesOutputCapacityFrame
      "byte strings require their typed FAB alignment" "0x00"

theorem Internal.lowerExpr_eq_preservesOutputCapacityFrame {ty : Ty}
    (left right : Expr ty)
    (leftFrame : match ty with
      | .opaqueBytes => PreservesOutputCapacityFrame (lowerOpaqueBytes left)
      | .opaqueString => PreservesOutputCapacityFrame (lowerOpaqueString left)
      | _ => PreservesOutputCapacityFrame (lowerExpr left))
    (rightFrame : match ty with
      | .opaqueBytes => PreservesOutputCapacityFrame (lowerOpaqueBytes right)
      | .opaqueString => PreservesOutputCapacityFrame (lowerOpaqueString right)
      | _ => PreservesOutputCapacityFrame (lowerExpr right)) :
    PreservesOutputCapacityFrame (lowerExpr (.eq left right)) := by
  cases ty with
  | opaqueBytes =>
    simp only [lowerExpr]
    apply bind_preservesOutputCapacityFrame _ _ leftFrame
    intro leftValue
    apply bind_preservesOutputCapacityFrame _ _ rightFrame
    intro rightValue
    exact ordinaryBinary_preservesOutputCapacityFrame "test_eq" leftValue rightValue
      ⟨by decide, by decide, by decide⟩
  | opaqueString =>
    simp only [lowerExpr]
    apply bind_preservesOutputCapacityFrame _ _ leftFrame
    intro leftValue
    apply bind_preservesOutputCapacityFrame _ _ rightFrame
    intro rightValue
    exact ordinaryBinary_preservesOutputCapacityFrame "test_eq" leftValue rightValue
      ⟨by decide, by decide, by decide⟩
  | native | bool | uint _ | bytes _ | jubjubScalar | jubjubPoint | foreign _ =>
    simp only [lowerExpr]
    apply bind_preservesOutputCapacityFrame _ _ leftFrame
    intro leftValue
    apply bind_preservesOutputCapacityFrame _ _ rightFrame
    intro rightValue
    exact ordinaryBinary_preservesOutputCapacityFrame "test_eq" leftValue rightValue
      ⟨by decide, by decide, by decide⟩

/-- SHA-512 allocates from the actual digest and packed outputs, for any
fixed-width preimage whose lowering has an output capacity frame. -/
theorem lowerBytes_sha512_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.sha512 value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operand
  exact lowerFixedByteHash_preservesOutputCapacityFrame "sha512" length 64 operand
    ⟨by decide, by decide, by decide⟩

/-- Lowering a fixed-byte literal allocates no SSA names, including the
zero-width literal consumed by the circuit output preflight. -/
theorem lowerBytes_literal_preservesOutputCapacityFrame {length : Nat} (values : List Nat) :
    PreservesOutputCapacityFrame (lowerBytes (Expr.bytesLiteral length values)) := by
  intro state
  simp [lowerBytes, StateT.run_pure]
  exact OutputCapacityFrame.refl state

theorem lowerBytes_literal32_preservesOutputCapacityFrame (values : List Nat) :
    PreservesOutputCapacityFrame (lowerBytes (Expr.bytes32Literal values)) := by
  intro state
  simp [lowerBytes, StateT.run_pure]
  exact OutputCapacityFrame.refl state

theorem lowerBytes_ref_preservesOutputCapacityFrame {length : Nat} (name : String) :
    PreservesOutputCapacityFrame (lowerBytes (Expr.ref name : Expr (.bytes length))) := by
  simp only [lowerBytes]
  have getFrame : PreservesOutputCapacityFrame
      (get : StateM LowerState LowerState) := OutputCapacityFrame.refl
  apply bind_preservesOutputCapacityFrame _ _ getFrame
  intro snapshot
  cases hit : snapshot.byteAliases.lookup name with
  | some operands =>
    simpa only [hit] using pure_preservesOutputCapacityFrame operands
  | none =>
    simpa only [hit] using rejectThenPure_preservesOutputCapacityFrame
      s!"unbound Bytes32 source symbol '{name}'" ({values := []} : ByteOperands)

/-- Byte selection packs both arms, then allocates or reuses one native select
result for each aligned chunk. -/
theorem lowerBytes_select_preservesOutputCapacityFrame {length : Nat}
    (condition : Expr .bool) (yes no : Expr (.bytes length))
    (conditionFrame : PreservesOutputCapacityFrame (lowerExpr condition))
    (yesFrame : PreservesOutputCapacityFrame (lowerBytes yes))
    (noFrame : PreservesOutputCapacityFrame (lowerBytes no)) :
    PreservesOutputCapacityFrame (lowerBytes (.select condition yes no)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ conditionFrame
  intro bit
  apply bind_preservesOutputCapacityFrame _ _ yesFrame
  intro yesBytes
  apply bind_preservesOutputCapacityFrame _ _
    (byteChunks_preservesOutputCapacityFrame length yesBytes)
  intro yesChunks
  apply bind_preservesOutputCapacityFrame _ _ noFrame
  intro noBytes
  apply bind_preservesOutputCapacityFrame _ _
    (byteChunks_preservesOutputCapacityFrame length noBytes)
  intro noChunks
  exact listMapM_preservesOutputCapacityFrame (yesChunks.zip noChunks)
    (fun pair => selectOperands bit pair.1 pair.2)
    (by
      intro pair
      exact selectOperands_preservesOutputCapacityFrame bit pair.1 pair.2)

theorem lowerBytes_persistentHash32_preservesOutputCapacityFrame (value : Expr (.bytes 32))
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerBytes (.persistentHash32 value)) := by
  simp only [lowerBytes]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operands
  apply bind_preservesOutputCapacityFrame _ _
    (alignedBytes32Value_preservesOutputCapacityFrame value operands.values)
  intro chunks
  obtain ⟨highByte, low31⟩ := chunks
  apply bind_preservesOutputCapacityFrame _ _
    (lowerPersistentHash_preservesOutputCapacityFrame "bytes32" bytes32Alignment [highByte, low31])
  intro result
  exact pure_preservesOutputCapacityFrame _

theorem lowerExpr_bytesField_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length)) (index : Nat)
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerExpr (.bytesField value index)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ valueFrame
  intro operand
  split
  · exact rejectThenPure_preservesOutputCapacityFrame "byte field chunk index is out of range" "0x00"
  · split
    · split
      · exact rejectThenPure_preservesOutputCapacityFrame "byte chunk count mismatch" "0x00"
      · exact pure_preservesOutputCapacityFrame _
    · split
      · exact rejectThenPure_preservesOutputCapacityFrame "byte leaf count mismatch" "0x00"
      · exact packBytes_preservesOutputCapacityFrame _

theorem lowerExpr_select_preservesOutputCapacityFrame {ty : Ty}
    (condition : Expr .bool) (yes no : Expr ty)
    (conditionFrame : PreservesOutputCapacityFrame (lowerExpr condition))
    (yesFrame : PreservesOutputCapacityFrame (lowerExpr yes))
    (noFrame : PreservesOutputCapacityFrame (lowerExpr no)) :
    PreservesOutputCapacityFrame (lowerExpr (.select condition yes no)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ conditionFrame
  intro bit
  apply bind_preservesOutputCapacityFrame _ _ yesFrame
  intro yesValue
  apply bind_preservesOutputCapacityFrame _ _ noFrame
  intro noValue
  exact selectOperands_preservesOutputCapacityFrame bit yesValue noValue

theorem lowerExpr_poseidon2_preservesOutputCapacityFrame (domain : Nat)
    (left right : Expr .native)
    (leftFrame : PreservesOutputCapacityFrame (lowerExpr left))
    (rightFrame : PreservesOutputCapacityFrame (lowerExpr right)) :
    PreservesOutputCapacityFrame (lowerExpr (.poseidon2 domain left right)) := by
  simp only [lowerExpr]
  apply bind_preservesOutputCapacityFrame _ _ leftFrame
  intro leftValue
  apply bind_preservesOutputCapacityFrame _ _ rightFrame
  intro rightValue
  apply cachedScalarOutput_preservesOutputCapacityFrame
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ⟨by decide, by decide, by decide⟩ _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem Internal.hashOperands_preservesOutputCapacityFrame
    (opcode : String) (operands : List String)
    (ordinary : opcode ≠ "encode" ∧ opcode ≠ "bytes_into_natives" ∧
      opcode ≠ "into_coordinates") :
    PreservesOutputCapacityFrame (do
      let key : ExpressionKey := (opcode, operands, none)
      if let some existing := (← get).expressions.lookup key then return existing
      let output ← fresh
      emit opcode [("inputs", toJson operands), ("output", toJson output)]
      modify fun state => {state with expressions := (key, output) :: state.expressions}
      pure output) := by
  apply cachedScalarOutput_preservesOutputCapacityFrame
  intro output
  apply instruction_scalarOutputDefinitions _ _ _ ordinary _
  all_goals
    simp [Native.stringField, instruction, Json.getObjVal?, Json.mkObj, Json.getStr?,
      Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_ofList_of_mem, Lean.ToJson.toJson]
    rfl

theorem Internal.rejectUnless_preservesOutputCapacityFrame
    (condition : Prop) [Decidable condition] (message : String) (next : LowerM α)
    (frame : PreservesOutputCapacityFrame next) :
    PreservesOutputCapacityFrame
      (if condition then next else do rejectLowering message; next) := by
  split
  · exact frame
  · exact bind_preservesOutputCapacityFrame _ _
      (emit_preservesOutputCapacityFrame "noctium_invalid_lowering" [("message", toJson message)])
      (fun _ => frame)

theorem Internal.persistentCommitFields_preservesOutputCapacityFrame
    (environment : Types.CompositeEnv) (type : Types.CompositeType) (opening : Expr (.bytes 32))
    (fields : List (String × Types.Layout)) (values : List (Sigma Expr))
    (openingFrame : PreservesOutputCapacityFrame (lowerBytes opening))
    (fieldFrame : PreservesOutputCapacityFrame (lowerFabHashFields fields values)) :
    PreservesOutputCapacityFrame (do
      let openingBytes ← lowerBytes opening
      let (openingHighByte, openingLow31) ← alignedBytes32Value opening openingBytes.values
      let payloadOperands ← lowerFabHashFields fields values
      let alignment := Json.arr (#[bytesAlignmentAtom 32] ++
        (fields.flatMap (fun field => fabHashAlignmentAtoms field.2)).toArray)
      let result ← lowerPersistentHash ("fab-commit:" ++ type.fingerprint environment) alignment
        ([openingHighByte, openingLow31] ++ payloadOperands)
      pure ({values := result, packed := true} : ByteOperands)) := by
  apply bind_preservesOutputCapacityFrame _ _ openingFrame
  intro openingBytes
  apply bind_preservesOutputCapacityFrame _ _
    (alignedBytes32Value_preservesOutputCapacityFrame opening openingBytes.values)
  rintro ⟨highByte, low31⟩
  apply bind_preservesOutputCapacityFrame _ _ fieldFrame
  intro payloadOperands
  apply bind_preservesOutputCapacityFrame _ _
    (lowerPersistentHash_preservesOutputCapacityFrame _ _ _)
  intro result
  exact pure_preservesOutputCapacityFrame _

theorem Internal.lowerExpr_bytesAt_fallback_preservesOutputCapacityFrame {length : Nat}
    (value : Expr (.bytes length)) (index : Nat)
    (notToBytes32 : ∀ (source : Ty) (inner : Expr source),
      length = 32 → value ≍ inner.toBytes32 → False)
    (notReverseBytes32 : ∀ (inner : Expr (.bytes 32)),
      length = 32 → value ≍ inner.reverseBytes32 → False)
    (valueFrame : PreservesOutputCapacityFrame (lowerBytes value)) :
    PreservesOutputCapacityFrame (lowerExpr (.bytesAt value index)) := by
  simp only [lowerExpr]
  exact bind_preservesOutputCapacityFrame _ _ valueFrame
    (lowerFixedByteAt_preservesOutputCapacityFrame length index)

end Noctium.Backend.Zkir
