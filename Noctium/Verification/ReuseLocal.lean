import Noctium.Verification.GenericStateExpressionChildren
import Noctium.Verification.ReuseWithin

/-! Local names and selects in the scope of a source expression, with reuse and
without. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow ReuseLowering ReuseCompiled

open Noctium.Backend.Zkir.Internal (lowerOpaqueBytes lowerOpaqueString lowerBytes
  lowerFabHashField lowerFabHashFields lowerBytes32VectorFields lowerNativeVectorFields
  rejectLowering fabHashAlignmentAtoms lowerPersistentHash lowerAlignedDigest selectOperands
  encodeForeign byteChunks alignedBytes32Value)

variable {layout : String → Json} {env : TypeEnv} {caps : Capabilities}
  {context : Pairs → LowerState → Prop} {start : LowerState → Prop}

/-- Read one name of two paired lists. -/
theorem twin_pick (firsts seconds : List String) (index : Nat) (message : String) :
    Twin layout Anywhere (Many firsts seconds)
      (match firsts[index]? with
        | some value => Pure.pure value
        | none => do
          rejectLowering message
          Pure.pure "0x00")
      (match seconds[index]? with
        | some value => Pure.pure value
        | none => do
          rejectLowering message
          Pure.pure "0x00") := by
  refine Twin.given (fun _ _ held => Each.length held) fun same => ?_
  by_cases inside : index < firsts.length
  · rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (same ▸ inside)]
    exact Twin.pure fun _ _ held => linked_zip held (firsts[index], seconds[index])
      (List.mem_iff_getElem.mpr ⟨index, by simp; omega, by simp⟩)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    twin

theorem linked_constant {pairs : Pairs} {first second : String}
    (linked : Linked pairs first second) :
    first.startsWith "0x" = second.startsWith "0x" := by
  rcases linked with ⟨rfl, _⟩ | ⟨_, _, rfl, rfl⟩
  · rfl
  · rw [fresh_not_constant, fresh_not_constant]

theorem twin_copyByteOperand (first second : String) :
    Twin layout Anywhere (One first second) (copyByteOperand first)
      (ReuseFree.copyByteOperand second) := by
  refine Twin.given (fun _ _ linked => linked_constant linked) fun same => ?_
  unfold copyByteOperand ReuseFree.copyByteOperand
  rw [same]
  split
  · exact Twin.pure fun _ _ held => held
  · exact twin_copy

theorem twin_copies (firsts seconds : List String) : Twin layout Anywhere (Many firsts seconds)
    (firsts.mapM copyByteOperand) (seconds.mapM ReuseFree.copyByteOperand) := by
  refine Twin.given (fun _ _ held => Each.length held) fun same => ?_
  have steps := Twin.mapPairs (layout := layout) (context := Many firsts seconds)
    (step := copyByteOperand) (other := ReuseFree.copyByteOperand) (firsts.zip seconds)
    fun pair member => (twin_copyByteOperand _ _).weaken fun _ _ held => linked_zip held pair member
  rwa [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at steps

/-- A field element read as 32 bytes: itself, then zeros. -/
theorem widened_linked {pairs : Pairs} {first second : String}
    (link : Linked pairs first second) :
    LinkedBytes pairs {values := first :: List.replicate 31 "0x00"}
      {values := second :: List.replicate 31 "0x00"} := by
  have zeros := Each.of_map (related := Linked pairs) (items := List.range 31)
    (first := fun _ => "0x00") (second := fun _ => "0x00")
    fun _ _ => .quiet _ (not_named Below.zero)
  simp only [List.map_const', List.length_range] at zeros
  exact ⟨rfl, .cons link zeros⟩

/-- After a rejection the state is rejected, whatever follows. -/
theorem Twin.rejected [Alike α] {message : String} {next rest : PUnit → StateM LowerState α}
    (tail : Twin layout (Here layout env) (fun _ state => Rejected state)
      (next ⟨⟩) (rest ⟨⟩)) :
    Twin layout (Here layout env) context (rejectLowering message >>= next)
      (rejectLowering message >>= rest) :=
  Twin.afterFact (fact := fun _ state => Rejected state) (by still)
    ((twin_reject message).anywhere.weaken fun _ _ _ => trivial)
    (fun state _ => rejects message state) (fun _ _ _ held grows => held.grows grows)
    fun _ _ => tail.weaken fun _ _ held => held.2.1

/-- A select chooses with a bit, because its condition is a Boolean. -/
theorem Twin.condition [Alike α] (fab : FabLayouts layout) {condition : Expr .bool}
    (valid : condition.validate caps env = .ok ()) {next rest : String → StateM LowerState α}
    (head : Twin layout (Here layout env) Nothing (lowerExpr condition)
      (ReuseFree.lowerExpr condition))
    (tail : ∀ value paired, Twin layout (Here layout env)
      (fun pairs state => Linked pairs value paired ∧ (Rejected state ∨
        BitText state.instructions.toList value) ∧ context pairs state) (next value)
          (rest paired)) :
    Twin layout (Here layout env) context (lowerExpr condition >>= next)
      (ReuseFree.lowerExpr condition >>= rest) :=
  Twin.afterFact (fact := fun value state => Rejected state ∨
      BitText state.instructions.toList value) (still_lowerExpr _) head.inner
    (fun _ here => narrow_bool fab condition valid here)
    (fun _ _ _ held grows => Bit.grows held grows) tail

theorem typed_expression (fab : FabLayouts layout) {ty : Ty} (value : Expr ty)
    (valid : value.validate caps env = .ok ()) {state : LowerState}
    (here : Here layout env state) :
    Typed ty ((lowerExpr value).run state).1 ((lowerExpr value).run state).2 := by
  refine ⟨fun maximum narrow same => ?_, fun same => ?_, fun width some_ fits same => ?_⟩
  · subst same
    exact narrow_unsigned fab value narrow valid here
  · subst same
    exact narrow_bool fab value valid here
  · subst same
    exact narrow_chunk fab value some_ fits rfl valid here

/-- Bind one local value. -/
theorem Twin.local [Alike α] (fab : FabLayouts layout) (name : String) {ty : Ty}
    (plain : ∀ length, ty ≠ .bytes length) {value : Expr ty}
    (valid : value.validate caps env = .ok ())
    (head : Twin layout (Here layout env) Nothing (lowerExpr value) (ReuseFree.lowerExpr value))
    {body other : StateM LowerState α}
    (inside : Twin layout (Here layout ((name, ty) :: env)) Nothing body other) :
    Twin layout (Here layout env) context
      (do
        let value ← lowerExpr value
        let state ← get
        modify fun current => {current with aliases := (name, value) :: state.aliases}
        let result ← body
        modify fun current => {current with aliases := state.aliases}
        Pure.pure result)
      (do
        let value ← ReuseFree.lowerExpr value
        let state ← get
        modify fun current => {current with aliases := (name, value) :: state.aliases}
        let result ← other
        modify fun current => {current with aliases := state.aliases}
        Pure.pure result) :=
  Twin.afterFact (fact := Typed ty) (still_lowerExpr _) head.inner
    (fun _ here => typed_expression fab value valid here) (fun _ _ _ held grows => held.grows grows)
    fun _ _ => (Twin.scope name plain inside).weaken fun _ _ held => ⟨held.1, held.2.1⟩

theorem Twin.localBytes [Alike α] (fab : FabLayouts layout) (name : String) {length : Nat}
    {value : Expr (.bytes length)} (valid : value.validate caps env = .ok ())
    (head : Twin layout (Here layout env) Nothing (lowerBytes value) (ReuseFree.lowerBytes value))
    {body other : StateM LowerState α}
    (inside : Twin layout (Here layout ((name, .bytes length) :: env)) Nothing body other) :
    Twin layout (Here layout env) context
      (do
        let value ← lowerBytes value
        let state ← get
        modify fun current => {current with byteAliases := (name, value) :: state.byteAliases}
        let result ← body
        modify fun current => {current with byteAliases := state.byteAliases}
        Pure.pure result)
      (do
        let value ← ReuseFree.lowerBytes value
        let state ← get
        modify fun current => {current with byteAliases := (name, value) :: state.byteAliases}
        let result ← other
        modify fun current => {current with byteAliases := state.byteAliases}
        Pure.pure result) :=
  Twin.afterFact (fact := fun value state => Holds state length value) (still_lowerBytes _)
    head.inner
    (fun _ here => narrow_bytes fab value valid here) (fun _ _ _ held grows => held.grows grows)
    fun _ _ => (Twin.byteScope name inside).weaken fun _ _ held => ⟨held.1, held.2.1⟩

/-- An opaque string or byte string is bound as one text that says nothing more. -/
theorem Twin.localOpaque [Alike α] (name : String) {ty : Ty}
    (plain : ty = .opaqueBytes ∨ ty = .opaqueString) {first second : StateM LowerState String}
    (still : Still first) (head : Twin layout (Here layout env) Nothing first second)
    {body other : StateM LowerState α}
    (inside : Twin layout (Here layout ((name, ty) :: env)) Nothing body other) :
    Twin layout (Here layout env) context
      (do
        let value ← first
        let state ← get
        modify fun current => {current with aliases := (name, value) :: state.aliases}
        let result ← body
        modify fun current => {current with aliases := state.aliases}
        Pure.pure result)
      (do
        let value ← second
        let state ← get
        modify fun current => {current with aliases := (name, value) :: state.aliases}
        let result ← other
        modify fun current => {current with aliases := state.aliases}
        Pure.pure result) :=
  Twin.after still head.inner fun _ _ =>
    (Twin.scope name (by rcases plain with rfl | rfl <;> simp) inside).weaken fun _ _ held =>
      ⟨held.1, by rcases plain with rfl | rfl <;> exact .silent (by simp)⟩

end Noctium.Verification.ReuseTwin
