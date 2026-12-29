import Noctium.Verification.ReuseDigests
import Noctium.Verification.ReuseNarrow

/-! Lowering steps inside the scope of a source expression. Both sides hold the
same source names, and the values behind them are paired. -/
namespace Noctium.Verification.ReuseTwin

open Lean Elab Tactic Meta Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow

open Noctium.Backend.Zkir.Internal (rejectLowering insertAlias insertByteAlias lowerOpaqueBytes lowerOpaqueString
  lowerBytes lowerFabHashField lowerFabHashFields lowerBytes32VectorFields lowerNativeVectorFields)

variable {layout : String → Json} {env : TypeEnv} {a a' : String}
  {context : Pairs → LowerState → Prop} {start : LowerState → Prop}

macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerExpr _)
macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerBytes _)
macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerOpaqueBytes _)
macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerOpaqueString _)
macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerFabHashFields _ _)
macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerFabHashField _ _)
macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerNativeVectorFields _)
macro_rules | `(tactic| still_known) => `(tactic| exact still_lowerBytes32VectorFields _)

/-- A step that keeps the scope keeps every fact about it. -/
theorem here_stays {operation : StateM LowerState α} (still : Still operation) (state : LowerState)
    (here : Here layout env state) (traced : Traced layout (operation.run state).2)
    (grows : Grows state (operation.run state).2) :
    Here layout env (operation.run state).2 := by
  obtain ⟨aliases, byteAliases⟩ := still state
  refine ⟨traced, ?_, ?_⟩
  · intro name ty found
    rw [aliases]
    exact (here.scope.values name ty found).grows grows
  · intro name length value typed found
    rw [byteAliases] at found
    exact (here.scope.bytes name length value typed found).grows grows

/-- The states match in another scope whose names are paired. -/
theorem Matched.scoped {pairs : Pairs} {one two : LowerState}
    (matched : Matched layout pairs one two) {aliases others : List (String × String)}
    {byteAliases byteOthers : List (String × ByteOperands)}
    (names : Each (fun one two => one.1 = two.1 ∧ Linked pairs one.2 two.2) aliases others)
    (bytes : Each (fun one two => one.1 = two.1 ∧ LinkedBytes pairs one.2 two.2)
      byteAliases byteOthers) :
    Matched layout pairs {one with aliases, byteAliases}
      {two with aliases := others, byteAliases := byteOthers} :=
  ⟨matched.left, matched.right, matched.single, matched.names, names, bytes, matched.sized,
    matched.behaves⟩

/-- A local value is in scope for its body on both sides. -/
theorem Twin.scope [Alike α] (name : String) {value paired : String} {ty : Ty}
    (plain : ∀ length, ty ≠ .bytes length) {body other : StateM LowerState α}
    (inside : Twin layout (Here layout ((name, ty) :: env)) Nothing body other) :
    Twin layout (Here layout env)
      (fun pairs state => Linked pairs value paired ∧ Typed ty value state)
      (do
        let state ← get
        modify fun current => {current with aliases := (name, value) :: state.aliases}
        let result ← body
        modify fun current => {current with aliases := state.aliases}
        Pure.pure result)
      (do
        let state ← get
        modify fun current => {current with aliases := (name, paired) :: state.aliases}
        let result ← other
        modify fun current => {current with aliases := state.aliases}
        Pure.pure result) := by
  intro one two pairs here traced matched holds
  obtain ⟨link, typed⟩ := holds pairs one (List.Subset.refl _) (.refl _)
  have entered := here.scalar name value plain (link.below matched).1 typed
  obtain ⟨more, subset, after, grows, still, result⟩ := inside
    {one with aliases := (name, value) :: one.aliases}
    {two with aliases := (name, paired) :: two.aliases} pairs entered entered.traced
    (matched.scoped (.cons ⟨rfl, link⟩ matched.aliases) matched.byteAliases)
    fun _ _ _ _ => trivial
  have into : Grows one {one with aliases := (name, value) :: one.aliases} :=
    ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩
  have left := rename after (aliases := one.aliases)
    (byteAliases := (body.run {one with aliases := (name, value) :: one.aliases}).2.byteAliases)
    (fun found text member => (traced.aliases found text member).mono grows.next) after.byteAliases
  exact ⟨more, subset, left.1, (into.trans grows).trans left.2,
    still.scoped (matched.aliases.mono fun _ _ held => ⟨held.1, held.2.mono subset⟩)
      still.byteAliases, result⟩

theorem Twin.byteScope [Alike α] (name : String) {length : Nat} {value paired : ByteOperands}
    {body other : StateM LowerState α}
    (inside : Twin layout (Here layout ((name, .bytes length) :: env)) Nothing body other) :
    Twin layout (Here layout env)
      (fun pairs state => LinkedBytes pairs value paired ∧ Holds state length value)
      (do
        let state ← get
        modify fun current => {current with byteAliases := (name, value) :: state.byteAliases}
        let result ← body
        modify fun current => {current with byteAliases := state.byteAliases}
        Pure.pure result)
      (do
        let state ← get
        modify fun current => {current with byteAliases := (name, paired) :: state.byteAliases}
        let result ← other
        modify fun current => {current with byteAliases := state.byteAliases}
        Pure.pure result) := by
  intro one two pairs here traced matched holds
  obtain ⟨link, leaves⟩ := holds pairs one (List.Subset.refl _) (.refl _)
  have entered := here.byteString name (length := length) (value := value)
    (fun text member => have ⟨_, _, held⟩ := link.2.partner member; (held.below matched).1) leaves
  obtain ⟨more, subset, after, grows, still, result⟩ := inside
    {one with byteAliases := (name, value) :: one.byteAliases}
    {two with byteAliases := (name, paired) :: two.byteAliases} pairs entered entered.traced
    (matched.scoped matched.aliases (.cons ⟨rfl, link⟩ matched.byteAliases))
    fun _ _ _ _ => trivial
  have into : Grows one {one with byteAliases := (name, value) :: one.byteAliases} :=
    ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩
  have left := rename after (byteAliases := one.byteAliases)
    (aliases := (body.run {one with byteAliases := (name, value) :: one.byteAliases}).2.aliases)
    after.aliases fun found bytes member text shown =>
      (traced.byteAliases found bytes member text shown).mono grows.next
  exact ⟨more, subset, left.1, (into.trans grows).trans left.2,
    still.scoped still.aliases
      (matched.byteAliases.mono fun _ _ held => ⟨held.1, held.2.mono subset⟩), result⟩

theorem lookup_linked {α : Type} {related : α → α → Prop} {firsts seconds : List (String × α)}
    (each : Each (fun one two => one.1 = two.1 ∧ related one.2 two.2) firsts seconds)
    (name : String) : (firsts.lookup name = none ∧ seconds.lookup name = none) ∨
      ∃ one two, firsts.lookup name = some one ∧ seconds.lookup name = some two ∧
        related one two := by
  induction each with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons first second _ _ head _ ih =>
    obtain ⟨key, value⟩ := first
    obtain ⟨other, paired⟩ := second
    obtain ⟨same, link⟩ := head
    cases same
    cases hit : name == key with
    | true => exact .inr ⟨value, paired, by simp [List.lookup, hit],
        by simp [List.lookup, hit], link⟩
    | false => simpa [List.lookup, hit] using ih

theorem twin_reference (name : String) : Twin layout start context
    (do
      let state ← get
      Pure.pure ((state.aliases.lookup name).getD ("%input_" ++ name)))
    (do
      let state ← get
      Pure.pure ((state.aliases.lookup name).getD ("%input_" ++ name))) := by
  intro one two pairs _ traced matched _
  refine ⟨pairs, List.Subset.refl _, traced, .refl _, matched, ?_⟩
  show Linked pairs ((one.aliases.lookup name).getD _) ((two.aliases.lookup name).getD _)
  rcases lookup_linked matched.aliases name with ⟨left, right⟩ | ⟨_, _, left, right, link⟩
  · rw [left, right]
    exact .quiet _ (not_named fun next => Below.source next name)
  · rw [left, right]
    exact link

theorem twin_typedReference (name message : String) : Twin layout start context
    (do
      let state ← get
      match state.aliases.lookup name with
      | some value => Pure.pure value
      | none => do
        rejectLowering message
        Pure.pure "0x00")
    (do
      let state ← get
      match state.aliases.lookup name with
      | some value => Pure.pure value
      | none => do
        rejectLowering message
        Pure.pure "0x00") := by
  intro one two pairs _ traced matched _
  have refused : Twin layout Anywhere (fun _ _ => True) (do
      rejectLowering message
      Pure.pure "0x00") (do
      rejectLowering message
      Pure.pure "0x00") := by twin
  rcases lookup_linked matched.aliases name with ⟨left, right⟩ | ⟨_, _, left, right, link⟩
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, left, right]
    exact refused one two pairs trivial traced matched fun _ _ _ _ => trivial
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, left, right]
    exact ⟨pairs, List.Subset.refl _, traced, .refl _, matched, link⟩

theorem twin_byteReference (name message : String) : Twin layout start context
    (do
      let state ← get
      match state.byteAliases.lookup name with
      | some value => Pure.pure value
      | none => do
        rejectLowering message
        Pure.pure {values := []})
    (do
      let state ← get
      match state.byteAliases.lookup name with
      | some value => Pure.pure value
      | none => do
        rejectLowering message
        Pure.pure {values := []}) := by
  intro one two pairs _ traced matched _
  have refused : Twin layout Anywhere (fun _ _ => True) (do
      rejectLowering message
      Pure.pure ({values := []} : ByteOperands)) (do
      rejectLowering message
      Pure.pure {values := []}) := by twin
  rcases lookup_linked matched.byteAliases name with ⟨left, right⟩ | ⟨_, _, left, right, link⟩
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, left, right]
    exact refused one two pairs trivial traced matched fun _ _ _ _ => trivial
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, left, right]
    exact ⟨pairs, List.Subset.refl _, traced, .refl _, matched, link⟩

/-- An expression below this one, already compared. -/
theorem Twin.inner [Alike α] {first second : StateM LowerState α}
    (twin : Twin layout start Nothing first second) : Twin layout start context first second :=
  twin.weaken fun _ _ _ => trivial

/-- Run two steps in turn in the scope of a source expression. -/
theorem Twin.after [Alike α] [Alike β] {first other : StateM LowerState α}
    {next rest : α → StateM LowerState β} (still : Still first)
    (head : Twin layout (Here layout env) context first other)
    (tail : ∀ value paired, Twin layout (Here layout env)
      (fun pairs state => alike pairs value paired ∧ context pairs state) (next value)
        (rest paired)) :
    Twin layout (Here layout env) context (first >>= next) (other >>= rest) :=
  head.bindIn (here_stays still) tail

/-- `Twin.after`, with a fact about the first result. -/
theorem Twin.afterFact [Alike α] [Alike β] {first other : StateM LowerState α}
    {next rest : α → StateM LowerState β} {fact : α → LowerState → Prop} (still : Still first)
    (head : Twin layout (Here layout env) context first other)
    (learnt : ∀ state, Here layout env state → fact (first.run state).1 (first.run state).2)
    (keeps : ∀ value before after, fact value before → Grows before after → fact value after)
    (tail : ∀ value paired, Twin layout (Here layout env)
      (fun pairs state => alike pairs value paired ∧ fact value state ∧ context pairs state)
        (next value) (rest paired)) :
    Twin layout (Here layout env) context (first >>= next) (other >>= rest) :=
  head.bindFact (here_stays still) learnt keeps tail

/-- One step of two expression lowerings. -/
elab "twin_inner_step" : tactic => withMainContext do
  let some operation := shared? (← instantiateMVars (← getMainTarget)) | throwError "not a twin"
  if operation.getAppFn.constName? == some ``Bind.bind then
    evalTactic (← `(tactic| refine Twin.after (by still) ?_ fun _ _ => ?_))
  else
    evalTactic (← `(tactic| first
      | (with_reducible refine Twin.inner ?_
         with_reducible apply_assumption
         all_goals assumption)
      | twin_step))

macro "twin_inner" : tactic => `(tactic| repeat' (first | twin_inner_step | fail))

end Noctium.Verification.ReuseTwin
