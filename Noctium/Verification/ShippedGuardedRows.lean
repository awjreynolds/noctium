import Noctium.Verification.GuardedImpactTranscript
import Noctium.Verification.ScalarLedgerWitnessBody

/-! Witness construction for lowerings that contain guarded transcript rows.
The strict decoder gives no meaning to a guarded `public_input` or `impact`
row. The lowering never reads the rows that it has already emitted, so every
construction for the strict fragment also works on a state that keeps only its
ordinary rows. -/

namespace Noctium.Verification.ShippedGuardedRows

open Lean Backend NativeRelation NativeRelationJson ScalarLowering ScalarNormalization
open ScalarWitnessConstruction

/-- An action appends rows and never inspects the ones already emitted. -/
def Blind (action : StateM Zkir.LowerState α) : Prop :=
  ∀ state (kept : Array Json), ∃ added : Array Json,
    (action.run state).2.instructions = state.instructions ++ added ∧
    action.run {state with instructions := kept} =
      ((action.run state).1, {(action.run state).2 with instructions := kept ++ added})

theorem Blind.of_pure (value : α) : Blind (pure value) := by
  intro state kept
  refine ⟨#[], ?_, ?_⟩
  · change state.instructions = _
    simp
  · change (value, {state with instructions := kept}) =
      (value, {state with instructions := kept ++ #[]})
    simp

theorem Blind.bind {first : StateM Zkir.LowerState α} {next : α → StateM Zkir.LowerState β}
    (firstBlind : Blind first) (nextBlind : ∀ value, Blind (next value)) :
    Blind (first >>= next) := by
  intro state kept
  obtain ⟨added, rows, run⟩ := firstBlind state kept
  obtain ⟨more, moreRows, moreRun⟩ :=
    nextBlind (first.run state).1 (first.run state).2 (kept ++ added)
  refine ⟨added ++ more, ?_, ?_⟩
  · change ((next (first.run state).1).run (first.run state).2).2.instructions = _
    rw [moreRows, rows, Array.append_assoc]
  · change (next (first.run {state with instructions := kept}).1).run
      (first.run {state with instructions := kept}).2 = _
    rw [run, ← Array.append_assoc]
    exact moreRun

theorem Blind.emit (op : String) (fields : List (String × Json)) :
    Blind (Zkir.emit op fields) := by
  intro state kept
  refine ⟨#[Zkir.instruction op fields], ?_, ?_⟩
  · change state.instructions.push _ = _
    simp
  · change ((), {state with instructions := kept.push _}) =
      ((), {state with instructions := kept ++ #[_]})
    simp

/-- Reading any part of the state other than its rows is blind. -/
theorem Blind.inspect {next : Zkir.LowerState → StateM Zkir.LowerState β}
    (rowsUnused : ∀ state kept, next {state with instructions := kept} = next state)
    (nextBlind : ∀ state, Blind (next state)) : Blind (MonadState.get >>= next) := by
  intro state kept
  obtain ⟨added, rows, run⟩ := nextBlind state state kept
  refine ⟨added, rows, ?_⟩
  change (next {state with instructions := kept}).run {state with instructions := kept} = _
  rw [rowsUnused]
  exact run

theorem Blind.modify (update : Zkir.LowerState → Zkir.LowerState)
    (rowsKept : ∀ state, (update state).instructions = state.instructions)
    (rowsUnused : ∀ state kept,
      update {state with instructions := kept} = {update state with instructions := kept}) :
    Blind (_root_.modify update : StateM Zkir.LowerState Unit) := by
  intro state kept
  refine ⟨#[], ?_, ?_⟩
  · change (update state).instructions = _
    simpa using rowsKept state
  · change ((), update {state with instructions := kept}) =
      ((), {update state with instructions := kept ++ #[]})
    rw [rowsUnused, Array.append_empty]

theorem Blind.fresh : Blind Zkir.fresh := by
  intro state kept
  refine ⟨#[], ?_, ?_⟩
  · change state.instructions = _
    simp
  · change (_, {state with next := state.next + 1, instructions := kept}) =
      (_, {state with next := state.next + 1, instructions := kept ++ #[]})
    simp
    rfl

theorem Blind.forIn {items : List α} {body : α → β → StateM Zkir.LowerState (ForInStep β)}
    (each : ∀ item ∈ items, ∀ value, Blind (body item value)) (initial : β) :
    Blind (ForIn.forIn items initial body) := by
  induction items generalizing initial with
  | nil => exact .of_pure initial
  | cons first rest ih =>
    rw [List.forIn_cons]
    refine (each first List.mem_cons_self initial).bind fun step => ?_
    cases step with
    | done value => exact .of_pure value
    | yield value => exact ih (fun item inside => each item (List.mem_cons_of_mem _ inside)) value

private theorem Blind.cached (key : Zkir.ExpressionKey)
    {create : StateM Zkir.LowerState String} (created : Blind create) :
    Blind (do
      if let some existing := (← get).expressions.lookup key then return existing
      create) := by
  apply Blind.inspect
  · intro state kept
    rfl
  · intro state
    cases state.expressions.lookup key with
    | some existing => exact .of_pure existing
    | none => exact created

private theorem Blind.produce (key : Zkir.ExpressionKey) (op : String)
    (fields : String → List (String × Json)) :
    Blind (do
      let output ← Zkir.fresh
      Zkir.emit op (fields output)
      _root_.modify fun state => {state with expressions := (key, output) :: state.expressions}
      return output) :=
  .bind .fresh fun _ => .bind (.emit _ _) fun _ =>
    .bind (.modify _ (fun _ => rfl) fun _ _ => rfl) fun _ => .of_pure _

theorem Blind.binary (op a b : String) : Blind (Zkir.binary op a b) :=
  .cached _ (.produce _ op fun output =>
    [("a", toJson a), ("b", toJson b), ("output", toJson output)])

theorem Blind.unary (op a field : String) : Blind (Zkir.unary op a field) :=
  .cached _ (.produce _ op fun output => [(field, toJson a), ("output", toJson output)])

theorem Blind.nativeAdd (leftIsZero rightIsZero : Bool) (left right : String) :
    Blind (Zkir.nativeAdd leftIsZero rightIsZero left right) := by
  unfold Zkir.nativeAdd
  split
  · exact .of_pure _
  · split
    · exact .of_pure _
    · exact .binary _ _ _

theorem Blind.constrainUnsigned (maximum : Nat) (value : String) :
    Blind (Zkir.constrainUnsigned maximum value) := by
  unfold Zkir.constrainUnsigned
  split
  · exact .emit _ _
  · refine .bind (.emit _ _) fun _ => ?_
    split
    · exact .of_pure _
    · exact .bind .fresh fun _ => .bind (.emit _ _) fun _ => .emit _ _

theorem Blind.constrainType {ty : Ty} (scalarType : ScalarType ty) (value : String) :
    Blind (Zkir.constrainType ty value) := by
  cases scalarType with
  | native => exact .of_pure _
  | bool => exact .emit _ _
  | uint maximum => exact .constrainUnsigned maximum value

private theorem Blind.select (bit yes no : String) : Blind (do
    if yes == no then return yes
    let key : Zkir.ExpressionKey := ("cond_select", [bit, yes, no], none)
    if let some existing := (← get).expressions.lookup key then return existing
    let output ← Zkir.fresh
    Zkir.emit "cond_select" [("bit", toJson bit), ("a", toJson yes),
      ("b", toJson no), ("output", toJson output)]
    _root_.modify fun state => {state with expressions := (key, output) :: state.expressions}
    return output) := by
  split
  · exact .of_pure _
  · exact .cached _ (.produce _ "cond_select" fun output =>
      [("bit", toJson bit), ("a", toJson yes), ("b", toJson no), ("output", toJson output)])

/-- Lowering an admitted scalar expression is blind. -/
theorem Blind.lowerExpr {expression : Expr ty} (admitted : ScalarExpression expression) :
    Blind (Zkir.lowerExpr expression) := by
  induction admitted with
  | native | bool | uint =>
    simp only [Zkir.lowerExpr]
    exact .of_pure _
  | ref name scalarType =>
    cases scalarType <;> simp only [Zkir.lowerExpr] <;>
      exact .inspect (fun _ _ => rfl) fun _ => .of_pure _
  | add _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun _ => .bind right fun _ => .nativeAdd _ _ _ _
  | mul _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun _ => .bind right fun _ => .binary _ _ _
  | sub _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun _ => .bind right fun _ => .bind (.unary _ _ _) fun _ => .binary _ _ _
  | uadd _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun _ => .bind right fun _ => .bind (.nativeAdd _ _ _ _) fun _ =>
      .bind (.constrainUnsigned _ _) fun _ => .of_pure _
  | usub _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun _ => .bind right fun _ => .bind (.unary _ _ _) fun _ =>
      .bind (.binary _ _ _) fun _ => .bind (.constrainUnsigned _ _) fun _ => .of_pure _
  | umul _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun _ => .bind right fun _ => .bind (.binary _ _ _) fun _ =>
      .bind (.constrainUnsigned _ _) fun _ => .of_pure _
  | ult _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun _ => .bind right fun _ => .bind .fresh fun _ =>
      .bind (.emit _ _) fun _ => .of_pure _
  | cast value sourceType targetType _ value =>
    cases targetType <;> simp only [Zkir.lowerExpr]
    · exact .bind value fun _ => .of_pure _
    · exact .bind value fun _ => .bind (.binary _ _ _) fun _ => .unary _ _ _
    · exact .bind value fun _ => .bind (.constrainUnsigned _ _) fun _ => .of_pure _
  | letE name value body sourceScalar _ _ value body =>
    cases sourceScalar <;> simp only [Zkir.lowerExpr] <;>
      exact .bind value fun _ => .inspect (fun _ _ => rfl) fun _ =>
        .bind (.modify _ (fun _ => rfl) fun _ _ => rfl) fun _ => .bind body fun _ =>
          .bind (.modify _ (fun _ => rfl) fun _ _ => rfl) fun _ => .of_pure _
  | assertE _ _ _ _ condition body =>
    simp only [Zkir.lowerExpr]
    exact .bind condition fun _ => .bind (.emit _ _) fun _ => body
  | copyValue _ _ value =>
    simp only [Zkir.lowerExpr]
    exact .bind value fun _ => .unary _ _ _
  | disclose _ _ _ value =>
    simp only [Zkir.lowerExpr]
    exact value
  | eq _ _ scalarType _ _ left right =>
    cases scalarType <;> simp only [Zkir.lowerExpr] <;>
      exact .bind left fun _ => .bind right fun _ => .binary _ _ _
  | select _ _ _ _ _ _ _ condition yes no =>
    simp only [Zkir.lowerExpr]
    exact .bind condition fun _ => .bind yes fun _ => .bind no fun _ => .select _ _ _
  | poseidon2 domain _ _ _ _ left right =>
    simp only [Zkir.lowerExpr]
    exact .bind left fun a => .bind right fun b => .cached _
      (.produce _ "transient_hash" fun output =>
        [("inputs", toJson [Zkir.fieldImmediate domain, a, b]), ("output", toJson output)])

/-- A row that only transcript preprocessing observes. -/
def TranscriptRow (raw : Json) : Prop :=
  (∃ guard ty output : Json, raw = Zkir.instruction "public_input"
    [("guard", guard), ("type", ty), ("output", output)]) ∨
  ∃ guard inputs : Json, raw = Zkir.instruction "impact" [("guard", guard), ("inputs", inputs)]

/-- The strict meaning of a lowering state after its transcript rows are left
out. -/
def OrdinaryMeaning (hash : Hash) (witness : NativeRelation.Assignment)
    (state : Zkir.LowerState) : Prop :=
  ∃ kept : Array Json, (∀ raw ∈ state.instructions, raw ∈ kept ∨ TranscriptRow raw) ∧
    LowerStateMeaning hash witness {state with instructions := kept}

/-- What every lowering stage after the output aliases keeps true. -/
structure Invariant (hash : Hash) (inputs : NativeRelation.Assignment)
    (normalAliases : Native.AliasEnvironment) (values : EvalEnv)
    (witness : NativeRelation.Assignment) (state : Zkir.LowerState) : Prop where
  meaning : OrdinaryMeaning hash witness state
  frame : InputFrame inputs witness
  aliases : LowerAliasAgreement hash inputs witness normalAliases state.aliases values

/-- A stage that extends every witness of its start state to its end state. -/
structure Continues (hash : Hash) (inputs : NativeRelation.Assignment)
    (normalAliases : Native.AliasEnvironment) (values : EvalEnv)
    (action : StateM Zkir.LowerState α) : Prop where
  capacity : Zkir.PreservesOutputCapacityFrame action
  step : ∀ witness state, Invariant hash inputs normalAliases values witness state →
    (action.run state).2.next ≤ Native.maxInstructions * Native.maxVectorLength →
    ∃ after, Invariant hash inputs normalAliases values after (action.run state).2

section Stages

variable {hash : Hash} {inputs : NativeRelation.Assignment}
  {normalAliases : Native.AliasEnvironment} {values : EvalEnv}

theorem Continues.of_pure (value : α) :
    Continues hash inputs normalAliases values (pure value) :=
  ⟨Zkir.pure_preservesOutputCapacityFrame value, fun witness _ holds _ => ⟨witness, holds⟩⟩

theorem Continues.bind {first : StateM Zkir.LowerState α}
    {next : α → StateM Zkir.LowerState β}
    (head : Continues hash inputs normalAliases values first)
    (tail : ∀ value, Continues hash inputs normalAliases values (next value)) :
    Continues hash inputs normalAliases values (first >>= next) := by
  refine ⟨Zkir.bind_preservesOutputCapacityFrame _ _ head.capacity fun value =>
    (tail value).capacity, ?_⟩
  intro witness state holds budget
  have budget : ((next (first.run state).1).run (first.run state).2).2.next ≤
      Native.maxInstructions * Native.maxVectorLength := budget
  obtain ⟨middle, holds⟩ := head.step witness state holds
    (Nat.le_trans ((tail _).capacity _).next budget)
  exact (tail _).step middle _ holds budget

theorem Continues.forIn {items : List α}
    {body : α → β → StateM Zkir.LowerState (ForInStep β)}
    (each : ∀ item ∈ items, ∀ value,
      Continues hash inputs normalAliases values (body item value)) (initial : β) :
    Continues hash inputs normalAliases values (ForIn.forIn items initial body) := by
  induction items generalizing initial with
  | nil => exact .of_pure initial
  | cons first rest ih =>
    rw [List.forIn_cons]
    refine (each first List.mem_cons_self initial).bind fun step => ?_
    cases step with
    | done value => exact .of_pure value
    | yield value => exact ih (fun item inside => each item (List.mem_cons_of_mem _ inside)) value

theorem Continues.mapM {items : List α} {body : α → StateM Zkir.LowerState β}
    (each : ∀ item ∈ items, Continues hash inputs normalAliases values (body item)) :
    Continues hash inputs normalAliases values (items.mapM body) := by
  induction items with
  | nil => exact .of_pure []
  | cons first rest ih =>
    rw [List.mapM_cons]
    exact (each first List.mem_cons_self).bind fun _ =>
      (ih fun item inside => each item (List.mem_cons_of_mem _ inside)).bind fun _ => .of_pure _

/-- A transcript row adds no ordinary constraint. -/
theorem Continues.transcript {op : String} {fields : List (String × Json)}
    (transcript : TranscriptRow (Zkir.instruction op fields)) :
    Continues hash inputs normalAliases values (Zkir.emit op fields) := by
  refine ⟨Zkir.emit_preservesOutputCapacityFrame _ _, ?_⟩
  rintro witness state ⟨⟨kept, covered, meaning⟩, frame, aliases⟩ _
  refine ⟨witness, ⟨kept, ?_, meaning⟩, frame, aliases⟩
  intro raw inside
  rcases Array.mem_push.mp inside with old | rfl
  · exact covered raw old
  · exact .inr transcript

/-- A construction for the strict fragment also continues a lowering that has
already emitted transcript rows. -/
theorem Continues.of_strict {action : StateM Zkir.LowerState α} (blind : Blind action)
    (capacity : Zkir.PreservesOutputCapacityFrame action)
    (complete : ∀ witness state, LowerStateMeaning hash witness state →
      InputFrame inputs witness →
      LowerAliasAgreement hash inputs witness normalAliases state.aliases values →
      (action.run state).2.next ≤ Native.maxInstructions * Native.maxVectorLength →
      Nonempty (PrefixExtension hash witness state (action.run state).2)) :
    Continues hash inputs normalAliases values action := by
  refine ⟨capacity, ?_⟩
  rintro witness state ⟨⟨kept, covered, meaning⟩, frame, aliases⟩ budget
  obtain ⟨added, rows, run⟩ := blind state kept
  have extension := complete witness {state with instructions := kept} meaning frame aliases
    (by rw [run]; exact budget)
  rw [run] at extension
  obtain ⟨extended⟩ := extension
  have sameAliases : (action.run state).2.aliases = state.aliases := extended.aliases
  refine ⟨extended.witness, ⟨kept ++ added, ?_, extended.meaning⟩, ?_, ?_⟩
  · intro raw inside
    rw [rows] at inside
    rcases Array.mem_append.mp inside with old | new
    · exact (covered raw old).imp_left (Array.mem_append_left _)
    · exact .inl (Array.mem_append_right _ new)
  · exact fun name => (extended.frame _ (.inl ⟨name, rfl⟩)).trans (frame name)
  · rw [sameAliases]
    exact LowerAliasAgreement.of_frame hash inputs witness extended.witness state.next
      normalAliases state.aliases values aliases meaning.aliases extended.frame

theorem Continues.lowerExpr {ctx : EvalContext} {types : TypeEnv}
    (implementation : HashAgreement ctx hash)
    (sourceAliases : AliasAgreement hash inputs normalAliases values)
    {expression : Expr ty} (admitted : ScalarExpression expression)
    (valid : expression.validate Capabilities.crypto types = .ok ())
    (evaluated : ∃ value, expression.eval ctx values = .ok value) :
    Continues hash inputs normalAliases values (Zkir.lowerExpr expression) := by
  obtain ⟨value, evaluated⟩ := evaluated
  refine .of_strict (.lowerExpr admitted) (Zkir.lowerExpr_preservesOutputCapacityFrame _) ?_
  intro witness state meaning _ aliases budget
  obtain ⟨result⟩ := ScalarExpressionLowering.lowerExpr_complete expression admitted ctx hash
    implementation inputs witness state normalAliases values types value valid evaluated
    sourceAliases aliases meaning budget
  rw [result.run]
  exact ⟨⟨result.finalWitness, result.stateMeaning, result.aliasesPreserved, result.frame⟩⟩

theorem Blind.lowerConstraints {conditions : List (Expr .bool)}
    (admitted : ∀ condition ∈ conditions, ScalarExpression condition) :
    Blind (Zkir.lowerConstraints conditions) :=
  .forIn (fun condition inside _ => .bind (.lowerExpr (admitted condition inside)) fun _ =>
    .bind (.emit _ _) fun _ => .of_pure _) ()

theorem Continues.lowerConstraints {ctx : EvalContext} {types : TypeEnv}
    (implementation : HashAgreement ctx hash)
    (sourceAliases : AliasAgreement hash inputs normalAliases values)
    {conditions : List (Expr .bool)}
    (admitted : ∀ condition ∈ conditions, ScalarExpression condition)
    (valid : ∀ condition ∈ conditions,
      condition.validate Capabilities.crypto types = .ok ())
    (holds : ∀ condition ∈ conditions, condition.eval ctx values = .ok true) :
    Continues hash inputs normalAliases values (Zkir.lowerConstraints conditions) := by
  refine .of_strict (.lowerConstraints admitted)
    (Zkir.lowerConstraints_preservesOutputCapacityFrame _ fun _ _ =>
      Zkir.lowerExpr_preservesOutputCapacityFrame _) ?_
  intro witness state meaning _ aliases budget
  obtain ⟨extension, _⟩ := completes_plan_guards ctx hash implementation inputs witness state
    normalAliases values types {guards := conditions} sourceAliases aliases meaning admitted
    valid holds budget
  exact ⟨extension⟩

/-- One ledger read, with or without a guard: an optional guard expression, a
transcript row, the range constraint of its type, and the constraint that an
inactive read holds its default. -/
private theorem lowerLedgerRead_shape (descriptor : Impact.Read)
    (plain : descriptor.components = []) (scalarType : ScalarType descriptor.ty) :
    Zkir.lowerLedgerRead descriptor = (do
      let activity ← (match descriptor.guard with
        | none => pure none
        | some guard => do pure (some (← Zkir.lowerExpr guard)) :
          StateM Zkir.LowerState (Option String))
      Zkir.emit "public_input" [("guard", (activity.map toJson).getD Json.null),
        ("type", toJson ("Scalar<BLS12-381>" : String)),
        ("output", toJson ("%input_" ++ descriptor.name))]
      Zkir.constrainType descriptor.ty ("%input_" ++ descriptor.name)
      Zkir.lowerConstraints descriptor.inactiveDefaultConstraints) := by
  obtain ⟨name, ty, components, schema, guard⟩ := descriptor
  change components = [] at plain
  subst plain
  cases guard <;> cases scalarType <;> rfl

theorem Continues.lowerLedgerRead {ctx : EvalContext} {types : TypeEnv}
    (implementation : HashAgreement ctx hash)
    (sourceAliases : AliasAgreement hash inputs normalAliases values)
    {descriptor : Impact.Read} (components : descriptor.components = [])
    (scalarType : ScalarType descriptor.ty) {value : descriptor.ty.Denote}
    (canonical : Canonical descriptor.ty value)
    (binding : inputs ("%input_" ++ descriptor.name) = scalar (number scalarType value))
    (identifier : validIdentifier ("%input_" ++ descriptor.name) = true)
    (guards : ∀ guard, descriptor.guard = some guard → ScalarExpression guard ∧
      guard.validate Capabilities.crypto types = .ok () ∧
      ∃ active, guard.eval ctx values = .ok active)
    (defaults : ∀ condition ∈ descriptor.inactiveDefaultConstraints,
      ScalarExpression condition ∧ condition.validate Capabilities.crypto types = .ok () ∧
        condition.eval ctx values = .ok true) :
    Continues hash inputs normalAliases values (Zkir.lowerLedgerRead descriptor) := by
  rw [lowerLedgerRead_shape descriptor components scalarType]
  refine .bind ?_ fun activity =>
    .bind (.transcript (.inl ⟨_, _, _, rfl⟩)) fun _ => .bind ?_ fun _ =>
    .lowerConstraints implementation sourceAliases (fun _ inside => (defaults _ inside).1)
      (fun _ inside => (defaults _ inside).2.1) fun _ inside => (defaults _ inside).2.2
  · cases selected : descriptor.guard with
    | none => exact .of_pure _
    | some guard =>
      obtain ⟨admitted, valid, evaluated⟩ := guards guard selected
      exact .bind (.lowerExpr implementation sourceAliases admitted valid evaluated) fun _ =>
        .of_pure _
  · refine .of_strict (.constrainType scalarType _)
      (Zkir.constrainType_preservesOutputCapacityFrame _ _) ?_
    intro witness state meaning frame _ budget
    exact completes_scalar_constraint hash inputs descriptor.name value scalarType canonical
      binding identifier (aliasRequirement := fun _ => True) witness state meaning frame trivial
      budget

/-- The operation stage evaluates every field and guard of the plan, but its
rows are all transcript rows. -/
theorem Continues.lowerLedgerOperations {ctx : EvalContext} {types : TypeEnv}
    (implementation : HashAgreement ctx hash)
    (sourceAliases : AliasAgreement hash inputs normalAliases values) {plan : Impact.Plan}
    (aligned : plan.Aligned) (checked : plan.checkOperands = .ok ())
    (fields : ∀ operation ∈ plan.operations, ∀ group ∈ operation.fieldGroups, ∀ field ∈ group,
      ScalarExpression field ∧ field.validate Capabilities.crypto types = .ok () ∧
        ∃ value, field.eval ctx values = .ok value)
    (guards : ∀ guard, some guard ∈ plan.activityGuards → ScalarExpression guard ∧
      guard.validate Capabilities.crypto types = .ok () ∧
      ∃ active, guard.eval ctx values = .ok active) :
    Continues hash inputs normalAliases values (Zkir.lowerLedgerOperations plan) := by
  rw [Zkir.lowerLedgerOperations, ite_eq_left aligned, checked]
  refine .forIn (fun item listed _ => .bind (.forIn (fun group inside _ => ?_) ()) fun _ =>
    .of_pure _) ()
  refine .bind (.mapM fun field present => ?_) fun operands =>
    .bind (.bind ?_ fun _ => .transcript (.inr ⟨_, _, rfl⟩)) fun _ => .of_pure _
  · obtain ⟨admitted, valid, evaluated⟩ :=
      fields item.1 (List.fst_mem_of_mem_zipIdx listed) group inside field present
    exact .lowerExpr implementation sourceAliases admitted valid evaluated
  · cases selected : (plan.activityGuards[item.2]?).getD none with
    | none =>
      exact .lowerExpr (types := []) implementation sourceAliases (.bool true)
        (by simp [Expr.validate]) ⟨true, by simp [Expr.eval]⟩
    | some guard =>
      have listed : some guard ∈ plan.activityGuards := by
        cases indexed : plan.activityGuards[item.2]? with
        | none => simp [indexed] at selected
        | some found =>
          simp only [indexed, Option.getD_some] at selected
          exact selected ▸ List.mem_of_getElem? indexed
      obtain ⟨admitted, valid, evaluated⟩ := guards guard listed
      exact .lowerExpr implementation sourceAliases admitted valid evaluated

private theorem Blind.returnFields {outputs : List Output}
    (admitted : ∀ item ∈ outputs, ∃ _ : ScalarType item.ty, ScalarExpression item.value) :
    Blind (Zkir.lowerReturnFields outputs) := by
  refine .forIn (fun item inside values => ?_) []
  obtain ⟨name, ty, value, span⟩ := item
  obtain ⟨scalarType, scalar⟩ := admitted _ inside
  have project (field : Expr .native) (scalar : ScalarExpression field) :
      Blind (do
        let values ← ForIn.forIn [field] values fun field accumulator => do
          let value ← Zkir.lowerExpr field
          pure (ForInStep.yield (accumulator ++ [value]))
        pure (ForInStep.yield values)) :=
    .bind (.forIn (fun found inside _ => .bind
      (.lowerExpr (List.mem_singleton.mp inside ▸ scalar)) fun _ => .of_pure _) _)
      fun _ => .of_pure _
  cases scalarType with
  | native => exact .bind (.of_pure ()) fun _ => project value scalar
  | bool => exact .bind (.of_pure ()) fun _ => project _ (.cast value .bool .native scalar)
  | uint maximum =>
    exact .bind (.of_pure ()) fun _ => project _ (.cast value (.uint maximum) .native scalar)

theorem Continues.returns {ctx : EvalContext} {types : TypeEnv}
    (implementation : HashAgreement ctx hash)
    (sourceAliases : AliasAgreement hash inputs normalAliases values) {ep : Entrypoint}
    (capacity : Zkir.PreservesOutputCapacityFrame (do
      let returned ← Zkir.lowerReturnFields ep.returns
      Zkir.emit "output" [("vals", toJson returned)]))
    (admitted : ∀ item ∈ ep.returns, ∃ _ : ScalarType item.ty, ScalarExpression item.value)
    (valid : ∀ item ∈ ep.returns,
      item.value.validate Capabilities.crypto types = .ok ())
    (evaluated : ∃ result, ep.returns.mapM (evalOutput ctx values) = .ok result) :
    Continues hash inputs normalAliases values (do
      let returned ← Zkir.lowerReturnFields ep.returns
      Zkir.emit "output" [("vals", toJson returned)]) := by
  refine .of_strict (.bind (.returnFields admitted) fun _ => .emit _ _) capacity ?_
  intro witness state meaning _ aliases budget
  exact completes_entrypoint_returns ctx hash implementation ep values inputs types normalAliases
    admitted valid evaluated witness state meaning sourceAliases aliases budget

end Stages

private theorem mapM_member {α β : Type} {evaluate : α → Except String β}
    {items : List α} {results : List β} (accepted : items.mapM evaluate = .ok results) :
    ∀ item ∈ items, ∃ result ∈ results, evaluate item = .ok result := by
  induction items generalizing results with
  | nil => simp
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    cases head : evaluate first with
    | error message => simp [head, Bind.bind, Except.bind] at accepted
    | ok value =>
      cases tail : rest.mapM evaluate with
      | error message => simp [head, tail, Bind.bind, Except.bind] at accepted
      | ok later =>
        have shape : results = value :: later := by
          simpa [head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] using accepted.symm
        subst results
        intro item inside
        rcases List.mem_cons.mp inside with rfl | inside
        · exact ⟨value, List.mem_cons_self, head⟩
        · obtain ⟨result, listed, same⟩ := ih tail item inside
          exact ⟨result, List.mem_cons_of_mem _ listed, same⟩

/-- A witness of the ordinary rows satisfies every decoded row that is not a
transcript row. -/
theorem OrdinaryMeaning.ordinaryHolds {hash : Hash} {witness : NativeRelation.Assignment}
    {state : Zkir.LowerState} (meaning : OrdinaryMeaning hash witness state)
    {raw : Json} (inside : raw ∈ state.instructions) {row : GuardedScalarRows.Row}
    (decoded : GuardedScalarRows.decodeRow raw = .ok row) :
    GuardedImpactTranscript.ordinaryHolds hash witness row := by
  cases row with
  | publicInput | impact => trivial
  | strict instruction =>
    obtain ⟨kept, covered, meaning⟩ := meaning
    obtain ⟨step, notImpact⟩ := GuardedScalarRows.decodeRow_strict decoded
    have notInput := GuardedScalarRows.decodeRow_strict_not_publicInput decoded
    rcases covered raw inside with ordinary | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · obtain ⟨instructions, parsed⟩ := meaning.decoded
      obtain ⟨found, listed, same⟩ := mapM_member parsed raw (Array.mem_toList_iff.mpr ordinary)
      cases Except.ok.inj (same.symm.trans step.decoded)
      exact meaning.holds instructions parsed _ listed
    · exact absurd rfl notInput
    · exact absurd rfl notImpact

/-- A witness for the body of a guarded entrypoint. Every expression that the
body lowers has to evaluate on the source values, including the expressions of
skipped effects. The witness satisfies the ordinary rows, keeps the raw inputs
of the seed, and says nothing about transcript rows. -/
theorem guarded_body_complete (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash)
    (declarations : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (values outputs readValues : EvalEnv) (inputs : NativeRelation.Assignment)
    (outputFrame : GenericStateCircuitParts.OutputFrame)
    (planAccepted : Impact.lower declarations ep = .ok plan)
    (admittedInputs : CanonicalInputs ep.circuit values inputs)
    (circuitAdmission : ScalarCircuitAdmission ep.circuit)
    (planAdmission : ScalarAllocationOutputFrame.ScalarEntrypointPlanAdmission ep plan)
    (success : ep.circuit.run ctx values = .ok outputs)
    (normalized : GenericStateCircuitParts.normalizeOutputs
      (GenericStateCircuitParts.entrypointSeedAliases ep plan)
      ep.circuit.outputs = .ok outputFrame)
    (inputIdentifiers : ∀ input ∈ ep.circuit.inputs,
      validIdentifier ("%input_" ++ input.name) = true)
    (readAliases : ∀ pair ∈ readValues,
      outputFrame.1.lookup pair.1 = some (.input ("%input_" ++ pair.1)) ∧
      pair.1 ∉ ep.circuit.outputs.map Output.name ∧
      validIdentifier ("%input_" ++ pair.1) = true ∧
      ∃ (ty : Ty) (value : ty.Denote), pair.2 = Value.pack ty value ∧
        Canonical ty value ∧ sourceScalar? ty value = some (inputs ("%input_" ++ pair.1)))
    (reads : ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      descriptor.components = [] ∧ validIdentifier ("%input_" ++ descriptor.name) = true ∧
      (∃ (value : descriptor.ty.Denote) (scalarType : ScalarType descriptor.ty),
        Canonical descriptor.ty value ∧
        inputs ("%input_" ++ descriptor.name) = scalar (number scalarType value)) ∧
      (∀ guard, descriptor.guard = some guard →
        guard.validate Capabilities.crypto (plan.typeEnvironment ep) = .ok () ∧
        ∃ active, guard.eval ctx ((outputs ++ values) ++ readValues) = .ok active) ∧
      ∀ condition ∈ descriptor.inactiveDefaultConstraints,
        condition.validate Capabilities.crypto (plan.typeEnvironment ep) = .ok () ∧
        condition.eval ctx ((outputs ++ values) ++ readValues) = .ok true)
    (assertions : ∀ guard ∈ plan.guards,
      guard.eval ctx ((outputs ++ values) ++ readValues) = .ok true)
    (fields : ∀ operation ∈ plan.operations, ∀ group ∈ operation.fieldGroups, ∀ field ∈ group,
      ∃ value, field.eval ctx ((outputs ++ values) ++ readValues) = .ok value)
    (activity : ∀ guard, some guard ∈ plan.activityGuards →
      guard.validate Capabilities.crypto (plan.typeEnvironment ep) = .ok () ∧
      ∃ active, guard.eval ctx ((outputs ++ values) ++ readValues) = .ok active)
    (returnsValid : ∀ item ∈ ep.returns,
      item.value.validate Capabilities.crypto (plan.typeEnvironment ep) = .ok ())
    (returnsEvaluated : ∃ result,
      ep.returns.mapM (evalOutput ctx ((outputs ++ values) ++ readValues)) = .ok result)
    (capacity : ((Zkir.lowerEntrypointBody ep plan).run {}).2.next ≤
      Native.maxInstructions * Native.maxVectorLength) :
    ∃ witness, InputFrame inputs witness ∧
      OrdinaryMeaning hash witness ((Zkir.lowerEntrypointBody ep plan).run {}).2 := by
  let initial : Zkir.LowerState := {}
  let prelude : StateM Zkir.LowerState Unit := do
    Zkir.lowerEntrypointInputs ep
    Zkir.lowerConstraints ep.circuit.constraints
  let afterPrelude := (prelude.run initial).2
  let afterAliases := ((Zkir.lowerEntrypointAliases ep).run afterPrelude).2
  let suffix : StateM Zkir.LowerState Unit := do
    Zkir.lowerLedgerReads ep plan
    Zkir.lowerConstraints plan.guards
    Zkir.lowerLedgerOperations plan
    let returned ← Zkir.lowerReturnFields ep.returns
    Zkir.emit "output" [("vals", toJson returned)]
  have finalBudget : (suffix.run afterAliases).2.next ≤
      Native.maxInstructions * Native.maxVectorLength := capacity
  have frames := ScalarAllocationOutputFrame.scalarEntrypointStageFrames ep plan circuitAdmission
    planAdmission
  have sourceWithReads (sourceAgreement : AliasAgreement hash inputs outputFrame.1
      (outputs ++ values)) := AliasAgreement.appendCanonicalReadValues hash inputs outputFrame.1
    (outputs ++ values) readValues sourceAgreement (by
      intro pair member
      obtain ⟨term, _, _, ty, value, packed, canonical, field⟩ := readAliases pair member
      exact ⟨ty, value, packed, canonical, term, field⟩)
  have continues (sourceAliases : AliasAgreement hash inputs outputFrame.1
      ((outputs ++ values) ++ readValues)) :
      Continues hash inputs outputFrame.1 ((outputs ++ values) ++ readValues) suffix := by
    refine .bind (.forIn (fun descriptor inside _ => .bind ?_ fun _ => .of_pure _) ()) fun _ =>
      .bind (.lowerConstraints implementation sourceAliases planAdmission.planGuards
        (lower_plan_guard_members_validated declarations ep plan planAccepted) assertions) fun _ =>
      .bind (.lowerLedgerOperations (types := plan.typeEnvironment ep) implementation
        sourceAliases (Impact.lower_aligned planAccepted)
        (Impact.Plan.validate_operands (Impact.lower_validated _ _ _ planAccepted)) ?_ ?_) fun _ =>
        .returns implementation sourceAliases frames.returns planAdmission.returns returnsValid
          returnsEvaluated
    · obtain ⟨plain, identifier, ⟨value, scalarType, canonical, binding⟩, guards, defaults⟩ :=
        reads descriptor inside
      have only : descriptor ∈ descriptor.scalarReads := by simp [Impact.Read.scalarReads, plain]
      exact .lowerLedgerRead implementation sourceAliases plain scalarType canonical binding
        identifier (fun guard selected =>
          ⟨planAdmission.readGuards descriptor inside descriptor only guard selected,
            guards guard selected⟩)
        fun condition listed =>
          ⟨planAdmission.readDefaults descriptor inside condition listed,
            defaults condition listed⟩
    · intro operation inside group listed field present
      have indexed : operation ∈ plan.operations.zipIdx.map Prod.fst := by
        simpa only [List.zipIdx_map_fst] using inside
      obtain ⟨item, itemInside, rfl⟩ := List.mem_map.mp indexed
      exact ⟨planAdmission.operationFields item itemInside group listed field present,
        lower_operation_group_members_validated declarations ep plan planAccepted item.1 inside
          group listed field present, fields item.1 inside group listed field present⟩
    · intro guard inside
      obtain ⟨index, selected⟩ := List.getElem?_of_mem inside
      exact ⟨planAdmission.operationGuards index guard selected, activity guard inside⟩
  have suffixFrame : Zkir.PreservesOutputCapacityFrame suffix :=
    Zkir.bind_preservesOutputCapacityFrame _ _ frames.reads fun _ =>
      Zkir.bind_preservesOutputCapacityFrame _ _ frames.guards fun _ =>
        Zkir.bind_preservesOutputCapacityFrame _ _ frames.operations fun _ => frames.returns
  have aliasBudget := Nat.le_trans (suffixFrame afterAliases).next finalBudget
  have preludeBudget := Nat.le_trans (frames.aliases afterPrelude).next aliasBudget
  have checkedCircuit : ep.circuit.validate Capabilities.crypto = .ok () := by
    have checked := GenericStateEffectValidation.lower_circuit_validated_source declarations ep
      plan planAccepted
    rwa [GenericStateCaps.circuit_validate_source_crypto] at checked
  obtain ⟨uniqueOutputs, unshadowed⟩ :=
    GenericStateAliases.validated_output_scope Capabilities.crypto ep.circuit checkedCircuit
  have unused := GenericStateAliases.canonicalInputs_output_unused_of_scope ep.circuit
    values inputs admittedInputs unshadowed
  obtain ⟨prefixExtension⟩ := completes_entrypoint_prelude ctx hash implementation ep values
    outputs inputs admittedInputs circuitAdmission inputIdentifiers checkedCircuit success inputs
    initial (empty_state hash inputs) (fun _ => rfl) rfl preludeBudget
  have prefixInputs : InputFrame inputs prefixExtension.witness := fun name =>
    prefixExtension.frame _ (Or.inl ⟨name, rfl⟩)
  have installedNone : afterPrelude.aliases = [] := prefixExtension.aliases
  have prefixAliases := entrypoint_seed_lowerAliasAgreement hash inputs prefixExtension.witness
    ep plan values afterPrelude admittedInputs inputIdentifiers prefixInputs installedNone
  obtain ⟨aliasWitness, aliasMeaning, aliasFrame, _, _, sourceAgreement, aliasAgreement,
    absent⟩ :=
    lowerEntrypointAliases_complete ctx hash implementation ep plan values outputs inputs
      prefixExtension.witness afterPrelude outputFrame admittedInputs circuitAdmission
      _ (circuit_validation_parts ep.circuit checkedCircuit).2 uniqueOutputs unused
      (circuit_run_steps ctx ep.circuit values outputs success).2 normalized
      prefixAliases prefixExtension.meaning aliasBudget
  have aliasInputs : InputFrame inputs aliasWitness := fun name =>
    (aliasFrame _ (Or.inl ⟨name, rfl⟩)).trans (prefixInputs name)
  have lowered := LowerAliasAgreement.appendReadValues hash inputs aliasWitness outputFrame.1
    afterAliases.aliases (outputs ++ values) readValues aliasAgreement (by
      intro pair member
      obtain ⟨normal, fresh, identifier, _⟩ := readAliases pair member
      exact ⟨normal, absent pair.1 fresh (by simp [installedNone]), identifier⟩) aliasInputs
  obtain ⟨witness, final⟩ := (continues (sourceWithReads sourceAgreement)).step aliasWitness
    afterAliases ⟨⟨afterAliases.instructions, fun _ inside => .inl inside, aliasMeaning⟩,
      aliasInputs, lowered⟩ finalBudget
  exact ⟨witness, final.frame, final.meaning⟩

end Noctium.Verification.ShippedGuardedRows
