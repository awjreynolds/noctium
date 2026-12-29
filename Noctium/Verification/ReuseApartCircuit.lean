import Noctium.Verification.ReuseApartInputs

/-! An accepted ordinary build of a circuit behaves as the build in which no
row, opened point or gate is ever reused. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow ReuseLowering ReuseProgram
  ReuseCompiled ReuseSites ReuseShipped ReuseWhole

open ShippedRewrites (rewrittenRows)

open Noctium.Backend.Zkir.Internal (lowerBytes rejectLowering)

variable {layout : String → Json} {env : TypeEnv} {caps : Capabilities}
  {context : Pairs → LowerState → Prop} {start after : LowerState → Prop}

/-- Run two steps in turn. The first may change the scope facts. -/
theorem Twin.chain [Alike α] [Alike β] {first other : StateM LowerState α}
    {next rest : α → StateM LowerState β} (head : Twin layout start context first other)
    (moves : ∀ state, start state → after (first.run state).2)
    (tail : ∀ value paired, Twin layout after
      (fun pairs state => alike pairs value paired ∧ context pairs state) (next value)
        (rest paired)) :
    Twin layout start context (first >>= next) (other >>= rest) := by
  intro one two pairs begins traced matched holds
  obtain ⟨more, subset, middle, grows, still, paired⟩ := head one two pairs begins traced matched
    holds
  obtain ⟨last, wider, final, onward, done, result⟩ := tail _ _ _ _ more (moves _ begins)
    middle still fun last later inside grown => ⟨Alike.mono paired inside,
      holds last later (List.Subset.trans subset inside) (grows.trans grown)⟩
  exact ⟨last, List.Subset.trans subset wider, final, grows.trans onward, done, result⟩

/-- A loop whose steps leave the scope alone. -/
theorem Twin.loop [Alike β] {items : List α} {step other : α → β → StateM LowerState (ForInStep β)}
    (still : ∀ item value, Still (step item value))
    (steps : ∀ item ∈ items, ∀ value paired, Twin layout (Here layout env)
      (fun pairs _ => alike pairs value paired) (step item value) (other item paired)) :
    ∀ first second, Twin layout (Here layout env) (fun pairs _ => alike pairs first second)
      (forIn items first step) (forIn items second other) := by
  induction items with
  | nil => exact fun _ _ => Twin.pure fun _ _ held => held
  | cons item rest ih =>
    intro first second
    rw [List.forIn_cons, List.forIn_cons]
    refine Twin.after (still item first) (steps item (by simp) first second) fun one two => ?_
    cases one <;> cases two
    · exact Twin.pure fun _ _ held => held.1
    · exact Twin.given (fact := False) (fun _ _ held => held.1) False.elim
    · exact Twin.given (fact := False) (fun _ _ held => held.1) False.elim
    · exact (ih (fun other member => steps other (List.mem_cons_of_mem _ member)) _ _).weaken
        fun _ _ held => held.1

theorem constraints_valid {span : SourceSpan} : ∀ {conditions : List (Expr .bool)},
    validateConstraints caps env span conditions = .ok () →
      ∀ condition ∈ conditions, condition.validate caps env = .ok ()
  | [], _, _, member => nomatch member
  | first :: rest, valid, condition, member => by
    cases checked : first.validate caps env with
    | error message => simp [validateConstraints, checked] at valid
    | ok _ =>
      simp only [validateConstraints, checked] at valid
      exact (List.mem_cons.mp member).elim (· ▸ checked) (constraints_valid valid condition)

theorem twin_constraints (fab : FabLayouts layout) {conditions : List (Expr .bool)}
    (valid : ∀ condition ∈ conditions, condition.validate caps env = .ok ()) :
    Twin layout (Here layout env) context (lowerConstraints conditions)
      (ReuseFree.lowerConstraints conditions) := by
  unfold lowerConstraints ReuseFree.lowerConstraints
  refine (Twin.loop (fun condition _ => ?_) (fun condition member _ _ => ?_) _ _).weaken
    fun _ _ _ => trivial
  · still
  · exact Twin.after (still_lowerExpr _) (twin_lowerExpr fab (valid condition member))
      fun _ _ => by twin_inner

theorem still_constraints (conditions : List (Expr .bool)) :
    Still (lowerConstraints conditions) := by
  unfold lowerConstraints
  still

/-- The fields a returned value contributes, and the value itself when it is an
empty byte string, are valid expressions. -/
def Returned (caps : Capabilities) (env : TypeEnv) (output : Output) : Prop :=
  output.value.validate caps env = .ok () ∧ ∀ field ∈ output.value.nativeCallFields,
    field.validate caps env = .ok ()

theorem still_returnPreflight (output : Output) : Still (lowerReturnPreflight output) := by
  unfold lowerReturnPreflight
  split
  · next _ value _ =>
    have shape : discard (lowerBytes value) = (do let _ ← lowerBytes value; pure ()) := rfl
    rw [shape]
    exact still_bind (still_lowerBytes value) fun _ => still_pure _
  · exact still_pure _

theorem twin_returnPreflight (fab : FabLayouts layout) {output : Output}
    (valid : output.value.validate caps env = .ok ()) : Twin layout (Here layout env) context
      (lowerReturnPreflight output) (ReuseFree.lowerReturnPreflight output) := by
  unfold lowerReturnPreflight ReuseFree.lowerReturnPreflight
  split
  · next _ value _ =>
    have shape : discard (lowerBytes value) = (do let _ ← lowerBytes value; pure ()) := rfl
    have again : discard (ReuseFree.lowerBytes value) =
        (do let _ ← ReuseFree.lowerBytes value; pure ()) := rfl
    rw [shape, again]
    exact Twin.after (still_lowerBytes value) (twin_lowerBytes fab valid) fun _ _ =>
      Twin.pure fun _ _ _ => trivial
  · exact Twin.pure fun _ _ _ => trivial

theorem still_returnFieldStep (output : Output) (values : List String) :
    Still (lowerReturnFieldStep output values) := by
  unfold lowerReturnFieldStep
  refine still_bind (still_returnPreflight output) fun _ => ?_
  split <;> still

theorem still_returnFields (outputs : List Output) : Still (lowerReturnFields outputs) :=
  still_forIn (fun output values => still_returnFieldStep output values) []

theorem twin_returnFields (fab : FabLayouts layout) {outputs : List Output}
    (valid : ∀ output ∈ outputs, Returned caps env output) :
    Twin layout (Here layout env) context (lowerReturnFields outputs)
      (ReuseFree.lowerReturnFields outputs) := by
  unfold lowerReturnFields ReuseFree.lowerReturnFields lowerReturnFieldsFrom
    ReuseFree.lowerReturnFieldsFrom
  refine (Twin.loop still_returnFieldStep (fun output member values others => ?_) _ _).weaken
    fun _ _ _ => .nil
  obtain ⟨value, fields⟩ := valid output member
  unfold lowerReturnFieldStep ReuseFree.lowerReturnFieldStep
  refine Twin.after (still_returnPreflight output) (twin_returnPreflight fab value) fun _ _ => ?_
  have same : output.nativeReturnFields = .ok output.value.nativeCallFields := rfl
  rw [same]
  refine Twin.after (by still) ((Twin.loop (fun _ _ => by still) (fun field inside found more => ?_)
    values others).weaken fun _ _ held => held.2) fun _ _ => Twin.pure fun _ _ held => held.1
  exact Twin.after (still_lowerExpr _) (twin_lowerExpr fab (fields field inside)) fun _ _ =>
    Twin.pure fun _ _ held => held.2.append (.cons held.1 .nil)

/-- `shared` reuses rows and `apart` does not. Each accepts the source inputs the
other accepts, and shows the same input stream, transcript and returned values.
Only names the allocator makes may differ. The first half is the security
direction. -/
structure Unshared (evaluate : Evaluator) (shared apart : List Json) : Prop where
  sound : ∀ values, Accepts evaluate values shared → ∃ other, Accepts evaluate other apart ∧
    (∀ name, ¬ Named name → other name = values name) ∧
      observations other apart = observations values shared
  complete : ∀ values, Accepts evaluate values apart → ∃ other, Accepts evaluate other shared ∧
    (∀ name, ¬ Named name → other name = values name) ∧
      observations other shared = observations values apart

theorem same_unshared {evaluate : Evaluator} {shared apart : List Json}
    (same : SameBehavior evaluate shared apart) : Unshared evaluate shared apart :=
  ⟨same.sound, fun values accepted => ⟨values, (same.complete values accepted).1, fun _ _ => rfl,
    (same.complete values accepted).2⟩⟩

theorem Behaves.unshared {pairs : Pairs} {shared apart : List Json}
    (behaves : Behaves pairs shared apart) {evaluate : Evaluator} (lawful : Lawful evaluate) :
    Unshared evaluate shared apart where
  sound := fun values accepted =>
    have ⟨other, held, fits, shown⟩ := (behaves evaluate lawful).1 values accepted
    ⟨other, held, fun name plain => (fits.2 name plain).symm, shown⟩
  complete := fun values accepted =>
    have ⟨other, held, fits, shown⟩ := (behaves evaluate lawful).2 values accepted
    ⟨other, held, fun name plain => fits.2 name plain, shown.symm⟩

theorem Unshared.trans {evaluate : Evaluator} {first second third : List Json}
    (left : Unshared evaluate first second) (right : Unshared evaluate second third) :
    Unshared evaluate first third where
  sound := fun values accepted => by
    obtain ⟨middle, held, same, shown⟩ := left.sound values accepted
    obtain ⟨last, done, others, seen⟩ := right.sound middle held
    exact ⟨last, done, fun name plain => (others name plain).trans (same name plain),
      seen.trans shown⟩
  complete := fun values accepted => by
    obtain ⟨middle, held, same, shown⟩ := right.complete values accepted
    obtain ⟨last, done, others, seen⟩ := left.complete middle held
    exact ⟨last, done, fun name plain => (others name plain).trans (same name plain),
      seen.trans shown⟩

/-- The shipped rows of a lowering against the rows without reuse, before the
range and assertion passes and after them. -/
theorem Twin.shipped {operation other : StateM LowerState Unit} {evaluate : Evaluator}
    (twin : Twin layout (· = {}) Nothing operation other) (lawful : Lawful evaluate)
    (range : RangeRule evaluate) (clean : ¬ Rejected (operation.run {}).2) :
    Unshared evaluate (rewrittenRows (operation.run {}).2.instructions).toList
      (other.run {}).2.instructions.toList := by
  obtain ⟨_, _, traced, _, matched, _⟩ := twin {} {} [] rfl (Traced.empty layout) matched_empty
    fun _ _ _ _ => trivial
  exact (same_unshared (passes_same range traced.built).1).trans
    ((matched.behaves.resolve_left clean).unshared lawful)

/-- The lowering of a valid circuit and its copy without reuse, step by step. -/
theorem twin_body (fab : FabLayouts layout) (jubjub : caps.jubjub = true)
    (foreign_ : caps.foreignValues = true) {circuit : Circuit}
    (valid : circuit.validate caps = .ok ()) :
    Twin layout (· = {}) Nothing (lowerBody circuit) (ReuseFree.lowerBody circuit) := by
  obtain ⟨distinct, conditions, returned⟩ := circuit_checks valid
  unfold lowerBody ReuseFree.lowerBody
  refine Twin.chain (after := Here layout (types circuit.inputs)) ?_
    (fun state empty => empty ▸ circuit_inputs distinct) fun _ _ => ?_
  · unfold lowerCircuitInputs ReuseFree.lowerCircuitInputs
    exact (Twin.forSame _ fun input _ => twin_circuitInput input).anywhere
  refine Twin.after (still_constraints _) (twin_constraints fab (constraints_valid conditions))
    fun _ _ => ?_
  refine Twin.after (still_returnFields _) (twin_returnFields fab fun output member =>
    ⟨returned output member, return_fields caps jubjub foreign_ _ (returned output member)⟩)
      fun outputs others => ?_
  refine Twin.given (fact := others.isEmpty = outputs.isEmpty) (fun _ _ held => ?_) fun same => ?_
  · cases held.1 <;> rfl
  · rw [same]
    twin_inner

/-- One theorem for every reuse at once. An accepted ordinary build of a circuit
and the build in which no row, opened point or gate is reused accept the same
source inputs and show the same input stream, transcript and returned values. -/
theorem circuit_unshared {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit ShippedRewrites.defaultRewrites = .ok program) :
    ∃ rows, Native.arrayField program "instructions" = .ok rows ∧
      ∀ evaluate, Lawful evaluate → RangeRule evaluate → Unshared evaluate rows.toList
        ((ReuseFree.lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions.toList := by
  obtain ⟨rows, _, clean⟩ := circuit_shipped accepted
  simp only [lowerCircuit, seq_ok] at accepted
  obtain ⟨_, valid, _⟩ := accepted
  exact ⟨_, rows, fun evaluate lawful range =>
    (twin_body fabLayouts rfl rfl valid).shipped lawful range clean⟩

end Noctium.Verification.ReuseTwin
