import Noctium.Verification.ReuseAdds
import Noctium.Verification.ReuseApartSteps

/-! An accepted ordinary build of a ledger call behaves as the build in which no
row, opened point or gate is ever reused, when each expression it lowers uses
only names that are in scope where it is lowered. `wellScoped` decides that. -/
namespace Noctium.Verification.ReuseTwin

open Noctium (bytesChunkCount bytesChunkWidth)
open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow ReuseLowering ReuseProgram
  ReuseCompiled ReuseSites ReuseShipped ReuseWhole ReuseChunks

open Noctium.Backend.Zkir.Internal (lowerBytes lowerOpaqueBytes lowerOpaqueString insertAlias insertByteAlias
  nativeType lowerJubjubScalarFromNative lowerJubjubScalarToNative lowerPointFromCoordinates)

variable {layout : String → Json} {env before after : TypeEnv} {caps : Capabilities}
  {context : Pairs → LowerState → Prop}

section Scope

/-- An expression is valid where only the names in `env` are in scope. -/
def fits (caps : Capabilities) (env : TypeEnv) (value : Expr ty) : _root_.Bool :=
  (value.validate caps env).toOption.isSome

theorem fits_valid {value : Expr ty} (fit : fits caps env value = true) :
    value.validate caps env = .ok () := by
  unfold fits at fit
  cases checked : value.validate caps env with
  | ok => rfl
  | error => rw [checked] at fit; cases fit

/-- Go on in the same scope when a check passes. -/
def same (check : TypeEnv → α → _root_.Bool) (env : TypeEnv) (item : α) : Option TypeEnv :=
  if check env item then some env else none

/-- Read one field element under a new name. A Jubjub scalar takes the name of
the whole read. -/
def bindingScope (whole : String) (env : TypeEnv) : String × Ty → Option TypeEnv
  | (_, .bytes _) => none
  | (name, .jubjubScalar) =>
    if (env.lookup name).isNone ∧ name = whole then some ((name, .jubjubScalar) :: env) else none
  | (name, ty) => if (env.lookup name).isNone then some ((name, ty) :: env) else none

/-- The select that reads zero for a chunk of an absent byte string. -/
def chunkSelect (guard : Option (Expr .bool)) : String × Ty → List Part
  | (name, .uint maximum) => guard.toList.map fun guard =>
    .value (.select guard (.ref name) (.uint maximum 0) : Expr (.uint maximum))
  | _ => []

/-- Those selects for every chunk of a read. -/
def chunkSelects (read : Impact.Read) : List Part :=
  read.bindings.flatMap (chunkSelect read.guard)

/-- The selects that read the identity for an absent point. -/
def pointSelects (read : Impact.Read) : List Part := read.guard.toList.flatMap fun guard =>
  [.value (.select guard (.ref read.bindings[0]!.1) (.native 0) : Expr .native),
    .value (.select guard (.ref read.bindings[1]!.1) (.native 1) : Expr .native)]

/-- The selects a value of a read is masked with. -/
def wholeSelects (read : Impact.Read) : List Part := match read.ty with
  | .bytes _ => chunkSelects read
  | .jubjubPoint => pointSelects read
  | _ => []

/-- The expressions one value of a read lowers. -/
def scalarParts (read : Impact.Read) : List Part :=
  (read.guard.toList.map fun guard => .value guard) ++ wholeSelects read

/-- The expressions a ledger read lowers. -/
def readParts (read : Impact.Read) : List Part := read.scalarReads.flatMap scalarParts ++
  read.inactiveDefaultConstraints.map fun value => .value value

/-- The guard of a ledger operation. -/
def activity (plan : Impact.Plan) (index : Nat) : Expr .bool :=
  ((plan.activityGuards[index]?).getD none).getD (.bool true)

/-- The expressions a ledger operation lowers: the fields of each group, and
the guard once for each group. -/
def operationParts (plan : Impact.Plan) : Impact.Op × Nat → List Part
  | (operation, index) => operation.fieldGroups.flatMap fun fields =>
    fields.map (fun field => .value field) ++ [.value (activity plan index)]

/-- A named value, lowered as its type needs. -/
def outputPart : Output → Part
  | {ty := .bytes _, value, ..} => .bytes value
  | {ty := .opaqueBytes, value, ..} => .opaqueBytes value
  | {ty := .opaqueString, value, ..} => .opaqueString value
  | {value, ..} => .value value

/-- The fields a returned value is shown as. -/
def returnParts (output : Output) : List Part :=
  output.value.nativeCallFields.map fun field => .value field

/-- Every source expression a ledger call lowers, in the order it lowers them.
An empty byte string that is returned is lowered once more and has no fields. -/
def callParts (entry : Entrypoint) (plan : Impact.Plan) : List Part :=
  (entry.circuit.constraints.map fun value => .value value) ++
    ((entry.circuit.outputs.map fun output => outputPart output) ++
      ((plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).flatMap readParts ++
        ((plan.guards.map fun value => .value value) ++
          (plan.operations.zipIdx.flatMap (operationParts plan) ++
            entry.returns.flatMap returnParts))))

def fitting (caps : Capabilities) (env : TypeEnv) (part : Part) : _root_.Bool :=
  (part.validate caps env).toOption.isSome

/-- Name a whole byte string or point after its parts are read. -/
def wholeScope (caps : Capabilities) (env : TypeEnv) (read : Impact.Read) : Option TypeEnv :=
  match read.ty with
  | .bytes length =>
    if (chunkSelects read).all (fitting caps env) then some ((read.name, .bytes length) :: env)
    else none
  | .jubjubPoint =>
    if (pointSelects read).all (fitting caps env) then some ((read.name, .jubjubPoint) :: env)
    else none
  | _ => some env

/-- One value of a ledger read. -/
def scalarScope (caps : Capabilities) (env : TypeEnv) (read : Impact.Read) : Option TypeEnv := do
  let env ← same (fun env guard => guard.all (fits caps env)) env read.guard
  let env ← read.bindings.foldlM (bindingScope read.name) env
  wholeScope caps env read

def constraintScope (caps : Capabilities) : TypeEnv → Expr .bool → Option TypeEnv :=
  same fun env => fits caps env

/-- One ledger read and the defaults its absent value must have. -/
def readScope (caps : Capabilities) (env : TypeEnv) (read : Impact.Read) : Option TypeEnv := do
  let env ← read.scalarReads.foldlM (scalarScope caps) env
  read.inactiveDefaultConstraints.foldlM (constraintScope caps) env

/-- One named value of the circuit part of a ledger call. -/
def outputScope (caps : Capabilities) (env : TypeEnv) (output : Output) : Option TypeEnv :=
  if fits caps env output.value then some ((output.name, output.ty) :: env) else none

def operationScope (caps : Capabilities) (plan : Impact.Plan) :
    TypeEnv → Impact.Op × Nat → Option TypeEnv := same fun env (operation, index) =>
  fits caps env (activity plan index) &&
    operation.fieldGroups.all (·.all (fits caps env))

def returnScope (caps : Capabilities) : TypeEnv → Output → Option TypeEnv :=
  same fun env output => fits caps env output.value

/-- The scope at the end of a ledger call whose expressions all fit where the
compiler lowers them, in the order it lowers them. -/
def callScope (caps : Capabilities) (entry : Entrypoint) (plan : Impact.Plan) :
    Option TypeEnv := do
  let env ← entry.circuit.outputs.foldlM (outputScope caps) (types entry.circuit.inputs)
  let reads := plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)
  let env ← reads.foldlM (readScope caps) env
  let env ← plan.guards.foldlM (constraintScope caps) env
  let env ← plan.operations.zipIdx.foldlM (operationScope caps plan) env
  entry.returns.foldlM (returnScope caps) env

/-- Every expression a ledger call lowers uses only names that are in scope
where it is lowered, and each read has a new name. -/
def wellScoped (caps : Capabilities) (entry : Entrypoint) (plan : Impact.Plan) : _root_.Bool :=
  (callScope caps entry plan).isSome

theorem same_all {check : TypeEnv → α → _root_.Bool} : ∀ {items : List α},
    (∀ item ∈ items, check env item = true) → items.foldlM (same check) env = some env
  | [], _ => rfl
  | item :: _, all => by
    rw [List.foldlM_cons, same, ite_eq_left (all item (by simp))]
    exact same_all fun other member => all other (List.mem_cons_of_mem _ member)

theorem all_same {check : TypeEnv → α → _root_.Bool} : ∀ {items : List α},
    items.foldlM (same check) before = some after →
      before = after ∧ ∀ item ∈ items, check before item = true
  | [], run => ⟨Option.some.inj run, by simp⟩
  | item :: rest, run => by
    rw [List.foldlM_cons] at run
    obtain ⟨middle, first, later⟩ := Option.bind_eq_some_iff.mp run
    unfold same at first
    split at first
    · next held =>
      obtain rfl := Option.some.inj first
      obtain ⟨last, all⟩ := all_same later
      exact ⟨last, fun other member => (List.mem_cons.mp member).elim (· ▸ held) (all other)⟩
    · cases first

theorem same_some {check : TypeEnv → α → _root_.Bool} {item : α}
    (run : same check before item = some after) : check before item = true ∧ before = after := by
  unfold same at run
  split at run
  · next held => exact ⟨held, Option.some.inj run⟩
  · cases run

end Scope

section Steps

variable (fab : FabLayouts layout)
include fab

theorem step_constraints {conditions : List (Expr .bool)}
    (run : conditions.foldlM (constraintScope caps) before = some after) :
    Step layout before after context (conditions.map fun value => .value value)
      (lowerConstraints conditions) (ReuseFree.lowerConstraints conditions) := by
  unfold lowerConstraints ReuseFree.lowerConstraints
  refine (Step.each (parts := fun value => [.value value]) (fun condition _ before after run => ?_)
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) run).weaken (fun _ _ held => held) (by
      intro part member
      simpa [List.mem_flatMap, eq_comm] using member)
  obtain ⟨fit, rfl⟩ := same_some run
  exact Step.chain (others := []) (Step.lower (part := .value condition) (fits_valid fit)
    (still_lowerExpr _) (twin_lowerExpr fab (fits_valid fit)) fun _ => rfl) fun _ _ =>
      Step.still (by still) (by twin_inner)

omit fab in
/-- One binding of a ledger read, under the read's guard. -/
theorem step_binding (whole : String) (active paired : Option String) {binding : String × Ty}
    (run : bindingScope whole before binding = some after) :
    Step layout before after (fun pairs _ => alike pairs active paired) []
      (match (generalizing := false) binding with
        | (name, ty) =>
          have output := "%input_" ++ name
          have bindRead : StateM LowerState Unit := match (generalizing := false) ty with
            | .jubjubScalar => do
              emit "public_input" [("guard", (active.map toJson).getD Json.null),
                ("type", nativeType), ("output", toJson output)]
              let scalar ← lowerJubjubScalarFromNative output
              let encoded ← lowerJubjubScalarToNative scalar
              emit "constrain_eq" [("a", toJson output), ("b", toJson encoded)]
              insertAlias whole scalar
            | .foreign kind =>
              emit "public_input" [("guard", (active.map toJson).getD Json.null),
                ("type", toJson kind.nativeName), ("output", toJson output)]
            | _ => do
              emit "public_input" [("guard", (active.map toJson).getD Json.null),
                ("type", nativeType), ("output", toJson output)]
              constrainType ty output
          do
            bindRead
            Pure.pure (ForInStep.yield PUnit.unit))
      (match (generalizing := false) binding with
        | (name, ty) =>
          have output := "%input_" ++ name
          have bindRead : StateM LowerState Unit := match (generalizing := false) ty with
            | .jubjubScalar => do
              emit "public_input" [("guard", (paired.map toJson).getD Json.null),
                ("type", nativeType), ("output", toJson output)]
              let scalar ← ReuseFree.lowerJubjubScalarFromNative output
              let encoded ← ReuseFree.lowerJubjubScalarToNative scalar
              emit "constrain_eq" [("a", toJson output), ("b", toJson encoded)]
              insertAlias whole scalar
            | .foreign kind =>
              emit "public_input" [("guard", (paired.map toJson).getD Json.null),
                ("type", toJson kind.nativeName), ("output", toJson output)]
            | _ => do
              emit "public_input" [("guard", (paired.map toJson).getD Json.null),
                ("type", nativeType), ("output", toJson output)]
              constrainType ty output
          do
            bindRead
            Pure.pure (ForInStep.yield PUnit.unit)) := by
  obtain ⟨name, ty⟩ := binding
  have external : External ("%input_" ++ name) := ⟨name, rfl⟩
  have consumed : ∀ type : Json, Twin layout Anywhere (fun pairs _ => alike pairs active paired)
      (emit "public_input" [("guard", (active.map toJson).getD Json.null),
        ("type", type), ("output", toJson ("%input_" ++ name))])
      (emit "public_input" [("guard", (paired.map toJson).getD Json.null),
        ("type", type), ("output", toJson ("%input_" ++ name))]) := fun type => by
    refine Twin.emitted fun pairs _ held => .cons ?_ (.cons (.constant _ _)
      (.cons (.text (linked_external external)) .nil))
    cases active <;> cases paired
    · exact .constant _ _
    · cases held
    · cases held
    · cases held with
      | cons link _ => exact .text link
  have onward : ∀ {first other : StateM LowerState Unit},
      Step layout before after (fun pairs _ => alike pairs active paired) [] first other →
        Step layout before after (fun pairs _ => alike pairs active paired) []
          (do
            first
            Pure.pure (ForInStep.yield PUnit.unit)) (do
            other
            Pure.pure (ForInStep.yield PUnit.unit)) := fun step =>
    step.chain fun _ _ => Step.pure fun _ _ _ => trivial
  dsimp only
  refine onward ?_
  cases ty with
  | bytes => cases run
  | jubjubScalar =>
    simp only [bindingScope] at run
    split at run
    · next held =>
      obtain ⟨fresh, rfl⟩ := held
      obtain rfl := Option.some.inj run
      refine Step.naming ?_ ?_ (by simp)
      · exact names_bind (still_emit _ _) fun _ =>
          names_bind (still_lowerJubjubScalarFromNative _) fun _ =>
            names_bind (still_lowerJubjubScalarToNative _) fun _ =>
              names_bind (still_emit _ _) fun _ => names_insert _ _
      · exact (Twin.bind (consumed _) fun _ _ => twin_scalarBridge _ external name).anywhere
    · cases run
  | foreign kind =>
    simp only [bindingScope] at run
    split at run
    · next fresh =>
      cases run
      exact Step.read (still_emit _ _) (consumed _) (by simpa using fresh) (by simp)
        fun _ => .silent (by simp)
    · cases run
  | _ =>
    simp only [bindingScope] at run
    split at run
    · next fresh =>
      cases run
      refine Step.read (still_bind (still_emit _ _) fun _ => still_constrainType _ _)
        (Twin.bind (consumed _) fun _ _ =>
          (twin_constrainType _).weaken fun _ _ _ => linked_external external)
        (by simpa using fresh) (by simp) fun state =>
          ?_
      first
      | exact .unsigned (fun narrow => small_constrained narrow _ _)
          fun width some_ fits bound => chunk_constrained some_ fits bound _ _
      | exact .flag (bit_constrained _ _)
      | exact .silent (by simp)
    · cases run

omit fab in
/-- The bindings of a byte string read, highest chunk first. -/
theorem chunk_bindings {read : Impact.Read} {length : Nat} (typed : read.ty = .bytes length)
    (alone : read.scalarReads = [read]) : ∃ names : Nat → String,
      read.bindings = (List.range (bytesChunkCount length)).map fun index =>
        (names index, .uint
          (2 ^ (8 * bytesChunkWidth length (bytesChunkCount length - index - 1)) - 1)) := by
  refine ⟨fun index => s!"_noctium_bytes_{read.name}_{index}", ?_⟩
  simp only [Nat.mul_comm 8]
  unfold Impact.Read.bindings
  rw [alone, List.flatMap_singleton]
  obtain ⟨name, ty, _, _, _⟩ := read
  cases typed
  rfl

omit fab in
/-- What a loop's steps say about their items holds after the loop. -/
theorem loop_learns {step : α → PUnit → StateM LowerState (ForInStep PUnit)}
    {fact : α → LowerState → Prop} (yields : ∀ item, Yields (step item ⟨⟩))
    (adds : ∀ item, ReuseAdds.Adds (step item ⟨⟩))
    (keeps : ∀ item before after, fact item before → Grows before after → fact item after)
    (learnt : ∀ item state, fact item ((step item ⟨⟩).run state).2) :
    ∀ (items : List α) (state : LowerState), Grows state ((forIn items ⟨⟩ step).run state).2 ∧
      ∀ item ∈ items, fact item ((forIn items ⟨⟩ step).run state).2
  | [], _ => ⟨.refl _, fun _ member => nomatch member⟩
  | item :: rest, state => by
    have split : (forIn (item :: rest) ⟨⟩ step).run state =
        (forIn rest ⟨⟩ step).run ((step item ⟨⟩).run state).2 := by
      have value := yields item state
      rw [List.forIn_cons, StateT.run_bind]
      cases hit : (step item ⟨⟩).run state with
      | mk found final =>
        rw [hit] at value
        cases value
        rfl
    obtain ⟨grows, others⟩ := loop_learns yields adds keeps learnt rest ((step item ⟨⟩).run state).2
    rw [split]
    refine ⟨(adds item state).trans grows, fun other member => ?_⟩
    rcases List.mem_cons.mp member with rfl | old
    · exact keeps _ _ _ (learnt _ _) grows
    · exact others other old

omit fab in
/-- What the steps of a list say about their results holds after the last one. -/
theorem list_learns {step : α → StateM LowerState String}
    {fact : α → String → LowerState → Prop}
    (keeps : ∀ item text before after, fact item text before → Grows before after →
      fact item text after) :
    ∀ {items : List α} {state : LowerState}, Here layout env state →
      (∀ item ∈ items, ∀ later, Here layout env later → Grows state later →
        Here layout env ((step item).run later).2 ∧ Grows later ((step item).run later).2 ∧
          fact item ((step item).run later).1 ((step item).run later).2) →
      let last := (items.mapM step).run state
      last.1.length = items.length ∧ Grows state last.2 ∧
        ∀ index (first : index < items.length) (second : index < last.1.length),
          fact items[index] last.1[index] last.2
  | [], _, _, _ => by
    simp only [List.mapM_nil]
    exact ⟨rfl, .refl _, fun _ first => absurd first (Nat.not_lt_zero _)⟩
  | item :: rest, state, here, each => by
    simp only [List.mapM_cons]
    obtain ⟨middle, grows, held⟩ := each item (by simp) state here (.refl _)
    obtain ⟨long, more, others⟩ := list_learns keeps middle fun other member later there onward =>
      each other (List.mem_cons_of_mem _ member) later there (grows.trans onward)
    refine ⟨congrArg (· + 1) long, grows.trans more, fun index first second => ?_⟩
    cases index with
    | zero => exact keeps _ _ _ _ held more
    | succ index =>
      exact others index (Nat.lt_of_succ_lt_succ first) (Nat.lt_of_succ_lt_succ second)

/-- The chunks of a ledger read hold one byte string. An absent string is zero. -/
theorem whole_ledgerRead {read : Impact.Read} {length : Nat} (typed : read.ty = .bytes length)
    (alone : read.scalarReads = [read]) (fit : (chunkSelects read).all (fitting caps env) = true)
    {state : LowerState} (here : Here layout env state)
    (known : ∀ binding ∈ read.bindings, Typed binding.2 ("%input_" ++ binding.1) state) :
    let last := (read.bindings.mapM fun (name, ty) => do
      match read.guard, ty with
      | some guard, .uint maximum =>
        lowerExpr (.select guard (.ref name : Expr (.uint maximum)) (.uint maximum 0))
      | _, _ => Pure.pure ("%input_" ++ name) : StateM LowerState (List String)).run state
    Whole last.2 length {values := last.1.reverse, packed := true} := by
  intro last
  have all := List.all_eq_true.mp fit
  obtain ⟨names, shape⟩ := chunk_bindings typed alone
  obtain ⟨long, _, each⟩ := list_learns (layout := layout) (env := env) (state := state)
    (items := read.bindings) (step := fun (name, ty) => do
      match read.guard, ty with
      | some guard, .uint maximum =>
        lowerExpr (.select guard (.ref name : Expr (.uint maximum)) (.uint maximum 0))
      | _, _ => Pure.pure ("%input_" ++ name))
    (fact := fun binding text state => Typed binding.2 text state)
    (fun binding _ _ _ held grows => Typed.grows (ty := binding.2) held grows) here
    fun binding member later there onward => by
      obtain ⟨name, ty⟩ := binding
      cases guarded : read.guard with
      | none => exact ⟨there, .refl _, (known _ member).grows onward⟩
      | some guard =>
        cases ty with
        | uint maximum =>
          have valid := fits_valid (value := .select guard (.ref name) (.uint maximum 0))
            (all (.value _) (List.mem_flatMap.mpr ⟨_, member, by
              simp only [guarded]
              exact List.mem_singleton_self _⟩))
          have step := there.step (keeps_lowerExpr fab (.select guard (.ref name)
            (.uint maximum 0))) (still_lowerExpr _)
          exact ⟨step.1, step.2.1, typed_expression fab _ valid there⟩
        | _ => exact ⟨there, .refl _, (known _ member).grows onward⟩
  have count : read.bindings.length = bytesChunkCount length := by rw [shape]; simp
  have same : last.1.length = read.bindings.length := long
  refine whole_chunks (by simp [same, count]) fun index inside => ?_
  have place : index < read.bindings.length := by simpa [same] using inside
  have other : read.bindings.length - 1 - index < read.bindings.length := by omega
  have held := each _ other (by omega)
  have kind : read.bindings[read.bindings.length - 1 - index].2 =
      .uint (2 ^ (8 * bytesChunkWidth length index) - 1) := by
    have back : bytesChunkCount length - (read.bindings.length - 1 - index) - 1 = index := by omega
    simp only [shape, List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range]
    rw [count] at back
    rw [back]
  have wide : 0 < bytesChunkWidth length index ∧ bytesChunkWidth length index ≤ 31 := by
    simp only [bytesChunkCount, bytesChunkWidth] at count ⊢
    omega
  rw [kind] at held
  have read_ := held.2.2 _ wide.1 wide.2 rfl
  simp only [List.getElem_reverse, same]
  exact read_

/-- Name a byte string after its chunks are read. An absent string reads zero. -/
theorem step_chunks {read : Impact.Read} {length : Nat} (typed : read.ty = .bytes length)
    (alone : read.scalarReads = [read]) (fit : (chunkSelects read).all (fitting caps env) = true) :
    Step layout env ((read.name, .bytes length) :: env)
      (fun _ state => ∀ binding ∈ read.bindings, Typed binding.2 ("%input_" ++ binding.1) state)
      (chunkSelects read)
      (do
        let values ← read.bindings.mapM fun (name, ty) => do
          match read.guard, ty with
          | some guard, .uint maximum =>
            lowerExpr (.select guard (.ref name : Expr (.uint maximum)) (.uint maximum 0))
          | _, _ => Pure.pure ("%input_" ++ name)
        insertByteAlias read.name {values := values.reverse, packed := true})
      (do
        let values ← read.bindings.mapM fun (name, ty) => do
          match read.guard, ty with
          | some guard, .uint maximum =>
            ReuseFree.lowerExpr
              (.select guard (.ref name : Expr (.uint maximum)) (.uint maximum 0))
          | _, _ => Pure.pure ("%input_" ++ name)
        insertByteAlias read.name {values := values.reverse, packed := true}) := by
  have all := List.all_eq_true.mp fit
  refine (Step.know (others := []) (fact := fun values state =>
      Whole state length {values := values.reverse, packed := true})
    (Step.mapEach (parts := chunkSelect read.guard) fun binding member context => ?_)
    (fun _ _ here known => whole_ledgerRead fab typed alone fit here known)
    (fun values _ _ held grows =>
      Whole.grows (value := {values := values.reverse, packed := true}) held grows)
    fun values others => (Step.byteAlias (value := {values := values.reverse, packed := true})
        (paired := {values := others.reverse, packed := true}) read.name length).weaken
          fun _ _ held => ⟨⟨rfl, held.1.reverse⟩, by simp [Leaves], held.2.1⟩).weaken
            (fun _ _ held => held) (by simp [chunkSelects])
  obtain ⟨name, ty⟩ := binding
  have source : ∀ parts, parts = [] → Step layout env env context parts
      (Pure.pure ("%input_" ++ name)) (Pure.pure ("%input_" ++ name)) := fun _ none =>
    none ▸ Step.pure fun _ _ _ => linked_external ⟨name, rfl⟩
  have chosen : ∀ part ∈ chunkSelect read.guard (name, ty), fitting caps env part = true :=
    fun part inside => all part (List.mem_flatMap.mpr ⟨_, member, inside⟩)
  cases guarded : read.guard with
  | none => cases ty <;> exact source _ rfl
  | some guard =>
    cases ty with
    | uint maximum =>
      have valid := fits_valid (value := .select guard (.ref name) (.uint maximum 0))
        (chosen (.value _) (by rw [guarded]; exact List.mem_singleton_self _))
      exact Step.lower (part := .value _) valid (still_lowerExpr _)
        (twin_lowerExpr fab valid) fun _ => rfl
    | _ => exact source _ rfl

/-- Name a point after its coordinates are read. An absent point is the identity. -/
theorem step_point {read : Impact.Read}
    (fit : (pointSelects read).all (fitting caps env) = true) :
    Step layout env ((read.name, .jubjubPoint) :: env) context (pointSelects read)
      (do
        let x ← (match read.guard with
          | none => Pure.pure ("%input_" ++ read.bindings[0]!.1)
          | some guard => lowerExpr
            (.select guard (.ref read.bindings[0]!.1 : Expr .native) (.native 0)))
        let y ← (match read.guard with
          | none => Pure.pure ("%input_" ++ read.bindings[1]!.1)
          | some guard => lowerExpr
            (.select guard (.ref read.bindings[1]!.1 : Expr .native) (.native 1)))
        let point ← lowerPointFromCoordinates x y
        insertAlias read.name point
        Pure.pure (ForInStep.yield PUnit.unit))
      (do
        let x ← (match read.guard with
          | none => Pure.pure ("%input_" ++ read.bindings[0]!.1)
          | some guard => ReuseFree.lowerExpr
            (.select guard (.ref read.bindings[0]!.1 : Expr .native) (.native 0)))
        let y ← (match read.guard with
          | none => Pure.pure ("%input_" ++ read.bindings[1]!.1)
          | some guard => ReuseFree.lowerExpr
            (.select guard (.ref read.bindings[1]!.1 : Expr .native) (.native 1)))
        let point ← ReuseFree.lowerPointFromCoordinates x y
        insertAlias read.name point
        Pure.pure (ForInStep.yield PUnit.unit)) := by
  have ending : ∀ (x y x' y' : String), Step layout env ((read.name, .jubjubPoint) :: env)
      (Two x x' y y') [] (do
        let point ← lowerPointFromCoordinates x y
        insertAlias read.name point
        Pure.pure (ForInStep.yield PUnit.unit)) (do
        let point ← ReuseFree.lowerPointFromCoordinates x' y'
        insertAlias read.name point
        Pure.pure (ForInStep.yield PUnit.unit)) := fun x y x' y' => by
    have twin : Twin layout (Here layout env) (Two x x' y y')
        (lowerPointFromCoordinates x y >>= fun point => insertAlias read.name point)
        (ReuseFree.lowerPointFromCoordinates x' y' >>= fun point => insertAlias read.name point) :=
      Twin.anywhere (by twin)
    have named := (Step.naming (ty := .jubjubPoint) (names_bind
      (still_lowerPointFromCoordinates x y) fun point => names_insert read.name point) twin
        (by simp)).chain (β := ForInStep PUnit) fun _ _ => Step.pure
          (first := ForInStep.yield PUnit.unit) (second := ForInStep.yield PUnit.unit)
            fun _ _ _ => trivial
    simpa only [bind_assoc, List.append_nil] using named
  have all := List.all_eq_true.mp fit
  unfold pointSelects at all ⊢
  cases guarded : read.guard with
  | none =>
    refine (Step.chain (Step.pure fun _ _ _ => linked_external ⟨_, rfl⟩) fun _ _ => Step.chain
      (Step.pure fun _ _ _ => linked_external ⟨_, rfl⟩) fun _ _ =>
        (ending _ _ _ _).weaken fun _ _ held => ⟨held.2.1, held.1⟩).weaken (fun _ _ held => held)
          (by simp)
  | some guard =>
    rw [guarded] at all
    have first := fits_valid (value := .select guard (.ref _) (.native 0))
      (all (.value _) List.mem_cons_self)
    have second := fits_valid (value := .select guard (.ref _) (.native 1))
      (all (.value _) (List.mem_cons_of_mem _ List.mem_cons_self))
    refine (Step.chain (Step.lower (part := .value _) first (still_lowerExpr _)
      (twin_lowerExpr fab first) fun _ => rfl) fun _ _ => Step.chain (Step.lower
        (part := .value _) second (still_lowerExpr _) (twin_lowerExpr fab second) fun _ => rfl)
          fun _ _ => (ending _ _ _ _).weaken fun _ _ held => ⟨held.2.1, held.1⟩).weaken
            (fun _ _ held => held) (by simp)

/-- The guard of a read, once for all its field elements. -/
theorem step_activity {guard : Option (Expr .bool)}
    (fit : guard.all (fits caps env) = true) :
    Step layout env env context (guard.toList.map fun guard => .value guard)
      (match (generalizing := false) guard with
        | none => Pure.pure none
        | some guard => do Pure.pure (some (← lowerExpr guard)) : StateM LowerState (Option String))
      (match (generalizing := false) guard with
        | none => Pure.pure none
        | some guard => do Pure.pure (some (← ReuseFree.lowerExpr guard))) := by
  cases guard with
  | none => exact Step.pure fun _ _ _ => .nil
  | some guard =>
    have valid := fits_valid (value := guard) (by simpa using fit)
    exact (Step.lower (part := .value guard) valid (still_lowerExpr _)
      (twin_lowerExpr fab valid) fun _ => rfl).chain fun _ _ =>
        Step.pure fun _ _ held => .cons held.1 .nil

/-- Read one value: its guard, its field elements, then its whole. -/
theorem step_ledgerRead {read : Impact.Read} (run : readScope caps before read = some after) :
    Step layout before after context (readParts read) (lowerLedgerRead read)
      (ReuseFree.lowerLedgerRead read) := by
  obtain ⟨middle, scalars, defaults⟩ := Option.bind_eq_some_iff.mp run
  unfold lowerLedgerRead ReuseFree.lowerLedgerRead
  have alone : ∀ scalar ∈ read.scalarReads, scalar.scalarReads = [scalar] := by
    intro scalar member
    unfold Impact.Read.scalarReads at member ⊢
    split at member
    · next bare =>
      rw [List.mem_singleton.mp member]
      simp [bare]
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      rfl
  refine Step.chain (Step.each (parts := scalarParts) (fun scalar member before after run => ?_)
    (fun scalar => ?_) scalars) fun _ _ => step_constraints fab defaults
  · obtain ⟨first, guarded, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨fit, rfl⟩ := same_some guarded
    obtain ⟨bound, elements, whole⟩ := Option.bind_eq_some_iff.mp run
    refine Step.chain (step_activity fab fit) fun active paired => ?_
    refine (Step.know (fact := fun _ state => ∀ binding ∈ scalar.bindings,
        Typed binding.2 ("%input_" ++ binding.1) state)
      (Step.each (parts := fun _ => []) (fun binding _ before after run =>
      (step_binding scalar.name active paired run).weaken fun _ _ held => held.1)
        (fun binding => ?_) elements)
      (fun _ state _ _ => (loop_learns
        (fact := fun binding : String × Ty => Typed binding.2 ("%input_" ++ binding.1))
          ?goes ?adds ?keeps ?learnt scalar.bindings state).2)
        (fun _ _ _ held grows binding inside => (held binding inside).grows grows)
          fun _ _ => ?_).weaken (fun _ _ held => held) (by exact List.subset_append_right _ _)
    case goes => exact fun _ => Yields.bind fun _ => .pure
    case adds =>
      rintro ⟨name, ty⟩
      refine ReuseAdds.adds_bind ?_ fun _ => ReuseAdds.adds_pure _
      split <;> adds
    case keeps => exact fun _ _ _ held grows => held.grows grows
    case learnt =>
      rintro ⟨name, ty⟩ state
      cases ty with
      | uint maximum =>
        exact .unsigned (fun narrow => small_constrained narrow _ _)
          fun width some_ fits bound => chunk_constrained some_ fits bound _ _
      | bool => exact .flag (bit_constrained _ _)
      | _ => exact .silent (by simp)
    · exact ⟨Yields.bind fun _ => .pure, Yields.bind fun _ => .pure⟩
    · unfold wholeScope at whole
      unfold wholeSelects
      cases typed : scalar.ty with
      | bytes length =>
        simp only [typed] at whole ⊢
        split at whole
        · next fit =>
          cases whole
          exact (((step_chunks fab typed (alone scalar member) fit).weaken
            fun _ _ held => held.2.1).chain fun _ _ => Step.pure fun _ _ _ => trivial).weaken
            (fun _ _ held => held) (by simp)
        · cases whole
      | jubjubPoint =>
        simp only [typed] at whole ⊢
        split at whole
        · next fit =>
          cases whole
          exact step_point fab fit
        · cases whole
      | _ =>
        simp only [typed] at whole ⊢
        cases whole
        exact Step.pure fun _ _ _ => trivial
  · constructor <;> refine Yields.bind fun _ => Yields.bind fun _ => Yields.bind fun _ => ?_ <;>
      split
    · exact Yields.bind fun _ => Yields.bind fun _ => Yields.bind fun _ =>
        Yields.bind fun _ => .pure
    · exact .pure
    · exact Yields.bind fun _ => Yields.bind fun _ => Yields.bind fun _ =>
        Yields.bind fun _ => .pure
    · exact .pure

/-- Name one value of the circuit part of a ledger call. -/
theorem step_output {output : Output} (run : outputScope caps before output = some after) :
    Step layout before after context [outputPart output]
      (match (generalizing := false) output with
        | {name, ty := .bytes _, value, ..} => do
          let value ← lowerBytes value
          insertByteAlias name value
          Pure.pure (ForInStep.yield PUnit.unit)
        | {name, ty := .opaqueBytes, value, ..} => do
          let value ← lowerOpaqueBytes value
          insertAlias name value
          Pure.pure (ForInStep.yield PUnit.unit)
        | {name, ty := .opaqueString, value, ..} => do
          let value ← lowerOpaqueString value
          insertAlias name value
          Pure.pure (ForInStep.yield PUnit.unit)
        | {name, value, ..} => do
          let value ← lowerExpr value
          insertAlias name value
          Pure.pure (ForInStep.yield PUnit.unit))
      (match (generalizing := false) output with
        | {name, ty := .bytes _, value, ..} => do
          let value ← ReuseFree.lowerBytes value
          insertByteAlias name value
          Pure.pure (ForInStep.yield PUnit.unit)
        | {name, ty := .opaqueBytes, value, ..} => do
          let value ← ReuseFree.lowerOpaqueBytes value
          insertAlias name value
          Pure.pure (ForInStep.yield PUnit.unit)
        | {name, ty := .opaqueString, value, ..} => do
          let value ← ReuseFree.lowerOpaqueString value
          insertAlias name value
          Pure.pure (ForInStep.yield PUnit.unit)
        | {name, value, ..} => do
          let value ← ReuseFree.lowerExpr value
          insertAlias name value
          Pure.pure (ForInStep.yield PUnit.unit)) := by
  obtain ⟨name, ty, value, span⟩ := output
  unfold outputScope at run
  split at run
  · next fit =>
    obtain rfl := Option.some.inj run
    have valid := fits_valid fit
    have goes : ∀ {after : TypeEnv} {context : Pairs → LowerState → Prop}
        {first other : StateM LowerState PUnit}, Step layout before after context [] first other →
          Step layout before after context [] (first >>= fun _ =>
            Pure.pure (ForInStep.yield PUnit.unit)) (other >>= fun _ =>
              Pure.pure (ForInStep.yield PUnit.unit)) := fun step =>
      step.chain fun _ _ => Step.pure fun _ _ _ => trivial
    have opaqueText : ∀ {ty : Ty} {value paired : String}, ty = .opaqueBytes ∨ ty = .opaqueString →
        Step layout before ((name, ty) :: before) (fun pairs state => alike pairs value paired ∧
          context pairs state) [] (insertAlias name value) (insertAlias name paired) :=
      fun plain => (Step.alias name (by rcases plain with rfl | rfl <;> simp)).weaken
        fun _ _ held => ⟨held.1, by rcases plain with rfl | rfl <;> exact .silent (by simp)⟩
    cases ty with
    | bytes length =>
      exact Step.know (fact := fun value state => Holds state length value) (others := [])
        (Step.lower (part := .bytes value) valid (still_lowerBytes _)
          (twin_lowerBytes fab valid) fun _ => rfl)
        (fun _ _ here _ => narrow_bytes fab value valid here)
        (fun _ _ _ held grows => held.grows grows)
        fun _ _ => goes ((Step.byteAlias name length).weaken fun _ _ held => ⟨held.1, held.2.1⟩)
    | opaqueBytes =>
      exact Step.chain (others := []) (Step.lower (part := .opaqueBytes value) valid
        (still_lowerOpaqueBytes _) (twin_lowerOpaqueBytes fab valid) fun _ => rfl)
          fun _ _ => goes (opaqueText (.inl rfl))
    | opaqueString =>
      exact Step.chain (others := []) (Step.lower (part := .opaqueString value) valid
        (still_lowerOpaqueString _) (twin_lowerOpaqueString fab valid) fun _ => rfl)
          fun _ _ => goes (opaqueText (.inr rfl))
    | _ =>
      exact Step.know (fact := Typed _) (others := [])
        (Step.lower (part := .value value) valid (still_lowerExpr _) (twin_lowerExpr fab valid)
          fun _ => rfl)
        (fun _ _ here _ => typed_expression fab value valid here)
        (fun _ _ _ held grows => held.grows grows)
        fun _ _ => goes ((Step.alias name (by simp)).weaken fun _ _ held => ⟨held.1, held.2.1⟩)
  · cases run

theorem step_aliases {entry : Entrypoint}
    (run : entry.circuit.outputs.foldlM (outputScope caps) before = some after) :
    Step layout before after context
      (entry.circuit.outputs.map fun output => outputPart output)
      (lowerEntrypointAliases entry) (ReuseFree.lowerEntrypointAliases entry) := by
  unfold lowerEntrypointAliases ReuseFree.lowerEntrypointAliases
  refine Step.done ((Step.each (parts := fun output => [outputPart output])
    (fun output _ before after run => step_output fab run) (fun output => ?_) run).weaken
      (fun _ _ held => held) (by
        intro part member
        simpa [List.mem_flatMap, eq_comm] using member))
  constructor <;> split <;> exact Yields.bind fun _ => Yields.bind fun _ => .pure

theorem step_reads {entry : Entrypoint} {plan : Impact.Plan}
    (run : (plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).foldlM
      (readScope caps) before = some after) :
    Step layout before after context
      ((plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs)).flatMap readParts)
      (lowerLedgerReads entry plan) (ReuseFree.lowerLedgerReads entry plan) := by
  unfold lowerLedgerReads ReuseFree.lowerLedgerReads
  exact Step.done (Step.each (fun read _ before after run =>
    ((step_ledgerRead fab run).chain fun _ _ => Step.pure fun _ _ _ => trivial).weaken
      (fun _ _ held => held) (by simp)) (fun _ => ⟨Yields.bind fun _ => .pure,
        Yields.bind fun _ => .pure⟩) run)

/-- Show one group of fields under a guard. -/
theorem step_guarded {guard : Expr .bool} (valid : guard.validate caps env = .ok ())
    (values others : List String) : Step layout env env (Many values others) [.value guard]
      (bindPublicGuarded guard values) (ReuseFree.bindPublicGuarded guard others) := by
  unfold bindPublicGuarded ReuseFree.bindPublicGuarded
  refine Step.chain (others := []) (Step.lower (part := .value guard) valid (still_lowerExpr _)
    (twin_lowerExpr fab valid) fun _ => rfl) fun text paired => Step.still (still_emit _ _) ?_
  exact Twin.anywhere (Twin.emitted fun _ _ held =>
    .cons (.text held.1) (.cons (.list held.2) .nil))

theorem step_operations {plan : Impact.Plan} (aligned : plan.Aligned) (checked : plan.checkOperands = .ok ())
    (run : plan.operations.zipIdx.foldlM (operationScope caps plan) before = some after) :
    Step layout before after context (plan.operations.zipIdx.flatMap (operationParts plan))
      (lowerLedgerOperations plan) (ReuseFree.lowerLedgerOperations plan) := by
  unfold lowerLedgerOperations ReuseFree.lowerLedgerOperations
  simp only [ite_eq_left aligned, checked]
  refine Step.done (Step.each (fun item _ before after run => ?_) (fun _ =>
    ⟨Yields.bind fun _ => .pure, Yields.bind fun _ => .pure⟩) run)
  obtain ⟨operation, index⟩ := item
  obtain ⟨fit, rfl⟩ := same_some run
  have loop : operation.fieldGroups.foldlM (same fun env fields =>
      fits caps env (activity plan index) && fields.all (fits caps env)) before = some before :=
    same_all fun fields member => by
      simp only [Bool.and_eq_true] at fit ⊢
      exact ⟨fit.1, List.all_eq_true.mp fit.2 fields member⟩
  refine (Step.chain (Step.each (parts := fun fields : List Impact.Scalar =>
    fields.map (fun field => .value field) ++ [.value (activity plan index)])
    (fun fields _ before after run => ?_)
    (fun _ => ⟨Yields.bind fun _ => Yields.bind fun _ => .pure,
      Yields.bind fun _ => Yields.bind fun _ => .pure⟩) loop) fun _ _ =>
        Step.pure fun _ _ _ => trivial).weaken (fun _ _ held => held) (by simp [operationParts])
  obtain ⟨both, rfl⟩ := same_some run
  obtain ⟨guarded, fit⟩ := Bool.and_eq_true_iff.mp both
  refine (Step.chain (Step.mapEach (step := lowerExpr) (other := ReuseFree.lowerExpr)
    (items := fields) (parts := fun field : Impact.Scalar => [.value field])
    fun field member context => ?_) fun values others => Step.chain ((step_guarded fab
      (fits_valid guarded) values others).weaken fun _ _ held => held.1) fun _ _ =>
        Step.pure (first := ForInStep.yield PUnit.unit) (second := ForInStep.yield PUnit.unit)
          fun _ _ _ => trivial).weaken (parts := fields.flatMap (fun field => [.value field]) ++
            ([.value (activity plan index)] ++ [])) (fun _ _ held => held) (by
            intro part member
            simpa [List.mem_flatMap, eq_comm] using member)
  have valid := fits_valid (List.all_eq_true.mp fit field member)
  exact Step.lower (part := .value field) valid (still_lowerExpr _) (twin_lowerExpr fab valid)
    fun _ => rfl

theorem step_returns (jubjub : caps.jubjub = true) (foreign_ : caps.foreignValues = true)
    {outputs : List Output} (run : outputs.foldlM (returnScope caps) before = some after) :
    Step layout before after context (outputs.flatMap returnParts) (lowerReturnFields outputs)
      (ReuseFree.lowerReturnFields outputs) := by
  obtain ⟨rfl, all⟩ := all_same run
  have valid := fun output member => fits_valid (all output member)
  intro one two pairs bound matched holds
  obtain ⟨more, subset, final, grows, done, result, _⟩ := Step.still (still_returnFields outputs)
    (twin_returnFields fab fun output member => ⟨valid output member,
      return_fields caps jubjub foreign_ _ (valid output member)⟩) one two pairs bound matched holds
  refine ⟨more, subset, final, grows, done, result, fun part member => ?_⟩
  obtain ⟨output, inside, listed⟩ := List.mem_flatMap.mp member
  obtain ⟨field, found, rfl⟩ := List.mem_map.mp listed
  obtain ⟨state, here, ⟨caps, checked⟩, rows⟩ := (return_sites fab jubjub foreign_
    (values := []) bound.toHere valid (.refl _)).2 output inside field found
  exact ⟨before, state, caps, here, checked, rows⟩

end Steps

section Call

theorem constraint_scope {span : SourceSpan} {conditions : List (Expr .bool)}
    (valid : validateConstraints caps env span conditions = .ok ()) :
    conditions.foldlM (constraintScope caps) env = some env :=
  same_all fun condition member => by
    simp [fits, constraints_valid valid condition member, Except.toOption]

theorem types_known {name : String} : ∀ {inputs : List Input}, name ∈ inputs.map (·.name) →
    ((types inputs).lookup name).isSome = true
  | [], member => nomatch member
  | input :: rest, member => by
    show (List.lookup name ((input.name, input.ty) :: types rest)).isSome = true
    rw [lookup_cons]
    split
    · rfl
    · next other =>
      exact types_known ((List.mem_cons.mp member).resolve_left fun same => by simp [same] at other)

/-- A ledger call reads its inputs, and only they are in scope then. -/
theorem entrypoint_inputs {entry : Entrypoint}
    (distinct : (entry.circuit.inputs.map (·.name)).Nodup) :
    Bound layout (types entry.circuit.inputs) ((lowerEntrypointInputs entry).run {}).2 := by
  obtain ⟨traced, lowered⟩ := lowered_inputs (layout := layout)
    (step := fun input => lowerByteInput input (entry.callInputs.contains input.name))
    (rest := entry.circuit.inputs) (done := []) (fun input => keeps_byteInput input _)
    (fun input _ traced => byteInput_entered input _ traced) (Traced.empty layout)
    ⟨by simp, by simp, by simp⟩ (by simpa using distinct)
  refine ⟨⟨traced, lowered.scoped⟩, fun aliased member => ?_⟩
  exact types_known (lowered.names aliased.1 aliased.2 member)

/-- The lowering of a ledger call and its copy without reuse, step by step. -/
theorem call_step (fab : FabLayouts layout) {other : Capabilities}
    (jubjub : caps.jubjub = true) (foreign_ : caps.foreignValues = true) {entry : Entrypoint}
    {plan : Impact.Plan} (valid : entry.circuit.validate other = .ok ())
    (aligned : plan.Aligned) (checked : plan.checkOperands = .ok ()) (inScope : wellScoped caps entry plan = true) :
    let final := ((lowerEntrypointBody entry plan).run {}).2
    (∃ pairs, Matched layout pairs final ((ReuseFree.lowerEntrypointBody entry plan).run {}).2) ∧
      ∀ part ∈ callParts entry plan, Visited layout final part := by
  obtain ⟨distinct, conditions, _⟩ := circuit_checks valid
  obtain ⟨last, run⟩ := Option.isSome_iff_exists.mp inScope
  obtain ⟨first, outputs, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨second, reads, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨third, guards, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨fourth, operations, returned⟩ := Option.bind_eq_some_iff.mp run
  have inputs : Twin layout Anywhere Nothing (lowerEntrypointInputs entry)
      (ReuseFree.lowerEntrypointInputs entry) := by
    unfold lowerEntrypointInputs ReuseFree.lowerEntrypointInputs
    exact Twin.forSame _ fun input _ => twin_byteInput input _
  obtain ⟨pairs, _, _, _, matched, _⟩ := inputs {} {} [] trivial (Traced.empty layout) matched_empty
    fun _ _ _ _ => trivial
  have rest := Step.chain (context := Nothing) (step_constraints fab (constraint_scope conditions))
    fun _ _ => Step.chain (step_aliases fab outputs) fun _ _ => Step.chain (step_reads fab reads)
      fun _ _ => Step.chain (step_constraints fab guards) fun _ _ => Step.chain
        (step_operations fab aligned checked operations) fun _ _ => (Step.chain (step_returns fab jubjub foreign_
          returned) fun values others => Step.still (still_emit "output" [("vals", toJson values)])
            (Twin.anywhere (Twin.emitted (second := [("vals", toJson others)]) fun _ _ held =>
              .cons (.list held.1) .nil))).weaken (fewer := entry.returns.flatMap returnParts)
                (fun _ _ held => held) (by simp)
  obtain ⟨more, _, _, _, done, _, seen⟩ := rest _ _ pairs (entrypoint_inputs distinct) matched
    fun _ _ _ _ => trivial
  exact ⟨⟨more, done⟩, seen⟩

/-- One theorem for every reuse at once in a ledger call. When the call's
expressions are in scope where they are lowered, its accepted ordinary build and
the build in which no row, opened point or gate is reused accept the same source
inputs and show the same input stream, transcript and returned values. -/
theorem entrypoint_unshared {state : List StateDecl} {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry ShippedRewrites.defaultRewrites = .ok program) :
    ∃ plan rows, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.arrayField program "instructions" = .ok rows ∧
      (wellScoped .crypto (Passes.pruneEntrypoint entry) plan = true →
        ∀ evaluate, Lawful evaluate → RangeRule evaluate → Unshared evaluate rows.toList
          ((ReuseFree.lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run
            {}).2.instructions.toList) := by
  obtain ⟨plan, planned, rows, traced, clean⟩ := entrypoint_shipped accepted
  refine ⟨plan, _, planned, rows, fun inScope evaluate lawful range => ?_⟩
  obtain ⟨⟨_, matched⟩, _⟩ := call_step fabLayouts rfl rfl
    (GenericStateEffectValidation.lowerLedger_circuit_validated_source state _ plan planned)
    (Impact.lowerLedger_aligned planned) (Impact.lowerLedger_operands planned) inScope
  exact (same_unshared (passes_same range traced.built).1).trans
    ((matched.behaves.resolve_left clean).unshared lawful)

/-- Every expression such a call lowers is lowered where it is valid and in
scope, on the way to the rows that ship. -/
theorem entrypoint_visits {state : List StateDecl} {entry : Entrypoint} {plan : Impact.Plan}
    (planned : Impact.lowerLedger state entry = .ok plan)
    (inScope : wellScoped .crypto entry plan = true) :
    ∀ part ∈ callParts entry plan,
      Visited fabLayout ((lowerEntrypointBody entry plan).run {}).2 part :=
  (call_step fabLayouts rfl rfl
    (GenericStateEffectValidation.lowerLedger_circuit_validated_source state _ plan planned)
      (Impact.lowerLedger_aligned planned) (Impact.lowerLedger_operands planned) inScope).2

end Call

end Noctium.Verification.ReuseTwin
