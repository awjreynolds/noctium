import Noctium.Verification.HelperSymbolic

/-! A finished symbolic run of a helper program describes its concrete runs. -/

namespace Noctium.Verification.HelperSimulation

open Helpers HelperSource HelperSymbolic

section

variable {model : Model} {path : Path} {α β γ δ : Type}

abbrev actual (model : Model) : Machine Run Nat := concrete model.hash model.values

/-- The value a symbolic value stands for. -/
abbrev valueOf (model : Model) : Val Sym → Val Nat := Val.map (Sym.denote model)

def environmentOf (model : Model) (env : List (String × Val Sym)) : List (String × Val Nat) :=
  env.map fun binding => (binding.1, valueOf model binding.2)

theorem Sim.ite {meaning : β → α} {condition : Prop} [Decidable condition] {yes no : Run α}
    {yes' no' : SymRun β} (whenTrue : condition → Sim model path meaning yes yes')
    (whenFalse : ¬ condition → Sim model path meaning no no') :
    Sim model path meaning (if condition then yes else no) (if condition then yes' else no') := by
  split
  · exact whenTrue ‹_›
  · exact whenFalse ‹_›

theorem Sim.some {meaning : β → α} {concrete : Run α} {symbolic : SymRun β}
    (sim : Sim model path meaning concrete symbolic) :
    Sim model path (Option.map meaning) (some <$> concrete) (some <$> symbolic) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact Sim.bind sim fun _ => Sim.pure rfl

/-- Choose an arm by a condition that both runs evaluate. -/
theorem Sim.choose (holds : Holds model path) {meaning : β → α} {condition : Sym}
    {yes no : Run α} {yes' no' : SymRun β} (whenTrue : Sim model path meaning yes yes')
    (whenFalse : Sim model path meaning no no') :
    Sim model path meaning
      ((actual model).choose (condition.denote model) >>= fun answer => if answer then yes else no)
      (symbolic.choose condition >>= fun answer => if answer then yes' else no') := by
  refine Sim.bind (choose_sim holds condition) fun answer => ?_
  cases answer <;> assumption

theorem mapM_sim {meaning : β → α} {input : δ → γ} {step : γ → Run α} {step' : δ → SymRun β}
    (steps : ∀ item, Sim model path meaning (step (input item)) (step' item)) (items : List δ) :
    Sim model path (List.map meaning) ((items.map input).mapM step) (items.mapM step') := by
  induction items with
  | nil => exact Sim.pure rfl
  | cons item rest ih =>
    simp only [List.map_cons, List.mapM_cons]
    exact Sim.bind (steps item) fun _ => Sim.bind ih fun _ => Sim.pure rfl

theorem mapM_each_sim {meaning : β → α} {step : γ → Run α} {step' : γ → SymRun β}
    (steps : ∀ item, Sim model path meaning (step item) (step' item)) (items : List γ) :
    Sim model path (List.map meaning) (items.mapM step) (items.mapM step') := by
  simpa using mapM_sim (input := id) steps items

theorem foldlM_sim {meaning : β → α} {step : α → γ → Run α} {step' : β → γ → SymRun β}
    (steps : ∀ value item, Sim model path meaning (step (meaning value) item) (step' value item))
    (items : List γ) (start : β) :
    Sim model path meaning (items.foldlM step (meaning start)) (items.foldlM step' start) := by
  induction items generalizing start with
  | nil => exact Sim.pure rfl
  | cons item rest ih =>
    simp only [List.foldlM_cons]
    exact Sim.bind (steps start item) fun value => ih value

theorem forM_sim {input : δ → γ} {step : γ → Run PUnit} {step' : δ → SymRun PUnit}
    (steps : ∀ item, Sim model path id (step (input item)) (step' item)) (items : List δ) :
    Sim model path id ((items.map input).forM step) (items.forM step') := by
  induction items with
  | nil => exact Sim.pure rfl
  | cons item rest ih =>
    simp only [List.map_cons]
    exact Sim.bind (steps item) fun _ => ih

theorem forEach_sim {step : γ → Run PUnit} {step' : γ → SymRun PUnit}
    (steps : ∀ item, Sim model path id (step item) (step' item)) (items : List γ) :
    Sim model path id (items.forM step) (items.forM step') := by
  simpa using forM_sim (input := id) steps items

/-! ### Steps -/

theorem poseidon_sim (holds : Holds model path) (domain : Nat) (left right : Sym) :
    Sim model path (Sym.denote model)
      ((actual model).poseidon domain (left.denote model) (right.denote model))
      (symbolic.poseidon domain left right) :=
  attempt_sim holds (.hash · domain left right)
    (hashValue model.hash domain (left.denote model) (right.denote model)) _ _
    fun _ => by rw [Sym.denote]

theorem boolean_sim (holds : Holds model path) (value : Sym) :
    Sim model path (Sym.denote model) ((actual model).boolean (value.denote model))
      (symbolic.boolean value) := by
  intro state
  have symbolicStep : symbolic.boolean value path state =
      if atMost path value 1 then .ok (value, state) else .ok (.boolean value, state) := by
    change (if atMost path value 1 then pure value else pure (Sym.boolean value) : SymRun Sym)
      path state = _
    split <;> rfl
  rw [symbolicStep]
  by_cases small : atMost path value 1 = true
  · simp only [small, ite_true]
    have small := atMost_sound holds small
    refine congrArg (fun number => Except.ok (number, state.denote model)) ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with known | known <;> simp [known, bit]
  · simp only [small]
    change _ = Except.ok (_, _)
    rw [Sym.denote]
    rfl

private theorem read_sim (holds : Holds model path) (find : LedgerState → Option Nat)
    (step : Bool → SymState → Sym) (message message' : String)
    (denoted : ∀ ok state, (step ok state).denote model = probe ok (find (state.denote model))) :
    Sim model path (Sym.denote model)
      (get >>= fun state => orFail (find state) message : Run Nat)
      (get >>= fun state => attempt (step · state) message') :=
  Sim.bind get_sim fun state => attempt_sim holds _ _ _ _ fun ok => denoted ok state

private theorem write_sim (holds : Holds model path) (allowed : LedgerState → Bool)
    (update : LedgerState → LedgerState) (condition : SymState → Sym) (next : SymState → SymState)
    (message : String)
    (asked : ∀ state, (condition state).denote model = bit (allowed (state.denote model)))
    (updated : ∀ state, (next state).denote model = update (state.denote model)) :
    Sim model path id
      (get >>= fun state =>
        if allowed state then modify update else throw (.failed message) : Run Unit)
      (get >>= fun state => decideCondition (condition state) >>= fun answer =>
        if answer then set (next state) else throw (.fault (.failed message))) := by
  intro state
  have decided := decide_sim holds (condition state) state
  rw [asked, bit_ne_zero] at decided
  have concreteStep : (get >>= fun state =>
      if allowed state then modify update else throw (.failed message) : Run Unit)
        (state.denote model) = if allowed (state.denote model) then
          .ok ((), update (state.denote model)) else .error (.failed message) := by
    change (if allowed (state.denote model) then modify update
      else throw (.failed message) : Run Unit) (state.denote model) = _
    split <;> rfl
  have symbolicStep : (get >>= fun state => decideCondition (condition state) >>= fun answer =>
      if answer then set (next state) else throw (.fault (.failed message)) : SymRun PUnit)
        path state = (decideCondition (condition state) path state).bind fun result =>
          if result.1 then .ok (⟨⟩, next state) else .error (.fault (.failed message)) := by
    change (decideCondition (condition state) path state).bind (fun result =>
      (if result.1 then set (next state) else throw (.fault (.failed message)) : SymRun PUnit)
        path result.2) = _
    congr 1
    funext result
    split <;> rfl
  rw [concreteStep, symbolicStep]
  cases ran : decideCondition (condition state) path state with
  | error stop =>
    simp only [ran] at decided
    cases stop with
    | need => trivial
    | fault fault =>
      cases fault with
      | unsupported => trivial
      | failed =>
        obtain ⟨_, impossible⟩ := decided
        cases impossible
  | ok result =>
    simp only [ran] at decided
    obtain ⟨answer, _⟩ := result
    injection decided with pair
    injection pair with answered _
    simp only [id] at answered
    subst answered
    simp only [Except.bind]
    cases allowed (state.denote model) with
    | false => exact ⟨message, rfl⟩
    | true => simp [updated]

theorem readCell_sim (holds : Holds model path) (name : String) (ty : Ty) :
    Sim model path (Sym.denote model) ((actual model).readCell name ty)
      (symbolic.readCell name ty) :=
  read_sim holds (cellValue · name ty) (.cell · name ty ·) _ _ fun _ _ => by rw [Sym.denote]

theorem readMap_sim (holds : Holds model path) (name : String) (keyTy valueTy : Ty) (key : Sym) :
    Sim model path (Sym.denote model)
      ((actual model).readMap name keyTy valueTy (key.denote model))
      (symbolic.readMap name keyTy valueTy key) :=
  read_sim holds (mapValue · name keyTy valueTy (key.denote model))
    (.map · name keyTy valueTy key ·) _ _ fun _ _ => by rw [Sym.denote]

theorem readMember_sim (holds : Holds model path) (name : String) (keyTy valueTy : Ty)
    (key : Sym) :
    Sim model path (Sym.denote model)
      ((actual model).readMember name keyTy valueTy (key.denote model))
      (symbolic.readMember name keyTy valueTy key) :=
  read_sim holds (mapMember · name keyTy valueTy (key.denote model))
    (.member · name keyTy valueTy key ·) _ _ fun _ _ => by rw [Sym.denote]

theorem writeCell_sim (holds : Holds model path) (name : String) (ty : Ty) (value : Sym) :
    Sim model path id ((actual model).writeCell name ty (value.denote model))
      (symbolic.writeCell name ty value) :=
  write_sim holds (HelperSource.cellWritable · name ty)
    (HelperSource.setCell · name ty (value.denote model)) (.cellWritable name ty ·)
    (.setCell name ty value ·) _ (fun _ => by rw [Sym.denote]) fun _ => by rw [SymState.denote]

theorem writeMap_sim (holds : Holds model path) (name : String) (keyTy valueTy : Ty)
    (key value : Sym) :
    Sim model path id
      ((actual model).writeMap name keyTy valueTy (key.denote model) (value.denote model))
      (symbolic.writeMap name keyTy valueTy key value) :=
  write_sim holds (HelperSource.mapWritable · name keyTy valueTy)
    (HelperSource.setMap · name keyTy valueTy (key.denote model) (value.denote model))
    (.mapWritable name keyTy valueTy ·) (.setMap name keyTy valueTy key value ·) _
    (fun _ => by rw [Sym.denote]) fun _ => by rw [SymState.denote]

/-! ### Value operations -/

theorem op_denote (op : Op) (left right : Sym) :
    (actual model).op op (left.denote model) (right.denote model) =
      (symbolic.op op left right).denote model :=
  (constantFold_denote model op left right).symm

theorem constant_denote (value : Nat) :
    (actual model).constant value = (symbolic.constant value).denote model := by
  simp [concrete, symbolic, Sym.denote]

theorem input_denote (name : String) (ty : Ty) :
    (actual model).input name ty = (symbolic.input name ty).denote model := by
  simp [concrete, symbolic, Sym.denote]

theorem require_sim (holds : Holds model path) (condition : Sym) (message : String) :
    Sim model path id (require (actual model) (condition.denote model) message)
      (require symbolic condition message) :=
  Sim.choose holds (Sim.pure rfl) Sim.failed

theorem bounded_sim (holds : Holds model path) (value : Sym) (maximum : Nat) :
    Sim model path id (bounded (actual model) (value.denote model) maximum)
      (bounded symbolic value maximum) := by
  unfold bounded
  rw [constant_denote, op_denote]
  exact require_sim holds _ _

theorem convert_sim (holds : Holds model path) (value : Sym) (target : Ty) :
    Sim model path (Sym.denote model) (convert (actual model) (value.denote model) target)
      (convert symbolic value target) := by
  cases target with
  | native => exact Sim.pure rfl
  | bool => exact boolean_sim holds value
  | uint maximum =>
    simp only [convert]
    refine Sim.ite (fun _ => ?_) fun _ => ?_
    · exact Sim.bind (bounded_sim holds value maximum) fun _ => Sim.pure rfl
    · exact Sim.unsupported
  | _ => exact Sim.unsupported

theorem coerce_sim (value : Val Sym) (target : ResultType) :
    Sim model path (valueOf model) (coerce (actual model) (valueOf model value) target)
      (coerce symbolic value target) := by
  unfold coerce
  rw [Val.type_map]
  refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
  cases value <;> cases target <;> first
    | exact Sim.pure rfl
    | exact Sim.unsupported
    | exact Sim.ite (fun _ => Sim.pure rfl) fun _ => Sim.unsupported

theorem number_sim (value : Val Sym) (ty : Ty) :
    Sim model path (Sym.denote model) (number (actual model) (valueOf model value) ty)
      (number symbolic value ty) := by
  refine Sim.bind (coerce_sim value (.scalar ty)) fun value => ?_
  cases value with
  | scalar => exact Sim.pure rfl
  | _ => exact Sim.unsupported

theorem lift_sim {ε : Type} (result : Except ε α) (message : String) :
    Sim model path id (lift (actual model) result message) (lift symbolic result message) := by
  cases result with
  | ok => exact Sim.pure rfl
  | error => exact Sim.unsupported

theorem common_sim (left right : ResultType) :
    Sim model path id (common (actual model) left right) (common symbolic left right) := by
  unfold common
  split
  · exact Sim.pure rfl
  · exact Sim.unsupported

/-! ### Aggregates -/

abbrev leavesOf (model : Model) : List Sym → List Nat := List.map (Sym.denote model)

theorem admit_sim (holds : Holds model path) (fuel : Nat) (layout : Types.Layout)
    (leaves : List Sym) :
    Sim model path (leavesOf model) (admit (actual model) fuel layout (leavesOf model leaves))
      (admit symbolic fuel layout leaves) := by
  induction fuel generalizing layout leaves with
  | zero => exact Sim.unsupported
  | succ fuel ih =>
    cases layout with
    | unit => exact Sim.pure rfl
    | «opaque» => exact Sim.unsupported
    | curve => exact Sim.unsupported
    | scalar leaf =>
      cases leaves with
      | nil => cases leaf <;> exact Sim.unsupported
      | cons value rest =>
        cases leaf with
        | nativeField => exact Sim.pure rfl
        | booleanField => exact Sim.bind (bounded_sim holds value 1) fun _ => Sim.pure rfl
        | boundedUnsignedField maximum =>
          exact Sim.bind (bounded_sim holds value maximum) fun _ => Sim.pure rfl
        | _ => exact Sim.unsupported
    | tuple items => exact foldlM_sim (fun rest item => ih item rest) items leaves
    | «structure» _ fields => exact foldlM_sim (fun rest field => ih field.2 rest) fields leaves
    | vector length element =>
      exact foldlM_sim (fun rest _ => ih element rest) (List.range length) leaves
    | bytes length leaf =>
      cases leaf with
      | byteField =>
        simp only [admit, List.length_map]
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        rw [← List.map_take, ← List.map_drop]
        exact Sim.bind (forM_sim (fun value => bounded_sim holds value 255) _) fun _ =>
          Sim.pure rfl
      | _ => exact Sim.unsupported
    | enumeration _ tag maximum payloadLeaves padding variants =>
      cases leaves with
      | nil => exact Sim.unsupported
      | cons tag rest =>
        simp only [admit, List.map_cons, List.length_map]
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        rw [← List.map_take, ← List.map_drop]
        refine Sim.bind (bounded_sim holds tag maximum) fun _ => ?_
        refine Sim.bind (meaning := id) ?_ fun _ => Sim.pure rfl
        refine forEach_sim (fun variant => ?_) _
        simp only [constant_denote, op_denote]
        refine Sim.choose holds ?_ (Sim.pure rfl)
        refine Sim.bind (foldlM_sim (fun rest field => ih field.2 rest) _ _) fun padding => ?_
        refine forM_sim (fun value => ?_) padding
        rw [op_denote]
        exact require_sim holds _ _

theorem admitAll_sim (holds : Holds model path) (type : Types.CompiledType) (leaves : List Sym) :
    Sim model path id (admitAll (actual model) type (leavesOf model leaves))
      (admitAll symbolic type leaves) := by
  refine Sim.bind (admit_sim holds _ _ leaves) fun rest => ?_
  cases rest with
  | nil => exact Sim.pure rfl
  | cons => exact Sim.unsupported

theorem compiled_sim (program : Program) (type : Types.CompositeType) :
    Sim model path id (compiled (actual model) program type) (compiled symbolic program type) :=
  lift_sim _ _

theorem component_sim (type : Types.CompositeType) (leaves : List Sym) :
    Sim model path (valueOf model) (component (actual model) type (leavesOf model leaves))
      (component symbolic type leaves) := by
  unfold component
  cases resultTypeOfComposite type with
  | unit => exact Sim.pure rfl
  | composite => exact Sim.pure rfl
  | scalar ty =>
    match leaves with
    | [] | _ :: _ :: _ => exact Sim.unsupported
    | [value] => exact Sim.ite (fun _ => Sim.pure rfl) fun _ => Sim.unsupported

theorem inVariant_sim (holds : Holds model path) (layout : Types.Layout) (leaves : List Sym)
    (variant : String) :
    Sim model path id (inVariant (actual model) layout (leavesOf model leaves) variant)
      (inVariant symbolic layout leaves variant) := by
  cases layout with
  | enumeration id tag maximum payloadLeaves padding variants =>
    cases leaves with
    | nil => exact Sim.unsupported
    | cons tag rest =>
      simp only [inVariant, List.map_cons]
      split
      · rw [constant_denote, op_denote]
        exact require_sim holds _ _
      · exact Sim.unsupported
  | _ => exact Sim.unsupported

theorem project_sim (holds : Holds model path) (program : Program) (span : SourceSpan)
    (parent : Types.CompositeType) (leaves : List Sym) (projection : Types.Projection) :
    Sim model path (valueOf model)
      (project (actual model) program span parent (leavesOf model leaves) projection)
      (project symbolic program span parent leaves projection) := by
  unfold project
  refine Sim.bind (lift_sim _ _) fun selected => ?_
  refine Sim.bind (compiled_sim program parent) fun type => ?_
  refine Sim.bind (lift_sim _ _) fun slice => ?_
  simp only [id, ← List.map_drop, ← List.map_take]
  cases projection with
  | enumField variant name =>
    exact Sim.bind (inVariant_sim holds _ _ _) fun _ => component_sim _ _
  | _ => exact component_sim _ _

theorem pick_sim (holds : Holds model path) (width : Nat) (leaves : List Sym) (index : Sym)
    (later position : Nat) :
    Sim model path (leavesOf model)
      (pick (actual model) width (leavesOf model leaves) (index.denote model) later position)
      (pick symbolic width leaves index later position) := by
  induction later generalizing position with
  | zero =>
    simp only [pick, ← List.map_drop, ← List.map_take]
    exact Sim.pure rfl
  | succ later ih =>
    simp only [pick, ← List.map_drop, ← List.map_take]
    rw [constant_denote, op_denote]
    exact Sim.choose holds (Sim.pure rfl) (ih (position + 1))

theorem conjunction_denote (conditions : List Sym) :
    conjunction (actual model) (leavesOf model conditions) =
      (conjunction symbolic conditions).denote model := by
  cases conditions with
  | nil => exact constant_denote 1
  | cons first rest =>
    simp only [conjunction, List.map_cons]
    induction rest generalizing first with
    | nil => rfl
    | cons next rest ih =>
      simp only [List.map_cons, List.foldl_cons, op_denote]
      exact ih _

theorem binary_sim (holds : Holds model path) (op : ScalarPolicy.Binary) (left right : Val Sym) :
    Sim model path (valueOf model)
      (binary (actual model) op (valueOf model left) (valueOf model right))
      (binary symbolic op left right) := by
  unfold binary
  split
  · next a x b y l r =>
    cases left <;> cases l
    cases right <;> cases r
    simp only [op_denote]
    refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
    refine Sim.ite (fun _ => ?_) fun _ => Sim.pure rfl
    exact Sim.bind (require_sim holds _ _) fun _ => Sim.pure rfl
  · next narrow =>
    have native : Sim model path (valueOf model)
        (do pure (.scalar .native ((actual model).op (.field op)
          (← number (actual model) (valueOf model left) .native)
          (← number (actual model) (valueOf model right) .native))))
        (do pure (.scalar .native (symbolic.op (.field op)
          (← number symbolic left .native) (← number symbolic right .native)))) := by
      refine Sim.bind (number_sim left .native) fun x => ?_
      refine Sim.bind (number_sim right .native) fun y => ?_
      exact Sim.pure (by rw [op_denote]; rfl)
    split
    · exact (narrow _ _ _ _ rfl rfl).elim
    · exact native

theorem equal_sim (program : Program) (span : SourceSpan) (left right : Val Sym) :
    Sim model path (valueOf model)
      (equal (actual model) program span (valueOf model left) (valueOf model right))
      (equal symbolic program span left right) := by
  have scalars : Sim model path (valueOf model)
      (do
        let .scalar ty ← common (actual model) (valueOf model left).type (valueOf model right).type
          | unsupported (actual model) "equality requires scalars or aggregates"
        pure (.scalar .bool ((actual model).op .eq
          (← number (actual model) (valueOf model left) ty)
          (← number (actual model) (valueOf model right) ty))))
      (do
        let .scalar ty ← common symbolic left.type right.type
          | unsupported symbolic "equality requires scalars or aggregates"
        pure (.scalar .bool (symbolic.op .eq (← number symbolic left ty)
          (← number symbolic right ty)))) := by
    rw [Val.type_map, Val.type_map]
    refine Sim.bind (common_sim _ _) fun type => ?_
    cases type with
    | scalar ty =>
      refine Sim.bind (number_sim left ty) fun x => ?_
      refine Sim.bind (number_sim right ty) fun y => ?_
      exact Sim.pure (by rw [op_denote]; rfl)
    | _ => exact Sim.unsupported
  cases left with
  | composite a xs =>
    cases right with
    | composite b ys =>
      simp only [equal, valueOf, Val.map]
      refine Sim.bind (lift_sim _ _) fun type => ?_
      simp only [List.length_map, id]
      refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
      refine Sim.pure ?_
      simp only [Val.map, ← conjunction_denote, List.zip_map, List.map_map]
      exact congrArg (fun equalities => Val.scalar .bool (conjunction (actual model) equalities))
        (List.map_congr_left fun pair _ => op_denote .eq pair.1 pair.2)
    | _ => exact scalars
  | _ => exact scalars

theorem iterate_sim {body : Nat → Run (Option (Val Nat))} {body' : Nat → SymRun (Option (Val Sym))}
    (steps : ∀ index, Sim model path (Option.map (valueOf model)) (body index) (body' index))
    (indices : List Nat) :
    Sim model path id (iterate (actual model) body indices) (iterate symbolic body' indices) := by
  induction indices with
  | nil => exact Sim.pure rfl
  | cons index rest ih =>
    refine Sim.bind (steps index) fun value => ?_
    cases value with
    | some => exact Sim.unsupported
    | none => exact ih

theorem bindParameters_sim (declaration : Declaration) (parameters : List Parameter)
    (values : List (Val Sym)) (env : List (String × Val Sym)) :
    Sim model path (environmentOf model)
      (bindParameters (actual model) declaration parameters (values.map (valueOf model))
        (environmentOf model env))
      (bindParameters symbolic declaration parameters values env) := by
  induction parameters generalizing values env with
  | nil =>
    cases values with
    | nil => exact Sim.pure rfl
    | cons => exact Sim.unsupported
  | cons parameter rest ih =>
    cases values with
    | nil => exact Sim.unsupported
    | cons value values =>
      refine Sim.bind (coerce_sim value _) fun value => ?_
      exact ih values ((parameter.name, value) :: env)

theorem lookup_environment (env : List (String × Val Sym)) (name : String) :
    (environmentOf model env).lookup name = (env.lookup name).map (valueOf model) := by
  induction env with
  | nil => rfl
  | cons binding rest ih =>
    simp only [environmentOf] at ih
    obtain ⟨bound, value⟩ := binding
    simp only [environmentOf, List.map_cons, List.lookup_cons, ih]
    cases name == bound <;> rfl

theorem types_environment (env : List (String × Val Sym)) :
    (environmentOf model env).map (fun binding => (binding.1, binding.2.type)) =
      env.map (fun binding => (binding.1, binding.2.type)) := by
  simp [environmentOf]

mutual

theorem term_sim (holds : Holds model path) (program : Program) (fuel scope : Nat)
    (env : List (String × Val Sym)) (span : SourceSpan) (value : Term) :
    Sim model path (valueOf model)
      (term (actual model) program fuel scope (environmentOf model env) span value)
      (term symbolic program fuel scope env span value) := by
  cases fuel with
  | zero => exact Sim.unsupported
  | succ fuel =>
    have run := term_sim holds program fuel scope env span
    have logic (op : Op) (left right : Term) : Sim model path (valueOf model)
        (do
          let left ← term (actual model) program fuel scope (environmentOf model env) span left
          let right ← term (actual model) program fuel scope (environmentOf model env) span right
          pure (.scalar .bool ((actual model).op op (← number (actual model) left .bool)
            (← number (actual model) right .bool))))
        (do
          let left ← term symbolic program fuel scope env span left
          let right ← term symbolic program fuel scope env span right
          pure (.scalar .bool (symbolic.op op (← number symbolic left .bool)
            (← number symbolic right .bool)))) := by
      refine Sim.bind (run left) fun left => ?_
      refine Sim.bind (run right) fun right => ?_
      refine Sim.bind (number_sim left _) fun x => ?_
      refine Sim.bind (number_sim right _) fun y => ?_
      exact Sim.pure (by rw [op_denote]; rfl)
    have literal (ty : Ty) (n : Nat) : Val.scalar ty ((actual model).constant n) =
        valueOf model (.scalar ty (symbolic.constant n)) := by
      rw [constant_denote]; rfl
    cases value
    case unit => exact Sim.pure rfl
    case native n =>
      exact Sim.ite (fun _ => Sim.pure (literal _ _)) fun _ => Sim.unsupported
    case bool b => exact Sim.pure (literal _ _)
    case uint maximum n =>
      exact Sim.ite (fun _ => Sim.pure (literal _ _)) fun _ => Sim.unsupported
    case ref name =>
      simp only [term, lookup_environment]
      cases env.lookup name with
      | none => exact Sim.unsupported
      | some => exact Sim.pure rfl
    case «at» span value => exact term_sim holds program fuel scope env span value
    case disclose value => exact run value
    case binary op left right =>
      exact Sim.bind (run left) fun left => Sim.bind (run right) fun right =>
        binary_sim holds op left right
    case boolAnd left right => exact logic .and left right
    case boolOr left right => exact logic .or left right
    case boolXor left right => exact logic .xor left right
    case ult left right =>
      refine Sim.bind (run left) fun left => Sim.bind (run right) fun right => ?_
      cases left <;> try exact Sim.unsupported
      rename_i l x
      cases l <;> try exact Sim.unsupported
      cases right <;> try exact Sim.unsupported
      rename_i r y
      cases r <;> try exact Sim.unsupported
      exact Sim.pure (by rw [op_denote]; rfl)
    case eq left right =>
      exact Sim.bind (run left) fun left => Sim.bind (run right) fun right =>
        equal_sim program span left right
    case cast target value =>
      refine Sim.bind (run value) fun value => ?_
      cases value with
      | scalar source number =>
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        exact Sim.bind (convert_sim holds number target) fun _ => Sim.pure rfl
      | _ => exact Sim.unsupported
    case castNominalUInt target value =>
      refine Sim.bind (run value) fun value => ?_
      cases value with
      | scalar source number =>
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        exact Sim.bind (convert_sim holds number _) fun _ => Sim.pure rfl
      | _ => exact Sim.unsupported
    case castNominalField value =>
      refine Sim.bind (run value) fun value => ?_
      cases value with
      | scalar source number =>
        cases source <;> first | exact Sim.pure rfl | exact Sim.unsupported
      | _ => exact Sim.unsupported
    case select condition yes no =>
      refine Sim.bind (run condition) fun condition => ?_
      refine Sim.bind (run yes) fun yes => ?_
      refine Sim.bind (run no) fun no => ?_
      rw [Val.type_map, Val.type_map]
      refine Sim.bind (common_sim _ _) fun type => ?_
      refine Sim.bind (number_sim condition _) fun condition => ?_
      exact Sim.choose holds (coerce_sim yes type) (coerce_sim no type)
    case ite condition yes no =>
      refine Sim.bind (run condition) fun condition => ?_
      simp only [types_environment]
      refine Sim.bind (lift_sim _ _) fun info => ?_
      refine Sim.bind (number_sim condition _) fun condition => ?_
      refine Sim.bind (choose_sim holds condition) fun answer => ?_
      cases answer with
      | true => exact Sim.bind (run yes) fun value => coerce_sim value _
      | false => exact Sim.bind (run no) fun value => coerce_sim value _
    case andThen left right =>
      refine Sim.bind (run left) fun left => ?_
      refine Sim.bind (number_sim left _) fun left => ?_
      refine Sim.choose holds ?_ (Sim.pure (literal _ _))
      refine Sim.bind (run right) fun right => ?_
      exact Sim.bind (number_sim right _) fun right => Sim.pure rfl
    case orElse left right =>
      refine Sim.bind (run left) fun left => ?_
      refine Sim.bind (number_sim left _) fun left => ?_
      refine Sim.choose holds (Sim.pure (literal _ _)) ?_
      refine Sim.bind (run right) fun right => ?_
      exact Sim.bind (number_sim right _) fun right => Sim.pure rfl
    case poseidon2 domain left right =>
      refine Sim.bind (run left) fun left => ?_
      refine Sim.bind (run right) fun right => ?_
      refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
      refine Sim.bind (number_sim left _) fun left => ?_
      refine Sim.bind (number_sim right _) fun right => ?_
      exact Sim.bind (poseidon_sim holds domain left right) fun _ => Sim.pure rfl
    case composite type leaves =>
      refine Sim.bind (compiled_sim program type) fun compiled => ?_
      simp only [id]
      split
      · refine Sim.bind (mapM_each_sim run leaves) fun values => ?_
        simp only [List.length_map]
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        rw [List.zip_map_left]
        refine Sim.bind (mapM_sim (fun pair => number_sim pair.1 pair.2) _) fun leaves => ?_
        exact Sim.bind (admitAll_sim holds compiled leaves) fun _ => Sim.pure rfl
      · exact Sim.unsupported
    case project value projection =>
      refine Sim.bind (run value) fun value => ?_
      cases value with
      | composite type leaves => exact project_sim holds program span type leaves projection
      | _ => exact Sim.unsupported
    case index value index =>
      refine Sim.bind (run value) fun value => ?_
      split
      · next last element leaves shape =>
        cases value <;> cases shape
        next leaves =>
        refine Sim.bind (run index) fun index => ?_
        refine Sim.bind (number_sim index _) fun index => ?_
        refine Sim.bind (bounded_sim holds index last) fun _ => ?_
        refine Sim.bind (compiled_sim program element) fun compiled => ?_
        exact Sim.bind (pick_sim holds _ leaves index last 0) fun leaves => component_sim _ _
      · next other =>
        split
        · exact (other _ _ _ rfl).elim
        · exact Sim.unsupported
    case call name arguments =>
      refine Sim.bind (mapM_each_sim run arguments) fun values => ?_
      rw [List.map_map, show (Val.type ∘ valueOf model : Val Sym → ResultType) = Val.type from
        funext fun value => Val.type_map _ value]
      refine Sim.bind (lift_sim _ _) fun declaration => ?_
      refine Sim.bind (bindParameters_sim declaration _ values []) fun env => ?_
      refine Sim.bind (block_sim holds program fuel declaration env _) fun result => ?_
      cases result with
      | some => exact Sim.pure rfl
      | none => exact Sim.ite (fun _ => Sim.pure rfl) fun _ => Sim.unsupported
    all_goals exact Sim.unsupported
termination_by (fuel, 0)

theorem block_sim (holds : Holds model path) (program : Program) (fuel : Nat)
    (declaration : Declaration) (env : List (String × Val Sym)) (body : List Statement) :
    Sim model path (Option.map (valueOf model))
      (block (actual model) program fuel declaration (environmentOf model env) body)
      (block symbolic program fuel declaration env body) := by
  cases fuel with
  | zero => exact Sim.unsupported
  | succ fuel =>
    cases body with
    | nil => exact Sim.pure rfl
    | cons statement rest =>
      have run := term_sim holds program fuel declaration.id.scope env declaration.span
      have next (name : String) (value : Val Sym) :=
        block_sim holds program fuel declaration ((name, value) :: env) rest
      have same := block_sim holds program fuel declaration env rest
      cases statement
      case bind name type value =>
        refine Sim.bind (run value) fun value => ?_
        exact Sim.bind (coerce_sim value type) fun value => next name value
      case evaluate value => exact Sim.bind (run value) fun _ => same
      case assert condition _ =>
        refine Sim.bind (run condition) fun condition => ?_
        refine Sim.bind (number_sim condition _) fun condition => ?_
        exact Sim.bind (require_sim holds condition _) fun _ => same
      case «return» value =>
        cases value with
        | none => exact Sim.some (coerce_sim .unit declaration.result)
        | some value =>
          refine Sim.bind (run value) fun value => ?_
          exact Sim.some (coerce_sim value declaration.result)
      case branch condition yes no =>
        refine Sim.bind (run condition) fun condition => ?_
        refine Sim.bind (number_sim condition _) fun condition => ?_
        refine Sim.bind (choose_sim holds condition) fun answer => ?_
        refine Sim.bind (block_sim holds program fuel declaration env _) fun result => ?_
        cases result with
        | some => exact Sim.pure rfl
        | none => exact same
      case forRange name start stop body =>
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        refine Sim.bind (iterate_sim (fun index => ?_) _) fun _ => same
        rw [constant_denote]
        exact block_sim holds program fuel declaration
          ((name, .scalar .native (symbolic.constant index)) :: env) body
      case readCell state destination ty =>
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        exact Sim.bind (readCell_sim holds state ty) fun value =>
          next destination (.scalar ty value)
      case writeCell state ty value =>
        refine Sim.bind (run value) fun value => ?_
        refine Sim.bind (number_sim value ty) fun value => ?_
        exact Sim.bind (writeCell_sim holds state ty value) fun _ => same
      case readMap state destination keyTy valueTy key =>
        refine Sim.bind (run key) fun key => ?_
        refine Sim.bind (number_sim key keyTy) fun key => ?_
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        exact Sim.bind (readMap_sim holds state keyTy valueTy key) fun value =>
          next destination (.scalar valueTy value)
      case readMember state destination keyTy valueTy key =>
        refine Sim.bind (run key) fun key => ?_
        refine Sim.bind (number_sim key keyTy) fun key => ?_
        refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
        exact Sim.bind (readMember_sim holds state keyTy valueTy key) fun value =>
          next destination (.scalar .bool value)
      case writeMap state keyTy valueTy key value =>
        refine Sim.bind (run key) fun key => ?_
        refine Sim.bind (number_sim key keyTy) fun key => ?_
        refine Sim.bind (run value) fun value => ?_
        refine Sim.bind (number_sim value valueTy) fun value => ?_
        exact Sim.bind (writeMap_sim holds state keyTy valueTy key value) fun _ => same
      all_goals exact Sim.unsupported
termination_by (fuel, 1)

end

/-! ### Exported helpers -/

theorem arguments_sim (holds : Holds model path) (program : Program) (declaration : Declaration)
    (parameters : List Parameter) (scalars : List Input) (aggregates : List AggregateInput) :
    Sim model path (List.map (valueOf model))
      (arguments (actual model) program declaration parameters scalars aggregates)
      (arguments symbolic program declaration parameters scalars aggregates) := by
  induction parameters generalizing scalars aggregates with
  | nil =>
    cases scalars <;> cases aggregates <;> first | exact Sim.pure rfl | exact Sim.unsupported
  | cons parameter rest ih =>
    simp only [arguments]
    split
    · refine Sim.bind (ih _ _) fun values => Sim.pure ?_
      rw [input_denote]
      rfl
    · refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
      exact Sim.bind (ih _ _) fun values => Sim.pure rfl
    · refine Sim.ite (fun _ => ?_) fun _ => Sim.unsupported
      refine Sim.bind (compiled_sim program _) fun compiled => ?_
      have leaves (read : String → Sym) (paths : List String) :
          paths.map (fun path => (read path).denote model) =
            (paths.map read).map (Sym.denote model) := by
        simp only [List.map_map, Function.comp_def]
      simp only [id, input_denote]
      rw [leaves]
      refine Sim.bind (admitAll_sim holds compiled _) fun _ => ?_
      exact Sim.bind (ih _ _) fun values => Sim.pure rfl
    · exact Sim.unsupported

theorem body_sim (holds : Holds model path) (program : Program) (entryName : String) :
    Sim model path (valueOf model) (body (actual model) program entryName)
      (body symbolic program entryName) := by
  unfold body
  split
  · next entry declaration _ =>
    refine Sim.bind (arguments_sim holds program declaration _ _ _) fun values => ?_
    refine Sim.bind (bindParameters_sim declaration _ values []) fun env => ?_
    refine Sim.bind (block_sim holds program _ declaration env _) fun result => ?_
    cases result with
    | some => exact Sim.pure rfl
    | none => exact Sim.ite (fun _ => Sim.pure rfl) fun _ => Sim.unsupported
  · exact Sim.unsupported

end

end Noctium.Verification.HelperSimulation
