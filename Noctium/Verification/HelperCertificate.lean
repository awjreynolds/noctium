import Noctium.Verification.HelperTargetEffects

/-!
A checked certificate for helper lowering. `checkEntrypoint` takes the elaborated
program and the entrypoint the compiler produced, runs both on terms and splits
on the conditions they meet. When it answers true, `checked_entrypoint` gives the
relation for every hash, input and ledger state.
-/

namespace Noctium.Verification.HelperCertificate

open Helpers HelperSource HelperSymbolic HelperSimulation HelperTarget

open_semantics canonical scalarCast

/-! ### The rest of a target run -/

def constraints (inputs : List (String × Ty)) : List (Expr .bool) → SymRun Unit
  | [] => pure ()
  | condition :: rest => do
    require symbolic (← expression inputs [] condition) "circuit constraint failed"
    constraints inputs rest

/-- Evaluate outputs in order. Entrypoint returns also check their range. -/
def results (inputs : List (String × Ty)) (env : Env) : List Output → SymRun Env
  | [] => pure []
  | output :: rest =>
    if scalarTy output.ty then do
      let value ← expression inputs env output.value
      let value ← retype value output.ty
      let rest ← results inputs env rest
      pure ((output.name, output.ty, value) :: rest)
    else unsupported symbolic "output is outside the scalar fragment"

def lowered (entry : Entrypoint) (inputs : List (String × Ty)) : SymRun Env := do
  constraints inputs entry.circuit.constraints
  let env ← effects inputs entry.effectGuards entry.effects.zipIdx []
  results inputs env entry.returns

/-- Name and type numbers the way an entrypoint returns them. -/
def named (shape : List (String × Ty)) (numbers : List Nat) : EvalEnv :=
  (shape.zip numbers).map fun ((name, ty), number) => (name, encode ty number)

/-! ### Comparing two finished runs -/

/-- Whether two terms have the same number on this path. `error` asks for a
condition that would settle it. -/
def sameNumber (path : Path) (left right : Sym) : Except Sym Bool :=
  if left = right then .ok true
  else if atMost path left 1 ∧ atMost path right 1 then
    match truth path left, truth path right with
    | some left, some right => .ok (left == right)
    | none, _ => .error (undecided path left)
    | _, none => .error (undecided path right)
  else .ok false

def sameNumbers (path : Path) : List Sym → List Sym → Except Sym Bool
  | [], [] => .ok true
  | left :: lefts, right :: rights => do
    if ← sameNumber path left right then sameNumbers path lefts rights else pure false
  | _, _ => .ok false

def sameState (path : Path) : SymState → SymState → Except Sym Bool
  | .start, .start => .ok true
  | .setCell name ty value state, .setCell name' ty' value' state' => do
    if name = name' ∧ ty = ty' then
      if ← sameNumber path value value' then sameState path state state' else pure false
    else pure false
  | .setMap name keyTy valueTy key value state,
      .setMap name' keyTy' valueTy' key' value' state' => do
    if name = name' ∧ keyTy = keyTy' ∧ valueTy = valueTy' then
      if ← sameNumbers path [key, value] [key', value'] then sameState path state state'
      else pure false
    else pure false
  | _, _ => .ok false

inductive Verdict where
  | agree
  | split (condition : Sym)
  | differ (reason : String)
  deriving Repr

def compare (shape : List (String × Ty)) (path : Path) (source : Except Stop (Val Sym × SymState))
    (target : Except Stop (Env × SymState)) : Verdict :=
  match source, target with
  | .error (.need condition), _ | _, .error (.need condition) => .split condition
  | .error (.fault (.unsupported message)), _ => .differ s!"source: {message}"
  | _, .error (.fault (.unsupported message)) => .differ s!"target: {message}"
  | .error (.fault (.failed _)), .error (.fault (.failed _)) => .agree
  | .ok _, .error (.fault (.failed message)) => .differ s!"only the target fails: {message}"
  | .error (.fault (.failed message)), .ok _ => .differ s!"only the source fails: {message}"
  | .ok (value, state), .ok (outputs, state') =>
    if outputs.map (fun output => (output.1, output.2.1)) = shape then
      match sameNumbers path value.leaves (outputs.map (·.2.2)) with
      | .error condition => .split condition
      | .ok false => .differ "returned values differ"
      | .ok true =>
        match sameState path state state' with
        | .error condition => .split condition
        | .ok false => .differ "ledger states differ"
        | .ok true => .agree
    else .differ "returned names or types differ"

/-- Compare the runs on every path. `depth` bounds the conditions on one path and
`budget` the number of paths visited. The result is the budget left over. -/
def explore (shape : List (String × Ty)) (source : SymRun (Val Sym)) (target : SymRun Env) :
    Nat → Nat → Path → Except String Nat
  | _, 0, _ => .error "too many paths"
  | 0, _, _ => .error "too many conditions on one path"
  | depth + 1, budget + 1, path =>
    match compare shape path (source path .start) (target path .start) with
    | .agree => .ok budget
    | .differ reason => .error reason
    | .split condition => do
      let budget ← explore shape source target depth budget ((condition, true) :: path)
      explore shape source target depth budget ((condition, false) :: path)

/-! ### Soundness of the comparison -/

section Soundness

variable {model : Model} {path : Path}

theorem sameNumber_sound (holds : Holds model path) {left right : Sym}
    (same : sameNumber path left right = .ok true) : left.denote model = right.denote model := by
  unfold sameNumber at same
  split at same
  · next equal => rw [equal]
  · split at same
    · next small =>
      split at same
      · next one two first second =>
        have equal : one = two := by simpa using same
        subst equal
        have first := truth_sound holds left first
        have second := truth_sound holds right second
        have smallLeft := atMost_sound holds small.1
        have smallRight := atMost_sound holds small.2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp smallLeft with l | l <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp smallRight with r | r <;> simp_all
      · cases same
      · cases same
    · cases same

theorem sameNumbers_sound (holds : Holds model path) :
    ∀ {left right : List Sym}, sameNumbers path left right = .ok true →
      left.map (Sym.denote model) = right.map (Sym.denote model)
  | [], [], _ => rfl
  | left :: lefts, right :: rights, same => by
    unfold sameNumbers at same
    cases first : sameNumber path left right with
    | error => simp [first, bind, Except.bind] at same
    | ok answer =>
      cases answer with
      | false => simp [first, bind, Except.bind, pure, Except.pure] at same
      | true =>
        simp only [first, HelperTarget.ok_bind, ite_true] at same
        rw [List.map_cons, List.map_cons, sameNumber_sound holds first,
          sameNumbers_sound holds same]
  | [], _ :: _, same | _ :: _, [], same => by simp [sameNumbers] at same

theorem sameState_sound (holds : Holds model path) :
    ∀ {left right : SymState}, sameState path left right = .ok true →
      left.denote model = right.denote model
  | .start, .start, _ => rfl
  | .setCell name ty value state, .setCell name' ty' value' state', same => by
    unfold sameState at same
    split at same
    · next target =>
      obtain ⟨rfl, rfl⟩ := target
      cases first : sameNumber path value value' with
      | error => simp [first, bind, Except.bind] at same
      | ok answer =>
        cases answer with
        | false => simp [first, bind, Except.bind, pure, Except.pure] at same
        | true =>
          simp only [first, HelperTarget.ok_bind, ite_true] at same
          rw [SymState.denote, SymState.denote, sameNumber_sound holds first,
            sameState_sound holds same]
    · cases same
  | .setMap name keyTy valueTy key value state,
      .setMap name' keyTy' valueTy' key' value' state', same => by
    unfold sameState at same
    split at same
    · next target =>
      obtain ⟨rfl, rfl, rfl⟩ := target
      cases first : sameNumbers path [key, value] [key', value'] with
      | error => simp [first, bind, Except.bind] at same
      | ok answer =>
        cases answer with
        | false => simp [first, bind, Except.bind, pure, Except.pure] at same
        | true =>
          simp only [first, HelperTarget.ok_bind, ite_true] at same
          have numbers := sameNumbers_sound holds first
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at numbers
          rw [SymState.denote, SymState.denote, numbers.1, numbers.2, sameState_sound holds same]
    · cases same
  | .start, .setCell .., same | .start, .setMap .., same | .setCell .., .start, same
  | .setCell .., .setMap .., same | .setMap .., .start, same | .setMap .., .setCell .., same => by
    simp [sameState] at same

/-- What the certificate promises about one source run and one target run. -/
def Matches (shape : List (String × Ty)) (source : Except Fault (Val Nat × LedgerState))
    (target : Except Fault (EvalEnv × LedgerState)) : Prop :=
  match source with
  | .ok (value, state) => target = .ok (named shape value.leaves, state)
  | .error (.failed _) => ∃ message, target = .error (.failed message)
  | .error (.unsupported _) => False

/-- The results of a finished target run as named values. -/
def bindings (model : Model) (env : Env) : EvalEnv :=
  env.map fun binding => (binding.1, encode binding.2.1 (binding.2.2.denote model))

theorem named_bindings (env : Env) :
    named (env.map fun output => (output.1, output.2.1))
      ((env.map (·.2.2)).map (Sym.denote model)) = bindings model env := by
  induction env with
  | nil => rfl
  | cons output rest ih => simpa [named, bindings] using ih

variable {shape : List (String × Ty)} {source : SymRun (Val Sym)} {target : SymRun Env}
  {actualSource : Run (Val Nat)} {actualTarget : Run EvalEnv}

theorem compare_sound (holds : Holds model path)
    (sourceSim : Sim model path (valueOf model) actualSource source)
    (targetSim : Sim model path (bindings model) actualTarget target)
    (agreed : compare shape path (source path .start) (target path .start) = .agree) :
    Matches shape (actualSource model.start) (actualTarget model.start) := by
  have sourceStep := sourceSim .start
  have targetStep := targetSim .start
  rw [SymState.denote] at sourceStep targetStep
  unfold compare at agreed
  split at agreed <;> first | (cases agreed; done) | skip
  · next first second =>
    simp only [first] at sourceStep
    simp only [second] at targetStep
    obtain ⟨_, sourceFailed⟩ := sourceStep
    rw [sourceFailed]
    exact targetStep
  · next value state outputs state' first second =>
    simp only [first] at sourceStep
    simp only [second] at targetStep
    split at agreed <;> try (cases agreed; done)
    next shaped =>
    split at agreed <;> try (cases agreed; done)
    next numbers =>
    split at agreed <;> try (cases agreed; done)
    next states =>
    rw [sourceStep, targetStep, ← shaped]
    simp only [Matches, Val.leaves_map, sameNumbers_sound holds numbers, named_bindings,
      sameState_sound holds states]

theorem explore_sound
    (sourceSim : ∀ path, Holds model path → Sim model path (valueOf model) actualSource source)
    (targetSim : ∀ path, Holds model path → Sim model path (bindings model) actualTarget target)
    (depth budget left : Nat) (path : Path)
    (explored : explore shape source target depth budget path = .ok left)
    (holds : Holds model path) :
    Matches shape (actualSource model.start) (actualTarget model.start) := by
  induction depth generalizing budget left path with
  | zero => cases budget <;> cases explored
  | succ depth ih =>
    cases budget with
    | zero => cases explored
    | succ budget =>
      unfold explore at explored
      split at explored
      · next agreed =>
        exact compare_sound holds (sourceSim path holds) (targetSim path holds) agreed
      · cases explored
      · next condition _ =>
        cases first : explore shape source target depth budget ((condition, true) :: path) with
        | error => simp [first, bind, Except.bind] at explored
        | ok between =>
          simp only [first, HelperTarget.ok_bind] at explored
          have extended (known : Bool) (value : (condition.denote model != 0) = known) :
              Holds model ((condition, known) :: path) := by
            intro fact inside
            rcases List.mem_cons.mp inside with rfl | inside
            · exact value
            · exact holds fact inside
          cases value : condition.denote model != 0 with
          | true => exact ih _ _ _ first (extended true value)
          | false => exact ih _ _ _ explored (extended false value)

end Soundness

/-! ### The production run of an entrypoint -/

section Production

variable {model : Model} {path : Path} {ctx : EvalContext} {inputs : List (String × Ty)}

theorem constraints_sim (field : ctx.modulus = Field.modulus) (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path) (declared : Declared inputs model.values)
    (list : List (Expr .bool)) :
    Sim model path id (ofResult id (runConstraints ctx model.values list))
      (constraints inputs list) := by
  induction list with
  | nil => exact Sim.pure rfl
  | cons condition rest ih =>
    refine Sim.same (concrete' := evaluated ctx (environment model []) condition >>= fun answer =>
      require (actual model) answer "circuit constraint failed" >>= fun _ =>
        ofResult id (runConstraints ctx model.values rest)) (fun state => ?_)
      (Sim.bind (expression_sim field hash holds declared [] condition) fun answer =>
        Sim.bind (require_sim holds answer _) fun _ => ih)
    change Agrees _ ((ofResult (num .bool) (condition.eval ctx model.values) >>= _ : Run Unit)
      state)
    simp only [runConstraints]
    cases condition.eval ctx model.values with
    | error => exact .failed
    | ok answer => cases answer <;> exact .inl rfl

/-- Returning a value checks the same range as a cast to its type. -/
theorem return_run {ty : Ty} (scalar : scalarTy ty = true) (value : ty.Denote) :
    (canonical ctx ty value = true ∧
        ofResult (num ty) (scalarCast ctx ty (num ty value)) = pure (num ty value)) ∨
      (canonical ctx ty value = false ∧ ∃ message,
        ofResult (num ty) (scalarCast ctx ty (num ty value)) = throw (.failed message)) := by
  cases ty <;> first | (cases scalar; done) | skip
  case bool => cases value <;> exact .inl ⟨rfl, rfl⟩
  case native =>
    by_cases fits : value < ctx.modulus
    · exact .inl ⟨decide_eq_true fits, by simp only [scalarCast, num, fits, ite_true]; rfl⟩
    · exact .inr ⟨decide_eq_false fits, _, by simp only [scalarCast, num, fits, ite_false]; rfl⟩
  case uint maximum =>
    have step : scalarCast ctx (.uint maximum) value = if canonical ctx (.uint maximum) value
      then pure value else .error "scalar conversion exceeds unsigned bound" := rfl
    change _ ∧ ofResult _ (scalarCast ctx (.uint maximum) value) = _ ∨
      _ ∧ ∃ _, ofResult _ (scalarCast ctx (.uint maximum) value) = _
    rw [step]
    cases canonical ctx (.uint maximum) value with
    | true => exact .inl ⟨rfl, rfl⟩
    | false => exact .inr ⟨rfl, _, rfl⟩

/-- One entrypoint return, as the production evaluator computes it. -/
def returnOne (ctx : EvalContext) (env : EvalEnv) (output : Output) :
    Except String (String × Value) := do
  let value ← output.value.eval ctx env
  if !canonical ctx output.ty value then throw s!"noncanonical entrypoint return '{output.name}'"
  pure (output.name, Value.pack output.ty value)

theorem results_sim (field : ctx.modulus = Field.modulus) (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path) (declared : Declared inputs model.values) (env : Env)
    (list : List Output) :
    Sim model path (bindings model)
      (ofResult id (list.mapM (returnOne ctx (environment model env))))
      (results inputs env list) := by
  induction list with
  | nil => exact Sim.pure rfl
  | cons output rest ih =>
    simp only [results]
    split
    · next scalar =>
      refine Sim.same (concrete' := evaluated ctx (environment model env) output.value >>=
        fun value => ofResult (num output.ty) (scalarCast ctx output.ty value) >>= fun value =>
          ofResult id (rest.mapM (returnOne ctx (environment model env))) >>= fun rest =>
            pure ((output.name, encode output.ty value) :: rest)) (fun state => ?_)
        (Sim.bind (expression_sim field hash holds declared env output.value) fun value =>
          Sim.bind (retype_sim field holds value output.ty) fun value =>
            Sim.bind ih fun rest => Sim.pure rfl)
      rw [List.mapM_cons]
      simp only [returnOne, evaluated]
      cases output.value.eval ctx (environment model env) with
      | error => exact .failed
      | ok value =>
        change Agrees _ ((ofResult (num output.ty)
          (scalarCast ctx output.ty (num output.ty value)) >>= fun value =>
            ofResult id (rest.mapM (returnOne ctx (environment model env))) >>= fun rest =>
              pure ((output.name, encode output.ty value) :: rest) : Run EvalEnv) state)
        rcases return_run (ctx := ctx) scalar value with ⟨valid, ran⟩ | ⟨valid, message, ran⟩
        · rw [ran]
          simp only [ok_bind, valid, pack_num scalar]
          cases rest.mapM (returnOne ctx (environment model env)) <;> exact .inl rfl
        · rw [ran]
          simp only [ok_bind, valid]
          exact .failed
    · exact Sim.unsupported

/-- One circuit output, as the production evaluator computes it. -/
def outputOne (ctx : EvalContext) (env : EvalEnv) (output : Output) :
    Except String (String × Value) := do
  pure (output.name, Value.pack output.ty (← output.value.eval ctx env))

/-- `Circuit.run` admits exactly the declared inputs before its constraints. -/
theorem circuit_run (field : ctx.modulus = Field.modulus) (circuit : Circuit)
    (scalars : ∀ input ∈ circuit.inputs, scalarTy input.ty = true)
    (valid : circuit.validate (evaluationCapabilities ctx) = .ok ()) (values : EvalEnv) :
    (admitted (circuit.inputs.map fun input => (input.name, input.ty)) values = true ∧
        circuit.run ctx values = (runConstraints ctx values circuit.constraints).bind fun _ =>
          circuit.outputs.mapM (outputOne ctx values)) ∨
      (admitted (circuit.inputs.map fun input => (input.name, input.ty)) values = false ∧
        ∃ message, circuit.run ctx values = .error message) := by
  simp only [Circuit.run, valid, admitted, List.all_map, List.any_map]
  cases uniqueNames (values.map Prod.fst) with
  | false => exact .inr ⟨rfl, _, rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
    generalize names : forIn (m := Except String) values PUnit.unit _ = named
    generalize typed : forIn (m := Except String) circuit.inputs PUnit.unit _ = checked
    rcases forIn_check names (fun value => circuit.inputs.any (·.name == value.1))
        (fun value _ => by
          cases circuit.inputs.any (·.name == value.1) with
          | true => exact .inl ⟨rfl, rfl⟩
          | false => exact .inr ⟨rfl, _, rfl⟩) with
      ⟨known, rfl⟩ | ⟨known, message, rfl⟩
    · rcases forIn_check typed (fun input => (inputValue values input.name input.ty).isSome)
          (fun input inside => by
            simp only [inputValue]
            cases values.lookup input.name with
            | none => exact .inr ⟨rfl, _, rfl⟩
            | some raw =>
              simp only [Option.bind_eq_bind, Option.bind_some]
              rcases read_back field (scalars input inside) raw with ⟨missing, decoded⟩ |
                  ⟨value, found, valid, decoded⟩ | ⟨value, found, valid, decoded⟩
              · exact .inr ⟨by simp [decoded], _, by simp only [missing]; rfl⟩
              · exact .inr ⟨by simp [decoded], _, by simp only [found, valid]; rfl⟩
              · exact .inl ⟨by simp [decoded], by simp only [found, valid]; rfl⟩) with
        ⟨all, rfl⟩ | ⟨all, message, rfl⟩
      · refine .inl ⟨?_, ?_⟩
        · exact Bool.and_eq_true_iff.mpr ⟨known, all⟩
        · rfl
      · exact .inr ⟨Bool.and_eq_false_iff.mpr (.inr all), message, rfl⟩
    · exact .inr ⟨Bool.and_eq_false_iff.mpr (.inl known), message, rfl⟩

/-- The steps `Entrypoint.run` takes after it has admitted the inputs. -/
def production (ctx : EvalContext) (entry : Entrypoint) (values : EvalEnv) : Run EvalEnv :=
  ofResult id (runConstraints ctx values entry.circuit.constraints) >>= fun _ =>
    (ofStep fun state =>
      runEffectsWithGuardsAndEnv ctx entry.effects entry.effectGuards values state) >>= fun env =>
        ofResult id (entry.returns.mapM (returnOne ctx env))

/-- An evaluator result with its message as a failure. -/
def outcome {α : Type} : Except String α → Except Fault α
  | .ok value => .ok value
  | .error message => .error (.failed message)

theorem entrypoint_run (field : ctx.modulus = Field.modulus) (entry : Entrypoint)
    (disclosed : (Disclosure.entrypoint entry).isOk = true)
    (scalars : ∀ input ∈ entry.circuit.inputs, scalarTy input.ty = true)
    (valid : entry.circuit.validate (evaluationCapabilities ctx) = .ok ())
    (outputs : entry.circuit.outputs = []) (values : EvalEnv) (initial : LedgerState) :
    (admitted (entry.circuit.inputs.map fun input => (input.name, input.ty)) values = true ∧
        outcome (entry.run ctx values initial) =
          production ctx entry values (startCall initial)) ∨
      (admitted (entry.circuit.inputs.map fun input => (input.name, input.ty)) values = false ∧
        ∃ message, entry.run ctx values initial = .error message) := by
  unfold Entrypoint.run
  cases checked : Disclosure.entrypoint entry with
  | error => simp [checked, Except.isOk, Except.toBool] at disclosed
  | ok =>
    rcases circuit_run field entry.circuit scalars valid values with
      ⟨admits, ran⟩ | ⟨refuses, message, ran⟩
    · refine .inl ⟨admits, ?_⟩
      rw [ran, outputs]
      simp only [production]
      cases runConstraints ctx values entry.circuit.constraints with
      | error => rfl
      | ok =>
        simp only [Except.bind, List.mapM_nil, pure_bind, List.nil_append]
        change _ = ((ofStep fun state => runEffectsWithGuardsAndEnv _ entry.effects
          entry.effectGuards values state) (startCall initial)).bind _
        simp only [ofStep, startCall]
        cases runEffectsWithGuardsAndEnv _ entry.effects entry.effectGuards values _ with
        | error => rfl
        | ok result =>
          change _ = (ofResult id (entry.returns.mapM (returnOne _ result.1)) result.2)
          change outcome ((entry.returns.mapM (returnOne _ result.1)).bind fun returned =>
            .ok (returned, result.2)) = _
          cases entry.returns.mapM (returnOne _ result.1) <;> rfl
    · exact .inr ⟨refuses, message, by rw [ran]; rfl⟩

theorem lowered_sim (field : ctx.modulus = Field.modulus) (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path) (declared : Declared inputs model.values) (entry : Entrypoint)
    (aligned : (entry.effectGuards.isEmpty ||
      entry.effectGuards.length == entry.effects.length) = true)
    (known : entry.effects.all supported = true) :
    Sim model path (bindings model) (production ctx entry model.values) (lowered entry inputs) := by
  have known (effect : Effect) (inside : effect ∈ entry.effects) :=
    List.all_eq_true.mp known effect inside
  refine Sim.bind (constraints_sim field hash holds declared _) fun _ => ?_
  rw [effects_run _ _ aligned known]
  refine Sim.bind (effects_sim (ctx := ctx)
    field hash holds declared entry.effectGuards entry.effects.zipIdx ?_ [])
    fun env => results_sim (ctx := ctx)
      field hash holds declared env _
  rintro ⟨effect, index⟩ inside
  exact known effect (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside))

/-- Evaluate a circuit's outputs in order. -/
def outputValues (inputs : List (String × Ty)) : List Output → SymRun Env
  | [] => pure []
  | output :: rest =>
    if scalarTy output.ty then do
      let value ← expression inputs [] output.value
      let rest ← outputValues inputs rest
      pure ((output.name, output.ty, value) :: rest)
    else unsupported symbolic "output is outside the scalar fragment"

def loweredCircuit (circuit : Circuit) (inputs : List (String × Ty)) : SymRun Env := do
  constraints inputs circuit.constraints
  outputValues inputs circuit.outputs

theorem outputValues_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash) (holds : Holds model path)
    (declared : Declared inputs model.values) (list : List Output) :
    Sim model path (bindings model) (ofResult id (list.mapM (outputOne ctx model.values)))
      (outputValues inputs list) := by
  induction list with
  | nil => exact Sim.pure rfl
  | cons output rest ih =>
    simp only [outputValues]
    split
    · next scalar =>
      have split : ofResult id ((output :: rest).mapM (outputOne ctx model.values)) =
          (evaluated ctx (environment model []) output.value >>= fun value =>
            ofResult id (rest.mapM (outputOne ctx model.values)) >>= fun rest =>
              pure ((output.name, encode output.ty value) :: rest) : Run EvalEnv) := by
        rw [List.mapM_cons]
        change _ = (ofResult (num output.ty) (output.value.eval ctx model.values) >>= _ :
          Run EvalEnv)
        simp only [outputOne]
        cases output.value.eval ctx model.values with
        | error => rfl
        | ok value =>
          simp only [ok_bind, pack_num scalar]
          cases rest.mapM (outputOne ctx model.values) <;> rfl
      rw [split]
      exact Sim.bind (expression_sim field hash holds declared [] output.value) fun value =>
        Sim.bind ih fun rest => Sim.pure rfl
    · exact Sim.unsupported

end Production

/-! ### The checked certificate -/

def shape (outputs : List Output) : List (String × Ty) :=
  outputs.map fun output => (output.name, output.ty)

/-- The capabilities `Circuit.run` validates against. -/
def capabilities : Capabilities :=
  evaluationCapabilities {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error ""}

def ensure (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Check an entrypoint against the program it was compiled from. The result is
the number of paths left in the budget, or the reason for refusing. -/
def inspect (program : Program) (entryName : String) (entry : Entrypoint)
    (depth : Nat := 256) (budget : Nat := 16384) : Except String Nat :=
  match exported program entryName with
  | none => .error "unknown export"
  | some (source, declaration) =>
    match inputs program source with
    | none => .error "export has no supported input list"
    | some inputs => do
      ensure (entry.circuit.inputs.map (fun input => (input.name, input.ty)) = inputs)
        "circuit inputs differ from the export"
      ensure (inputs.all fun input => scalarTy input.2) "input is outside the scalar fragment"
      ensure entry.circuit.outputs.isEmpty "circuit has outputs of its own"
      ensure (entry.effectGuards.isEmpty || entry.effectGuards.length == entry.effects.length)
        "effect guards do not match the effects"
      ensure (entry.effects.all supported) "effect is outside the scalar fragment"
      ensure (match declaration.result with
        | .scalar ty => entry.returns.map (·.ty) = [ty]
        | _ => true) "return type differs from the helper"
      ensure (Disclosure.entrypoint entry).isOk "disclosure check fails"
      ensure (entry.circuit.validate capabilities).isOk "circuit is invalid"
      explore (shape entry.returns) (body symbolic program entryName) (lowered entry inputs)
        depth budget []

/-- The same check for a pure helper compiled to a circuit. -/
def inspectCircuit (program : Program) (entryName : String) (circuit : Circuit)
    (depth : Nat := 256) (budget : Nat := 16384) : Except String Nat :=
  match exported program entryName with
  | none => .error "unknown export"
  | some (source, _) =>
    match inputs program source with
    | none => .error "export has no supported input list"
    | some inputs => do
      ensure (circuit.inputs.map (fun input => (input.name, input.ty)) = inputs)
        "circuit inputs differ from the export"
      ensure (inputs.all fun input => scalarTy input.2) "input is outside the scalar fragment"
      ensure (circuit.validate capabilities).isOk "circuit is invalid"
      explore (shape circuit.outputs) (body symbolic program entryName)
        (loweredCircuit circuit inputs) depth budget []

theorem ensure_bind {condition : Bool} {message : String} {next : Unit → Except String Nat}
    {left : Nat} (done : (ensure condition message >>= next) = .ok left) :
    condition = true ∧ next () = .ok left := by
  cases condition with
  | false => cases done
  | true => exact ⟨rfl, done⟩

theorem valid_circuit {ctx : EvalContext} (field : ctx.modulus = Field.modulus)
    {circuit : Circuit}
    (valid : (circuit.validate capabilities).isOk = true) :
    circuit.validate (evaluationCapabilities ctx) = .ok () := by
  have capable : evaluationCapabilities ctx = capabilities := by
    simp only [evaluationCapabilities, capabilities, field]
  rw [capable]
  cases found : circuit.validate capabilities with
  | ok => rfl
  | error => simp [found, Except.isOk, Except.toBool] at valid

/-- An accepted entrypoint does what its source helper does, for every hash, input
and ledger state. A finished source run gives the entrypoint's returns and next
state. A failed source run is a failed entrypoint, which has no next state. -/
theorem checked_entrypoint {program : Program} {entryName : String} {entry : Entrypoint}
    {depth budget left : Nat}
    (accepted : inspect program entryName entry depth budget = .ok left) (ctx : EvalContext)
    (field : ctx.modulus = Field.modulus) (values : EvalEnv) (initial : LedgerState) :
    Matches (shape entry.returns) (HelperSource.run program entryName ctx.poseidon2 values initial)
      (outcome (entry.run ctx values initial)) := by
  unfold inspect at accepted
  split at accepted
  · cases accepted
  next source declaration found =>
  split at accepted
  · cases accepted
  next inputs listed =>
  obtain ⟨sameInputs, accepted⟩ := ensure_bind accepted
  obtain ⟨scalars, accepted⟩ := ensure_bind accepted
  obtain ⟨outputs, accepted⟩ := ensure_bind accepted
  obtain ⟨aligned, accepted⟩ := ensure_bind accepted
  obtain ⟨known, accepted⟩ := ensure_bind accepted
  obtain ⟨_, accepted⟩ := ensure_bind accepted
  obtain ⟨disclosed, accepted⟩ := ensure_bind accepted
  obtain ⟨valid, accepted⟩ := ensure_bind accepted
  have sameInputs := of_decide_eq_true sameInputs
  have outputs := List.isEmpty_iff.mp outputs
  have valid := valid_circuit field valid
  have scalars (input : Input) (inside : input ∈ entry.circuit.inputs) :
      scalarTy input.ty = true := by
    rw [← sameInputs] at scalars
    exact List.all_eq_true.mp scalars (input.name, input.ty) (List.mem_map_of_mem inside)
  have source : (exported program entryName).bind (fun found =>
      HelperSource.inputs program found.1) = some inputs := by
    rw [found]
    exact listed
  unfold HelperSource.run
  rw [source]
  have ran := entrypoint_run field entry disclosed scalars valid outputs values initial
  rw [sameInputs] at ran
  rcases ran with ⟨admits, ran⟩ | ⟨refuses, message, ran⟩
  · simp only [admits, ite_true]
    rw [ran]
    have declared : Declared inputs values :=
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp admits).2
    let model : Model := {hash := ctx.poseidon2, values, start := startCall initial}
    exact explore_sound (model := model) (fun _ holds => body_sim holds program entryName)
      (fun _ holds => lowered_sim (model := model) field rfl holds declared entry
        aligned known) _ _ _ [] accepted (by simp [Holds])
  · simp only [refuses, ran]
    exact ⟨message, rfl⟩

/-- An accepted circuit computes what its source helper returns and rejects the
inputs the helper rejects. A circuit has no ledger, so the state stays as it was. -/
theorem checked_circuit {program : Program} {entryName : String} {circuit : Circuit}
    {depth budget left : Nat}
    (accepted : inspectCircuit program entryName circuit depth budget = .ok left)
    (ctx : EvalContext) (field : ctx.modulus = Field.modulus) (values : EvalEnv)
    (initial : LedgerState) :
    Matches (shape circuit.outputs)
      (HelperSource.run program entryName ctx.poseidon2 values initial)
      ((outcome (circuit.run ctx values)).map fun outputs => (outputs, startCall initial)) := by
  unfold inspectCircuit at accepted
  split at accepted
  · cases accepted
  next source declaration found =>
  split at accepted
  · cases accepted
  next inputs listed =>
  obtain ⟨sameInputs, accepted⟩ := ensure_bind accepted
  obtain ⟨scalars, accepted⟩ := ensure_bind accepted
  obtain ⟨valid, accepted⟩ := ensure_bind accepted
  have sameInputs := of_decide_eq_true sameInputs
  have scalars (input : Input) (inside : input ∈ circuit.inputs) : scalarTy input.ty = true := by
    rw [← sameInputs] at scalars
    exact List.all_eq_true.mp scalars (input.name, input.ty) (List.mem_map_of_mem inside)
  have source : (exported program entryName).bind (fun found =>
      HelperSource.inputs program found.1) = some inputs := by
    rw [found]
    exact listed
  unfold HelperSource.run
  rw [source]
  have ran := circuit_run field circuit scalars (valid_circuit field valid) values
  rw [sameInputs] at ran
  rcases ran with ⟨admits, ran⟩ | ⟨refuses, message, ran⟩
  · simp only [admits, ite_true]
    have declared : Declared inputs values :=
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp admits).2
    let model : Model := {hash := ctx.poseidon2, values, start := startCall initial}
    have target (path : Path) (holds : Holds model path) : Sim model path (bindings model)
        (ofResult id (runConstraints ctx values circuit.constraints) >>= fun _ =>
          ofResult id (circuit.outputs.mapM (outputOne ctx values)))
        (loweredCircuit circuit inputs) :=
      Sim.bind (constraints_sim field rfl holds declared _) fun _ =>
        outputValues_sim (ctx := ctx) (model := model) field rfl holds declared _
    have related := explore_sound (model := model)
      (fun _ holds => body_sim holds program entryName) target _ _ _ [] accepted
      (by simp [Holds])
    have same : (outcome (circuit.run ctx values)).map
          (fun outputs => (outputs, startCall initial)) =
        (ofResult id (runConstraints ctx values circuit.constraints) >>= fun _ =>
          ofResult id (circuit.outputs.mapM (outputOne ctx values)) : Run EvalEnv)
            (startCall initial) := by
      rw [ran]
      cases runConstraints ctx values circuit.constraints with
      | error => rfl
      | ok =>
        change (outcome (circuit.outputs.mapM (outputOne ctx values))).map _ =
          ofResult id (circuit.outputs.mapM (outputOne ctx values)) (startCall initial)
        cases circuit.outputs.mapM (outputOne ctx values) <;> rfl
    rw [same]
    exact related
  · simp only [refuses, ran]
    exact ⟨message, rfl⟩

end Noctium.Verification.HelperCertificate
