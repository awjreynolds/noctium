import proofs.ConfidentialTokenNativeWitness
import proofs.ConfidentialTokenNativeGroups

/-! A Boolean check of one entrypoint against its circuit and plan bytes, and its meaning.
When the check passes, the circuit and the plan accept exactly the calls that the source
entrypoint accepts, with the same transcript, observations, return and successor. The circuit
publishes the ledger instructions that the plan runs. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution (evaluate)
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint)
open ConfidentialTokenMintCreditCompleteness (high low)
open ConfidentialTokenBurnFrom.NativeEscrow (start)

/-! ### The check -/

/-- The source validator accepts the circuit with and without the optional permutation. -/
def validates (call : Entrypoint) : _root_.Bool :=
  [Bool.true, Bool.false].all fun raw => (call.circuit.validate (evaluationCapabilities {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unavailable"
    enablePoseidonPermutationV1 := raw })).toOption.isSome

/-- The call returns one address, on the wires of the circuit's return row. -/
def returnsCaller (call : Entrypoint) (caller : String) (symbols : Symbols) : _root_.Bool :=
  match call.returns with
  | [⟨"caller", .bytes 32, value, _⟩] => refOf value = some caller &&
    match symbols.lookup caller with
    | some (.bytes 32, .bytes (.reference hi) (.reference lo)) => callerWires caller = [hi, lo]
    | _ => Bool.false
  | _ => Bool.false

/-- The names that the host may read. Private inputs stay in the circuit. -/
def published (inputs : List Input) (symbols : Symbols) : Symbols :=
  symbols.filter fun s => !(inputs.any fun i => i.visibility = .«private» && i.name == s.1)

/-- The host environment of a plan. Each public value is read from the circuit's wires. -/
def hostView (w : Witness) (call : Entrypoint) (c : Compiled) : EvalEnv :=
  host w (published call.circuit.inputs c.symbols)

/-- The reads that the plan must declare, in transcript order. -/
def declarations (call : Entrypoint) (c : Compiled) : Option (List Declared) := do
  let arguments := call.circuit.inputs.flatMap fun i => match i.visibility, i.ty with
    | .«private», _ => []
    | .«public», .jubjubPoint => [0, 1].map fun k =>
      ⟨none, .scalar s!"_noctium_jubjub_point_{i.name}_{k}" .native⟩
    | .«public», ty => [⟨none, .scalar i.name ty⟩]
  let reads ← (guarded call).mapM fun (effect, condition) => do
    let value : List ConfidentialTokenMintImpactPlan.Read := match effect with
      | .readCell _ d ty => [.scalar d ty]
      | .memberPath _ d _ => [.scalar d .bool]
      | .counterRead _ d _ => [.scalar d (.uint (2 ^ 64 - 1))]
      | .readCompositePath _ id _ ty destinations =>
        (kindOf ty).toList.map (.record id · destinations)
      | _ => []
    let guard ← match condition with
      | none => some none
      | some condition => (termOf (c.symbols.map Prod.fst) condition).map some
    return value.map (⟨guard, ·⟩)
  return arguments ++ reads.flatten

/-- The plan has exactly the compiled reads, conditions and operations. -/
def agrees (call : Entrypoint) (c : Compiled) (plan : Plan) : _root_.Bool :=
  let names := (published call.circuit.inputs c.symbols).map Prod.fst
  declarations call c = some plan.reads && plan.tests = c.tests &&
    plan.items.map Item.plain = c.items &&
    c.tests.all (·.refs.all names.contains) && c.items.all (·.refs.all names.contains)

/-- The circuit's Impact rows carry the plan's operations, in order and without a remainder. -/
def publishes (steps : List Step) (call : Entrypoint) (c : Compiled) : _root_.Bool :=
  tied steps (published call.circuit.inputs c.symbols) c.items (steps.filterMap impactRow)

def check (call : Entrypoint) (caller : String) (circuit impact : ArtifactBytes.Bytes) :
    _root_.Bool :=
  match decodeBytes (callerWires caller) circuit, planBytes call.name caller impact with
  | .ok steps, .ok plan => match compileEntry steps call with
    | some c => observable call && validates call &&
      uniqueNames (call.circuit.inputs.map (·.name)) && returnsCaller call caller c.symbols &&
      agrees call c plan && publishes steps call c
    | none => Bool.false
  | _, _ => Bool.false

/-! ### The statement -/

/-- The host checks every condition and then runs every item. -/
def Plan.run (plan : Plan) (ctx : EvalContext) (view : EvalEnv) (m : Machine) :
    Option Machine :=
  if plan.tests.all (·.passes ctx view) then runItems ctx view plan.items m else none

/-- An accepted native call of these bytes for an entering ledger, transcript and trace. The
circuit's public transcript groups are those of the plan's own instructions. -/
def Accepted (call : Entrypoint) (caller : String) (circuit impact : ArtifactBytes.Bytes)
    (ctx : EvalContext) (hash : Hash) (xs : Ledger) (streams : InputStreams)
    (prior : List Cell) (returned : List Scalar) (last : Machine) : Prop :=
  ∃ steps c plan w, decodeBytes (callerWires caller) circuit = .ok steps ∧
    compileEntry steps call = some c ∧ planBytes call.name caller impact = .ok plan ∧
    Satisfies ctx hash steps w streams ∧
    plan.run ctx (hostView w call c) (start xs prior) = some last ∧
    itemsGroups ctx (hostView w call c) plan.items = some (circuitGroups w steps) ∧
    returned = (callerWires caller).map w.native

/-- A native transcript presents a point by the coordinates that it decodes from. -/
def Presented (ctx : EvalContext) (env : EvalEnv) (inputs : List Input) : Prop :=
  ∀ input ∈ inputs, ∀ x y, env.lookup input.name = some (.jubjubPoint x y) →
    ctx.jubjub.fromCoordinates x y = .ok (x, y)

/-- A successful source call with the transcript, observations and successor that it has. It
mentions neither a witness nor a decoded artifact. -/
def Called (call : Entrypoint) (ctx : EvalContext) (state : LedgerState)
    (streams : InputStreams) (prior : List Cell) (returned : List Scalar) (last : Machine) :
    Prop :=
  ∃ (env outputs made final : EvalEnv) (next : LedgerState) (log : List Event)
      (successor : Ledger) (address : List Nat),
    Presented ctx env call.circuit.inputs ∧ call.run ctx env state = .ok (outputs, next) ∧
    call.circuit.run ctx env = .ok made ∧
    observe (bare ctx) (guarded call) (made ++ env) (entering state) = .ok (final, next, log) ∧
    streams = ⟨argumentTape .«public» call.circuit.inputs env ++ log.flatMap Event.tape,
      argumentTape .«private» call.circuit.inputs env⟩ ∧
    encodeState next = some successor ∧
    last = start successor (prior ++ argumentCells call.circuit.inputs env ++
      log.flatMap Event.cells) ∧
    outputs.getLast? = some ("caller", .bytes 32 address) ∧
    returned = [scalar (high address), scalar (low address)]

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env : EvalEnv} {state : LedgerState} {xs : Ledger}

/-! ### Contexts without paged values -/

private theorem eval_bare {ty : Ty} (e : Expr ty) : e.eval (bare ctx) env = e.eval ctx env :=
  Expr.eval_pagedBindingMaps ctx env [] [] e

private theorem canonical_bare {ty : Ty} (v : ty.Denote) :
    (mint_semantics_helper% canonical) (bare ctx) ty v =
      (mint_semantics_helper% canonical) ctx ty v := by
  rw [canonical_eq, canonical_eq]

private theorem holds_bare (step : Step) :
    Holds (bare ctx) hash w step = Holds ctx hash w step := by
  rfl

private theorem constraints_bare (conditions : List (Expr .bool)) :
    runConstraints (bare ctx) env conditions = runConstraints ctx env conditions := by
  induction conditions with
  | nil => rfl
  | cons condition conditions ih => rw [runConstraints, runConstraints, eval_bare, ih]

private theorem evaluated_bare (outs : List Output) :
    evaluated (bare ctx) env outs = evaluated ctx env outs := by
  unfold evaluated
  congr 1
  funext out
  rw [eval_bare]

private theorem evaluate_bare {view : EvalEnv} (t : ConfidentialTokenMintImpactPlan.Term) :
    evaluate (bare ctx) view t = evaluate ctx view t := by
  induction t generalizing view with
  | ref | field | bool | uint | bytes32 => rfl
  | coordinate _ _ ih | cast _ _ ih => rw [evaluate, evaluate, ih]
  | uadd _ _ _ iha ihb | usub _ _ _ iha ihb | eq _ _ iha ihb =>
    rw [evaluate, evaluate, iha, ihb]
  | bind _ _ _ iha ihb => simp only [evaluate, iha, ihb]
  | select _ _ _ iha ihb ihc => rw [evaluate, evaluate, iha, ihb, ihc]

/-! ### The plan -/

private theorem view_same (w : Witness) (inputs : List Input) (Γ : Symbols) :
    ∀ n ∈ (published inputs Γ).map Prod.fst,
      (host w (published inputs Γ)).lookup n = (host w Γ).lookup n := by
  let keep (n : String) := !(inputs.any fun i => i.visibility = .«private» && i.name == n)
  have all (n : String) (kept : keep n = Bool.true) :
      (host w (published inputs Γ)).lookup n = (host w Γ).lookup n := by
    unfold published host
    induction Γ with
    | nil => rfl
    | cons s Γ ih =>
      rw [List.filter_cons, List.map_cons]
      cases same : n == s.1
      · rw [List.lookup_cons, same]
        split
        · rw [List.map_cons, List.lookup_cons, same]
          exact ih
        · exact ih
      · have : keep s.1 = Bool.true := beq_iff_eq.mp same ▸ kept
        rw [show (!(inputs.any fun i => i.visibility = .«private» && i.name == s.1)) = Bool.true
          from this, ite_eq_left rfl, List.map_cons, List.lookup_cons, List.lookup_cons, same]
  intro n inside
  obtain ⟨s, kept, rfl⟩ := List.mem_map.mp inside
  exact all s.1 (List.mem_filter.mp kept).2

private theorem plan_run {call : Entrypoint} {c : Compiled} {plan : Plan}
    (agree : agrees call c plan = Bool.true) {m last : Machine} :
    plan.run ctx (hostView w call c) m = some last ↔
      (∀ t ∈ c.tests, t.passes (bare ctx) (host w c.symbols) = Bool.true) ∧
        runItems (bare ctx) (host w c.symbols) c.items m = some last := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at agree
  obtain ⟨⟨⟨⟨_, tests⟩, items⟩, testNames⟩, itemNames⟩ := agree
  have alike : Alike ctx (bare ctx) ((published call.circuit.inputs c.symbols).map Prod.fst)
      (hostView w call c) (host w c.symbols) := fun t known =>
    (evaluate_bare t).symm.trans (alike_names (view_same w _ _) t known)
  have run : runItems ctx (hostView w call c) plan.items m =
      runItems (bare ctx) (host w c.symbols) c.items m := by
    rw [← runItems_plain, items]
    exact runItems_alike alike itemNames m
  have pass : plan.tests.all (·.passes ctx (hostView w call c)) = Bool.true ↔
      ∀ t ∈ c.tests, t.passes (bare ctx) (host w c.symbols) = Bool.true := by
    rw [tests, List.all_eq_true]
    exact forall₂_congr fun t inside => by rw [passes_alike alike (testNames t inside)]
  unfold Plan.run
  rw [run, ← pass]
  split
  · rename_i yes; exact ⟨fun h => ⟨yes, h⟩, And.right⟩
  · rename_i no; exact ⟨nofun, fun h => absurd h.1 no⟩

private theorem plan_groups {call : Entrypoint} {c : Compiled} {plan : Plan}
    (agree : agrees call c plan = Bool.true) (published : publishes steps call c = Bool.true)
    (holds : ∀ step ∈ steps, Holds ctx hash w step) {m last : Machine}
    (ran : plan.run ctx (hostView w call c) m = some last) :
    itemsGroups ctx (hostView w call c) plan.items = some (circuitGroups w steps) := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at agree
  unfold Plan.run at ran
  rw [Option.ite_none_right_eq_some] at ran
  have run := ran.2
  rw [← runItems_plain, agree.1.1.2] at run
  rw [circuitGroups_rows, ← groups_plain, agree.1.1.2]
  exact tied_groups holds published run

/-! ### The circuit -/

private theorem validate_ok {call : Entrypoint} (valid : validates call = Bool.true)
    (modulus : ctx.modulus = Field.modulus) :
    call.circuit.validate (evaluationCapabilities ctx) = .ok () := by
  have each := List.all_eq_true.mp valid ctx.enablePoseidonPermutationV1
    (by cases ctx.enablePoseidonPermutationV1 <;> simp)
  unfold evaluationCapabilities at each ⊢
  rw [modulus]
  dsimp only at each
  revert each
  cases call.circuit.validate _ with
  | error _ => exact nofun
  | ok _ => exact fun _ => rfl

private theorem typed_offered {input : Input} (kind : hosted input.ty = Bool.true)
    (presented : ∀ x y, env.lookup input.name = some (.jubjubPoint x y) →
      ctx.jubjub.fromCoordinates x y = .ok (x, y))
    (modulus : ctx.modulus = Field.modulus)
    (typed : Typed ctx env input) : Offered (bare ctx) env input := by
  obtain ⟨v, raw, good⟩ := typed
  obtain ⟨value, at_, as_⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨name, ty, visibility, span⟩ := input
  dsimp only at *
  have packed : value = Value.pack ty v := by
    cases ty <;> cases value <;> simp_all [Value.as, Value.pack, hosted]
    cases raw; exact ⟨rfl, rfl⟩
  subst packed
  refine ⟨v, at_, ?_⟩
  cases ty
  case jubjubPoint =>
    simp only [canonical_eq, modulus, Bool.and_eq_true, decide_eq_true_eq] at good
    refine ⟨⟨good.1.1, good.1.2, ?_⟩, presented _ _ at_⟩
    have := good.2
    change (ctx.jubjub.pointValid v).isOk = Bool.true at this
    change ctx.jubjub.pointValid v = .ok ()
    cases h : ctx.jubjub.pointValid v with
    | error _ => rw [h] at this; cases this
    | ok _ => rfl
  all_goals exact (canonical_bare _).trans good

private theorem supplied_typed {input : Input} (kind : hosted input.ty = Bool.true)
    (modulus : ctx.modulus = Field.modulus) {v : input.ty.Denote}
    (at_ : env.lookup input.name = some (Value.pack input.ty v))
    (good : Admitted (bare ctx) input.ty v) : Typed ctx env input := by
  refine ⟨v, by rw [at_]; exact admitted_back kind good, ?_⟩
  obtain ⟨name, ty, visibility, span⟩ := input
  cases ty
  case jubjubPoint =>
    obtain ⟨⟨x, y, valid⟩, _⟩ := good
    have valid : ctx.jubjub.pointValid v = .ok () := valid
    simp [canonical_eq, modulus, x, y, valid, Except.isOk, Except.toBool]
  all_goals exact (canonical_bare _).symm.trans good

/-- The declared return is the caller address on the circuit's return wires. -/
private theorem returns_caller {call : Entrypoint} {caller : String} {last : EvalEnv}
    (modulus : ctx.modulus = Field.modulus)
    (declared : returnsCaller call caller Γ = Bool.true) (bound : Bound (bare ctx) w Γ last) :
    ∃ v, call.evalReturns (bare ctx) last = .ok [("caller", .bytes 32 v)] ∧
      (callerWires caller).map w.native = [scalar (high v), scalar (low v)] := by
  unfold returnsCaller at declared
  split at declared <;> try contradiction
  rename_i value span shape
  rw [Bool.and_eq_true, decide_eq_true_eq] at declared
  obtain ⟨named, wires⟩ := declared
  split at wires <;> try contradiction
  rename_i hi lo found
  obtain ⟨v, at_, is⟩ := bound _ _ _ found
  refine ⟨v, ?_, ?_⟩
  · have value : value.eval (bare ctx) last = .ok v :=
      (refOf_eval named).trans (ref_eval (ctx := bare ctx) modulus at_ is)
    unfold Entrypoint.evalReturns
    rw [shape]
    have good := is.canonical (ctx := bare ctx) modulus
    simp only [List.mapM_cons, List.mapM_nil, value]
    simp [good, bind, Except.bind, pure, Except.pure, Value.pack]
  · rw [decide_eq_true_eq.mp wires]
    simp only [List.map_cons, List.map_nil]
    rw [show w.native hi = _ from is.2.1, show w.native lo = _ from is.2.2]

/-! ### Equivalence -/

private theorem check_parts {call : Entrypoint} {caller : String}
    {circuit impact : ArtifactBytes.Bytes}
    (checked : check call caller circuit impact = Bool.true) : ∃ steps plan c,
      decodeBytes (callerWires caller) circuit = .ok steps ∧
      planBytes call.name caller impact = .ok plan ∧ compileEntry steps call = some c ∧
      observable call = Bool.true ∧ validates call = Bool.true ∧
      uniqueNames (call.circuit.inputs.map (·.name)) = Bool.true ∧
      returnsCaller call caller c.symbols = Bool.true ∧ agrees call c plan = Bool.true ∧
      publishes steps call c = Bool.true := by
  unfold check at checked
  split at checked <;> try contradiction
  rename_i steps plan circuitOk planOk
  split at checked <;> try contradiction
  rename_i c compiled
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, g⟩ := checked
  exact ⟨steps, plan, c, circuitOk, planOk, compiled, a, b, d, e, f, g⟩

private theorem input_names {inputs : List Input} {p : Piece}
    (compiled : compileInputs steps inputs = some p) :
    p.binds.map Prod.fst = inputs.map (·.name) := by
  induction inputs generalizing p with
  | nil => cases compiled; rfl
  | cons input inputs ih =>
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨f, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    rw [List.map_cons, List.map_cons, ih tail]

private theorem undeclared {inputs : List Input}
    (declared : ∀ item ∈ env, inputs.any (·.name == item.1) = Bool.true) (n : String)
    (away : n ∉ inputs.map (·.name)) : env.lookup n = none := by
  cases found : env.lookup n with
  | none => rfl
  | some v =>
    obtain ⟨input, inside, same⟩ := List.any_eq_true.mp (declared _ (mem_of_lookup found))
    exact absurd (List.mem_map.mpr ⟨input, inside, beq_iff_eq.mp same⟩) away

variable {call : Entrypoint} {caller : String} {circuit impact : ArtifactBytes.Bytes}
  {streams : InputStreams} {prior : List Cell} {returned : List Scalar} {last : Machine}

/-- A successful source call has an accepted native call. The witness is built from the
call. No premise mentions it. -/
theorem to_accepted (checked : check call caller circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs)
    (source : Called call ctx state streams prior returned last) :
    Accepted call caller circuit impact ctx hash xs streams prior returned last := by
  obtain ⟨steps, plan, c, circuitOk, planOk, compiled, observed, valid, _, declared, agree,
    published⟩ := check_parts checked
  obtain ⟨env, outputs, made, final, next, log, successor, address, presented, run, ran, seen,
    rfl, after, rfl, answer, rfl⟩ := source
  obtain ⟨_, _, names, typed, constraints, produced⟩ := circuit_iff.mp ran
  obtain ⟨i, k, o, e, reads, parts⟩ := compile_parts compiled
  have offered : ∀ input ∈ call.circuit.inputs, Offered (bare ctx) env input :=
    fun input inside => typed_offered (inputs_known parts.inputs input inside).1
      (presented input inside) modulus (typed input inside)
  obtain ⟨defined, supplied, wired⟩ := assign_supplies compiled offered seen
  obtain ⟨made', final', next', log', successor', both⟩ := call_ran (ctx := bare ctx)
    (hash := hash) (state := entering state) (xs := xs) (prior := prior) compiled modulus
    ⟨rfl, rfl⟩ defined supplied (undeclared names) encoded
    (.inr ⟨law, (constraints_bare _).trans constraints,
      made, final, next, log,
      (evaluated_bare _).trans produced, seen, wired⟩)
  cases Except.ok.inj (((evaluated_bare _).trans produced).symm.trans both.outputs)
  cases Except.ok.inj (seen.symm.trans both.effects)
  cases Option.some.inj (after.symm.trans both.encoded)
  obtain ⟨v, value, wires⟩ := returns_caller modulus declared both.bound
  obtain ⟨made', final', log', results, again, seen', value', rfl⟩ := (run_iff observed).mp run
  cases Except.ok.inj (ran.symm.trans again)
  cases Except.ok.inj (seen.symm.trans seen')
  cases Except.ok.inj (value.symm.trans value')
  rw [List.getLast?_append, List.getLast?_singleton, Option.some_or] at answer
  cases answer
  have ran := (plan_run (ctx := ctx) agree).mpr ⟨both.tests, both.moved⟩
  exact ⟨steps, c, plan, _, circuitOk, compiled, planOk,
    ⟨modulus, both.rows, both.publicTape.symm, both.privateTape.symm⟩, ran,
    plan_groups (hash := hash) agree published both.rows ran, wires.symm⟩

/-- An accepted native call has a successful source call. No law of the hash or curve
oracles is assumed. -/
theorem to_called (checked : check call caller circuit impact = Bool.true)
    (encoded : encodeState state = some xs)
    (native : Accepted call caller circuit impact ctx hash xs streams prior returned last) :
    Called call ctx state streams prior returned last := by
  obtain ⟨steps, plan, c, circuitOk, planOk, compiled, observed, valid, unique, declared, agree,
    _⟩ := check_parts checked
  obtain ⟨_, _, _, w, circuitOk', compiled', planOk', sat, ran, _, rfl⟩ := native
  cases Except.ok.inj (circuitOk.symm.trans circuitOk')
  cases Option.some.inj (compiled.symm.trans compiled')
  cases Except.ok.inj (planOk.symm.trans planOk')
  obtain ⟨modulus, rows, publicInputs, privateInputs⟩ := sat
  obtain ⟨i, k, o, e, reads, parts⟩ := compile_parts compiled
  have defined : ∀ step ∈ steps, Defines (bare ctx) w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  have distinct : (call.circuit.inputs.map (·.name)).Nodup := by
    have both := parts.distinct
    rw [List.map_append, List.nodup_append, input_names parts.inputs] at both
    exact both.2.1
  obtain ⟨env, names, supplied⟩ := inputs_recover (ctx := bare ctx) (hash := hash) modulus defined
    rows parts.inputs distinct
  have declaredNames : ∀ item ∈ env,
      call.circuit.inputs.any (·.name == item.1) = Bool.true := by
    intro item inside
    have : item.1 ∈ call.circuit.inputs.map (·.name) := names ▸ List.mem_map_of_mem inside
    obtain ⟨input, there, same⟩ := List.mem_map.mp this
    exact List.any_eq_true.mpr ⟨input, there, beq_iff_eq.mpr same⟩
  obtain ⟨made, final, next, log, successor, both⟩ := call_ran (ctx := bare ctx) (hash := hash)
    (state := entering state) (prior := prior) compiled modulus ⟨rfl, rfl⟩ defined supplied
    (undeclared declaredNames) encoded (.inl ⟨rows, _, ((plan_run agree).mp ran).2⟩)
  cases Option.some.inj (((plan_run agree).mp ran).2.symm.trans both.moved)
  obtain ⟨v, value, wires⟩ := returns_caller modulus declared both.bound
  have source : call.circuit.run ctx env = .ok made := circuit_iff.mpr
    ⟨validate_ok valid modulus, names ▸ unique, declaredNames, fun input inside =>
      let ⟨_, at_, carries⟩ := supplied input inside
      supplied_typed (inputs_known parts.inputs input inside).1 modulus at_ carries.admitted,
      (constraints_bare _).symm.trans both.constraints,
      (evaluated_bare _).symm.trans both.outputs⟩
  refine ⟨env, _, made, final, next, log, successor, v, ?_,
    (run_iff observed).mpr ⟨made, final, log, _, source, both.effects, value, rfl⟩, source,
    both.effects, ?_, both.encoded, rfl, ?_, wires⟩
  · intro input inside x y point
    obtain ⟨u, at_, carries⟩ := supplied input inside
    have good := carries.admitted
    have kind := (inputs_known parts.inputs input inside).1
    obtain ⟨name, ty, visibility, span⟩ := input
    have same := Option.some.inj (at_.symm.trans point)
    cases ty
    case foreign => cases kind
    all_goals cases same
    exact good.2
  · obtain ⟨publicValues, privateValues⟩ := streams
    rw [show publicValues = _ from publicInputs, show privateValues = _ from privateInputs,
      both.publicTape, both.privateTape]
  · rw [List.getLast?_append, List.getLast?_singleton, Option.some_or]

/-- The checked circuit and plan accept exactly the source calls. -/
theorem iff_source (checked : check call caller circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Accepted call caller circuit impact ctx hash xs streams prior returned last ↔
      Called call ctx state streams prior returned last :=
  ⟨to_called checked encoded, to_accepted checked modulus law hash encoded⟩

end OpenZeppelinPort.ConfidentialTokenNative
