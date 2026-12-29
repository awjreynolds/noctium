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
open Zkir (Constraint Witness)
open Zkir.Constraint (Holds Tested)
open ConfidentialTokenBurnFrom.NativeEscrow (start)

/-! ### The check -/

/-- The source validator accepts the circuit. -/
def validates (call : Entrypoint) : _root_.Bool :=
  (call.circuit.validate (evaluationCapabilities {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unavailable" })).toOption.isSome

/-- Both operands of any disclosed difference that is written to a cell. When the first operand
is a public read of that cell, the old and new values reveal the second, even if the circuit
takes it as a private input. This definition does not check that the first operand is such a
read. `scripts/proofs/TokenCallNative.lean` pins the private names that the plan's host may
read for each of the 15 instances: `value` for `burn` and `burnFrom`, and none for the rest. -/
def disclosed : Effect → List String
  | .writeCell _ _ (.disclose _ (.usub (.ref a) (.ref b))) => [a, b]
  | _ => []

/-- The private inputs that the source does not disclose. They stay in the circuit. -/
def hidden (call : Entrypoint) : List String :=
  ((call.circuit.inputs.filter fun i => i.visibility = .«private»).map (·.name)).filter
    fun name => !(call.effects.flatMap disclosed).contains name

/-- The names that the host may read. -/
def published (hidden : List String) (symbols : Symbols) : Symbols :=
  symbols.filter fun s => !hidden.contains s.1

/-- The host environment of a plan. Each public value is read from the circuit's wires. -/
def hostView (w : Witness) (call : Entrypoint) (c : Compiled) : EvalEnv :=
  host w (published (hidden call) c.symbols)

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
  let names := (published (hidden call) c.symbols).map Prod.fst
  declarations call c = some plan.reads && plan.tests = c.tests &&
    plan.items.map Item.plain = c.items &&
    c.tests.all (·.refs.all names.contains) && c.items.all (·.refs.all names.contains)

/-- The circuit's Impact rows carry the plan's operations, in order and without a remainder. -/
def publishes (steps : List Constraint) (call : Entrypoint) (c : Compiled) : _root_.Bool :=
  tied steps (published (hidden call) c.symbols) c.items (steps.filterMap impactRow)

def check (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes) : _root_.Bool :=
  match decodeBytes circuit, planBytes call impact with
  | .ok steps, .ok plan => match compileEntry steps call with
    | some c => observable call && validates call &&
      uniqueNames (call.circuit.inputs.map (·.name)) && agrees call c plan &&
      publishes steps call c
    | none => Bool.false
  | _, _ => Bool.false

/-! ### The statement -/

/-- The host checks every condition and then runs every item. -/
def Plan.run (plan : Plan) (ctx : EvalContext) (view : EvalEnv) (m : Machine) :
    Option Machine :=
  if plan.tests.all (·.passes ctx view) then runItems ctx view plan.items m else none

/-- An accepted native call of these bytes for an entering ledger, transcript and trace. The
circuit's public transcript groups are those of the plan's own instructions. The returned
fields are the operands of the circuit's return row. -/
def Accepted (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes)
    (ctx : EvalContext) (hash : Hash) (xs : Ledger) (streams : InputStreams)
    (prior : List Cell) (returned : List Scalar) (last : Machine) : Prop :=
  ∃ steps c plan w, decodeBytes circuit = .ok steps ∧
    compileEntry steps call = some c ∧ planBytes call impact = .ok plan ∧
    Satisfies ctx hash steps w streams ∧
    plan.run ctx (hostView w call c) (start xs prior) = some last ∧
    itemsGroups ctx (hostView w call c) plan.items = some (circuitGroups w steps) ∧
    returned = (returnRow steps).map (·.read w.native)

/-- A native transcript presents a point by the coordinates that it decodes from. -/
def Presented (ctx : EvalContext) (env : EvalEnv) (inputs : List Input) : Prop :=
  ∀ input ∈ inputs, ∀ x y, env.lookup input.name = some (.jubjubPoint x y) →
    ctx.jubjub.fromCoordinates x y = .ok (x, y)

/-- A successful source call with the transcript, observations, successor and returned values
that it has. It mentions neither a witness nor a decoded artifact. -/
def Called (call : Entrypoint) (ctx : EvalContext) (state : LedgerState)
    (streams : InputStreams) (prior : List Cell) (returned : List Scalar) (last : Machine) :
    Prop :=
  ∃ (env outputs made values final : EvalEnv) (next : LedgerState) (log : List Event)
      (successor : Ledger),
    Presented ctx env call.circuit.inputs ∧ call.run ctx env state = .ok (outputs, next) ∧
    call.circuit.run ctx env = .ok made ∧
    observe ctx (guarded call) (made ++ env) (entering state) = .ok (final, next, log) ∧
    streams = ⟨argumentTape .«public» call.circuit.inputs env ++ log.flatMap Event.tape,
      argumentTape .«private» call.circuit.inputs env⟩ ∧
    encodeState next = some successor ∧
    last = start successor (prior ++ argumentCells call.circuit.inputs env ++
      log.flatMap Event.cells) ∧
    outputs = made ++ values ∧ returned = returnTape values

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint} {Γ : Symbols}
  {env : EvalEnv} {state : LedgerState} {xs : Ledger}

/-! ### The plan -/

private theorem view_same (w : Witness) (hidden : List String) (Γ : Symbols) :
    ∀ n ∈ (published hidden Γ).map Prod.fst,
      (host w (published hidden Γ)).lookup n = (host w Γ).lookup n := by
  let keep (n : String) := !hidden.contains n
  have all (n : String) (kept : keep n = Bool.true) :
      (host w (published hidden Γ)).lookup n = (host w Γ).lookup n := by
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
        rw [show (!hidden.contains s.1) = Bool.true from this, ite_eq_left rfl,
          List.map_cons, List.lookup_cons, List.lookup_cons, same]
  intro n inside
  obtain ⟨s, kept, rfl⟩ := List.mem_map.mp inside
  exact all s.1 (List.mem_filter.mp kept).2

private theorem plan_run {call : Entrypoint} {c : Compiled} {plan : Plan}
    (agree : agrees call c plan = Bool.true) {m last : Machine} :
    plan.run ctx (hostView w call c) m = some last ↔
      (∀ t ∈ c.tests, t.passes ctx (host w c.symbols) = Bool.true) ∧
        runItems ctx (host w c.symbols) c.items m = some last := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at agree
  obtain ⟨⟨⟨⟨_, tests⟩, items⟩, testNames⟩, itemNames⟩ := agree
  have alike : Alike ctx ctx ((published (hidden call) c.symbols).map Prod.fst)
      (hostView w call c) (host w c.symbols) := fun t known =>
    alike_names (view_same w _ _) t known
  have run : runItems ctx (hostView w call c) plan.items m =
      runItems ctx (host w c.symbols) c.items m := by
    rw [← runItems_plain, items]
    exact runItems_alike alike itemNames m
  have pass : plan.tests.all (·.passes ctx (hostView w call c)) = Bool.true ↔
      ∀ t ∈ c.tests, t.passes ctx (host w c.symbols) = Bool.true := by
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
  unfold validates at valid
  unfold evaluationCapabilities at valid ⊢
  rw [modulus]
  revert valid
  cases call.circuit.validate _ with
  | error _ => exact nofun
  | ok _ => exact fun _ => rfl

private theorem typed_offered {input : Input} (kind : hosted input.ty = Bool.true)
    (presented : ∀ x y, env.lookup input.name = some (.jubjubPoint x y) →
      ctx.jubjub.fromCoordinates x y = .ok (x, y))
    (modulus : ctx.modulus = Field.modulus)
    (typed : Typed ctx env input) : Offered ctx env input := by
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
  all_goals exact good

private theorem supplied_typed {input : Input} (kind : hosted input.ty = Bool.true)
    (modulus : ctx.modulus = Field.modulus) {v : input.ty.Denote}
    (at_ : env.lookup input.name = some (Value.pack input.ty v))
    (good : Admitted ctx input.ty v) : Typed ctx env input := by
  refine ⟨v, by rw [at_]; exact admitted_back kind good, ?_⟩
  obtain ⟨name, ty, visibility, span⟩ := input
  cases ty
  case jubjubPoint =>
    obtain ⟨⟨x, y, valid⟩, _⟩ := good
    have valid : ctx.jubjub.pointValid v = .ok () := valid
    simp [canonical_eq, modulus, x, y, valid, Except.isOk, Except.toBool]
  all_goals exact good

/-! ### Equivalence -/

private theorem check_parts {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes}
    (checked : check call circuit impact = Bool.true) : ∃ steps plan c,
      decodeBytes circuit = .ok steps ∧ planBytes call impact = .ok plan ∧
      compileEntry steps call = some c ∧ observable call = Bool.true ∧
      validates call = Bool.true ∧ uniqueNames (call.circuit.inputs.map (·.name)) = Bool.true ∧
      agrees call c plan = Bool.true ∧ publishes steps call c = Bool.true := by
  unfold check at checked
  split at checked <;> try contradiction
  rename_i steps plan circuitOk planOk
  split at checked <;> try contradiction
  rename_i c compiled
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩ := checked
  exact ⟨steps, plan, c, circuitOk, planOk, compiled, a, b, d, e, f⟩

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

variable {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes}
  {streams : InputStreams} {prior : List Cell} {returned : List Scalar} {last : Machine}

/-- A successful source call has an accepted native call. The witness is built from the
call. No premise mentions it. -/
theorem to_accepted (checked : check call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs)
    (source : Called call ctx state streams prior returned last) :
    Accepted call circuit impact ctx hash xs streams prior returned last := by
  obtain ⟨steps, plan, c, circuitOk, planOk, compiled, observed, valid, _, agree, published⟩ :=
    check_parts checked
  obtain ⟨env, outputs, made, values, final, next, log, successor, presented, run, ran, seen,
    rfl, after, rfl, answer, rfl⟩ := source
  obtain ⟨made', final', log', values', again, seen', returns, results⟩ := (run_iff observed).mp run
  cases Except.ok.inj (ran.symm.trans again)
  cases Except.ok.inj (seen.symm.trans seen')
  cases List.append_cancel_left (answer.symm.trans results)
  obtain ⟨_, _, names, typed, constraints, produced⟩ := circuit_iff.mp ran
  obtain ⟨i, k, o, e, r, reads, parts⟩ := compile_parts compiled
  have offered : ∀ input ∈ call.circuit.inputs, Offered ctx env input :=
    fun input inside => typed_offered (inputs_known parts.inputs input inside).1
      (presented input inside) modulus (typed input inside)
  obtain ⟨defined, supplied, wired⟩ := assign_supplies compiled offered seen
  obtain ⟨made', final', values', next', log', successor', both⟩ := call_ran (ctx := ctx)
    (hash := hash) (state := entering state) (xs := xs) (prior := prior) compiled modulus
    defined supplied (undeclared names) encoded
    (.inr ⟨law, constraints,
      made, final, values, next, log, produced, seen, returns, wired⟩)
  cases Except.ok.inj (produced.symm.trans both.outputs)
  cases Except.ok.inj (seen.symm.trans both.effects)
  cases Option.some.inj (after.symm.trans both.encoded)
  cases Except.ok.inj (returns.symm.trans both.returns)
  have ran := (plan_run (ctx := ctx) agree).mpr ⟨both.tests, both.moved⟩
  exact ⟨steps, c, plan, _, circuitOk, compiled, planOk,
    ⟨modulus, both.rows, both.tested, both.publicTape.symm, both.privateTape.symm⟩, ran,
    plan_groups (hash := hash) agree published both.rows ran, both.answer.symm⟩

/-- The constraints of a checked circuit imply the additional tests of the pinned VM. So `Accepted`
asks no more of a circuit whose plan runs than its constraints do. -/
theorem constraints_suffice (checked : check call circuit impact = Bool.true)
    (encoded : encodeState state = some xs) (decoded : decodeBytes circuit = .ok steps)
    {c : Compiled} (compiled : compileEntry steps call = some c)
    {plan : Plan} (planned : planBytes call impact = .ok plan)
    (modulus : ctx.modulus = Field.modulus) (rows : ∀ step ∈ steps, Holds ctx hash w step)
    (ran : plan.run ctx (hostView w call c) (start xs prior) = some last) :
    ∀ step ∈ steps, Tested w step := by
  obtain ⟨_, _, _, decoded', planned', compiled', _, _, _, agree, _⟩ := check_parts checked
  cases Except.ok.inj (decoded.symm.trans decoded')
  cases Except.ok.inj (planned.symm.trans planned')
  cases Option.some.inj (compiled.symm.trans compiled')
  obtain ⟨i, k, o, e, r, reads, parts⟩ := compile_parts compiled
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  have distinct : (call.circuit.inputs.map (·.name)).Nodup := by
    have both := parts.distinct
    rw [List.map_append, List.nodup_append, input_names parts.inputs] at both
    exact both.2.1
  obtain ⟨env, names, supplied⟩ := inputs_recover (ctx := ctx) (hash := hash) modulus defined
    rows parts.inputs distinct
  have declared : ∀ item ∈ env, call.circuit.inputs.any (·.name == item.1) = Bool.true := by
    intro item inside
    have : item.1 ∈ call.circuit.inputs.map (·.name) := names ▸ List.mem_map_of_mem inside
    obtain ⟨input, there, same⟩ := List.mem_map.mp this
    exact List.any_eq_true.mpr ⟨input, there, beq_iff_eq.mpr same⟩
  obtain ⟨_, _, _, _, _, _, both⟩ := call_ran (ctx := ctx) (hash := hash)
    (state := entering state) (prior := prior) compiled modulus defined supplied
    (undeclared declared) encoded (.inl ⟨rows, _, ((plan_run agree).mp ran).2⟩)
  exact both.tested

/-- An accepted native call has a successful source call. No law of the hash or curve
oracles is assumed. -/
theorem to_called (checked : check call circuit impact = Bool.true)
    (encoded : encodeState state = some xs)
    (native : Accepted call circuit impact ctx hash xs streams prior returned last) :
    Called call ctx state streams prior returned last := by
  obtain ⟨steps, plan, c, circuitOk, planOk, compiled, observed, valid, unique, agree, _⟩ :=
    check_parts checked
  obtain ⟨_, _, _, w, circuitOk', compiled', planOk', sat, ran, _, rfl⟩ := native
  cases Except.ok.inj (circuitOk.symm.trans circuitOk')
  cases Option.some.inj (compiled.symm.trans compiled')
  cases Except.ok.inj (planOk.symm.trans planOk')
  obtain ⟨modulus, rows, _, publicInputs, privateInputs⟩ := sat
  obtain ⟨i, k, o, e, r, reads, parts⟩ := compile_parts compiled
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  have distinct : (call.circuit.inputs.map (·.name)).Nodup := by
    have both := parts.distinct
    rw [List.map_append, List.nodup_append, input_names parts.inputs] at both
    exact both.2.1
  obtain ⟨env, names, supplied⟩ := inputs_recover (ctx := ctx) (hash := hash) modulus defined
    rows parts.inputs distinct
  have declaredNames : ∀ item ∈ env,
      call.circuit.inputs.any (·.name == item.1) = Bool.true := by
    intro item inside
    have : item.1 ∈ call.circuit.inputs.map (·.name) := names ▸ List.mem_map_of_mem inside
    obtain ⟨input, there, same⟩ := List.mem_map.mp this
    exact List.any_eq_true.mpr ⟨input, there, beq_iff_eq.mpr same⟩
  obtain ⟨made, final, values, next, log, successor, both⟩ := call_ran (ctx := ctx)
    (hash := hash) (state := entering state) (prior := prior) compiled modulus
    defined supplied (undeclared declaredNames) encoded
    (.inl ⟨rows, _, ((plan_run agree).mp ran).2⟩)
  cases Option.some.inj (((plan_run agree).mp ran).2.symm.trans both.moved)
  have source : call.circuit.run ctx env = .ok made := circuit_iff.mpr
    ⟨validate_ok valid modulus, names ▸ unique, declaredNames, fun input inside =>
      let ⟨_, at_, carries⟩ := supplied input inside
      supplied_typed (inputs_known parts.inputs input inside).1 modulus at_ carries.admitted,
      both.constraints,
      both.outputs⟩
  refine ⟨env, _, made, values, final, next, log, successor, ?_,
    (run_iff observed).mpr ⟨made, final, log, _, source, both.effects, both.returns, rfl⟩, source,
    both.effects, ?_, both.encoded, rfl, rfl, both.answer⟩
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

/-- The checked circuit and plan accept exactly the source calls. -/
theorem iff_source (checked : check call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Accepted call circuit impact ctx hash xs streams prior returned last ↔
      Called call ctx state streams prior returned last :=
  ⟨to_called checked encoded, to_accepted checked modulus law hash encoded⟩

end OpenZeppelinPort.ConfidentialTokenNative
