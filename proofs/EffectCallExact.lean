import proofs.EffectCallTyped
import proofs.EffectCallWitness

/-! A Boolean check of one entrypoint against its circuit bytes, and its meaning. When the
check passes, the circuit accepts exactly the calls that the source entrypoint accepts, with
the same transcript, contract state, events and returned value.

The native side is the decoded circuit: its rows accept, and the ledger instructions that it
publishes run. The Impact plan file, gas, storage limits and the byte order of the transcript
segments are outside the statement. -/
namespace Noctium.EffectCall

open Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open Zkir (Constraint Witness)
open Zkir.Constraint (Holds Tested)

/-! ### The check -/

/-- The source validator accepts the circuit. -/
def validates (call : Entrypoint) : _root_.Bool :=
  (call.circuit.validate (evaluationCapabilities {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unavailable" })).toOption.isSome

/-- An empty container, a zero counter, a default scalar or a record of defaults. -/
def initialTree : LedgerValueType → LedgerValue
  | .scalar ty => .scalar (Value.pack ty (defaultDenote ty))
  | .numberedSet _ => .map [(.uint 255 0, .scalar (.uint (2 ^ 64 - 1) 0)), (.uint 255 1, .map [])]
  | .counter => .scalar (.uint (2 ^ 64 - 1) 0)
  | .composite env type => .composite type
    (((recordTypes env type).getD []).map fun ty => Value.pack ty (defaultDenote ty))
  | .list .. => .list []
  | _ => .map []

/-- One state of the declarations. It witnesses that the statement has an instance. -/
def initial (decls : List StateDecl) : LedgerState where
  cells := decls.filterMap fun d => match d.kind with
    | .cell ty => some (d.name, Value.pack ty (defaultDenote ty))
    | _ => none
  maps := decls.filterMap fun d => match d.kind with
    | .map .. => some (d.name, [])
    | _ => none
  trees := decls.filterMap fun d => match d.kind with
    | .tree s => some (d.name, initialTree s)
    | _ => none

/-- Every well-typed state has an encoding, and the inputs have at least one value. -/
def applicable (decls : List StateDecl) (inputs : List Input) : _root_.Bool :=
  storable decls && (encodeState decls (initial decls)).isSome &&
    inputs.all fun i => (encodeValue i.ty (Value.pack i.ty (defaultDenote i.ty))).isSome

def checkCellLimit (name op : String) (size limit : Nat) : Except String Unit := do
  unless size ≤ limit do
    throw s!"{name}: {op} needs up to {size} bytes, limit {limit}"

def checkSizesAt (eqBytes logBytes : Nat) (call : Entrypoint) : Except String Unit := do
  for effect in call.effects do
    match effect with
    | .mapIsEmpty .. => checkCellLimit call.name "eq" (maxCellSize 8) eqBytes
    | .emitEvent kind _ => checkCellLimit call.name "log" (maxLogSize kind.payloadSize) logBytes
    | _ => pure ()

def checkSizes : Entrypoint → Except String Unit := checkSizesAt eqLimit logLimit

/-- Every requirement of `check` except that the call leaves the query context alone. -/
def checkIn (decls : List StateDecl) (call : Entrypoint) (circuit : ArtifactBytes.Bytes) :
    _root_.Bool :=
  match circuitRows circuit with
  | .ok steps => match compileParts steps decls call with
    | some p => accounts steps call p && observable call && validates call &&
      uniqueNames (call.circuit.inputs.map (·.name)) && (decls.map (·.name)).Nodup &&
      applicable decls call.circuit.inputs && (checkSizes call).toOption.isSome
    | none => Bool.false
  | .error _ => Bool.false

/-- No effect reads the query context. -/
def grounded (call : Entrypoint) : _root_.Bool :=
  (conditional call).all fun item => !contextual item.1

def check (decls : List StateDecl) (call : Entrypoint) (circuit : ArtifactBytes.Bytes) :
    _root_.Bool :=
  checkIn decls call circuit && grounded call

/-! ### The statement -/

/-- What a caller observes: the transcript, the final contract state, the event log and the
returned field elements. -/
structure Outcome where
  streams : InputStreams
  state : List Node
  events : List Node
  returned : List Scalar

/-- The circuit accepts these transcripts, and the ledger instructions that it publishes run
from the given state and event log. -/
def Accepted (circuit : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash)
    (xs : List Node) (prior : List (EventKind × List Nat)) (out : Outcome) : Prop :=
  ∃ steps w, circuitRows circuit = .ok steps ∧ Satisfies ctx hash steps w out.streams ∧
    execute (published w steps) (holding [] xs prior) =
      some ⟨[(Bool.true, .array out.state)], out.events, 0⟩ ∧
    out.returned = (returnRow steps).map (·.read w.native)

/-- `Accepted` above a lower stack, which the call reads and leaves as it was. -/
def AcceptedIn (circuit : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash)
    (below : List (_root_.Bool × Node)) (xs : List Node) (prior : List (EventKind × List Nat))
    (out : Outcome) : Prop :=
  ∃ steps w, circuitRows circuit = .ok steps ∧ Satisfies ctx hash steps w out.streams ∧
    execute (published w steps) (holding below xs prior) =
      some ⟨(Bool.true, .array out.state) :: below, out.events, 0⟩ ∧
    out.returned = (returnRow steps).map (·.read w.native)

theorem accepted_unshared {bytes : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
    {xs : List Node} {prior : List (EventKind × List Nat)} {out : Outcome} :
    Accepted bytes ctx hash xs prior out ↔
      ∃ steps w, unsharedRows bytes = .ok steps ∧ Satisfies ctx hash steps w out.streams ∧
        execute (published w steps) (holding [] xs prior) =
          some ⟨[(Bool.true, .array out.state)], out.events, 0⟩ ∧
        out.returned = (returnRow steps).map (·.read w.native) := by
  unfold Accepted circuitRows
  cases decoded : unsharedRows bytes with
  | error _ => simp [Except.map]
  | ok steps =>
    simp only [Except.map, Except.ok.injEq]
    constructor
    · rintro ⟨_, w, rfl, sat, ran, returned⟩
      obtain ⟨original, _, pub, ret⟩ := shareGuards_exact (.inr sat)
      rw [pub] at ran
      rw [ret] at returned
      exact ⟨_, w, rfl, original, ran, returned⟩
    · rintro ⟨_, w, rfl, sat, ran, returned⟩
      obtain ⟨_, shared, pub, ret⟩ := shareGuards_exact (.inl sat)
      exact ⟨_, w, rfl, shared, by rw [pub]; exact ran, by rw [ret]; exact returned⟩

/-- The source call with the arguments `env` succeeds and has this outcome. It mentions
neither a witness nor a decoded circuit. -/
def CalledWith (decls : List StateDecl) (call : Entrypoint) (ctx : EvalContext)
    (state : LedgerState) (env : EvalEnv) (out : Outcome) : Prop :=
  ∃ (made final results : EvalEnv) (next : LedgerState) (log : List Seen),
    call.run ctx env state = .ok (made ++ results, next) ∧
    call.circuit.run ctx env = .ok made ∧
    observe ctx (conditional call) (made ++ env) (entering state) =
      .ok (final, next, log) ∧
    call.evalReturns ctx final = .ok results ∧
    out.streams = ⟨argumentTape .«public» call.circuit.inputs env ++ log.flatMap Seen.tape,
      argumentTape .«private» call.circuit.inputs env⟩ ∧
    encodeState decls next = some out.state ∧
    out.events = next.events.map eventNode ∧
    out.returned = results.flatMap fun r => valueFields r.2

/-- Some source call succeeds with this outcome. -/
def Called (decls : List StateDecl) (call : Entrypoint) (ctx : EvalContext)
    (state : LedgerState) (out : Outcome) : Prop :=
  ∃ env, CalledWith decls call ctx state env out

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint}
  {env : EvalEnv} {state : LedgerState} {xs : List Node} {decls : List StateDecl}
  {call : Entrypoint} {circuit : ArtifactBytes.Bytes} {out : Outcome}
  {below : List (_root_.Bool × Node)}

/-! ### The circuit -/

private theorem validate_ok (valid : validates call = Bool.true)
    (modulus : ctx.modulus = Field.modulus) :
    call.circuit.validate (evaluationCapabilities ctx) = .ok () := by
  unfold validates at valid
  unfold evaluationCapabilities at valid ⊢
  rw [modulus]
  revert valid
  cases call.circuit.validate _ with
  | error _ => exact nofun
  | ok _ => exact fun _ => rfl

theorem pack_as {ty : Ty} {value : Value} {v : ty.Denote}
    (kind : hosted ty = Bool.true) (as_ : value.as ty = some v) : value = Value.pack ty v := by
  unfold hosted at kind
  split at kind <;> try contradiction
  all_goals cases value <;> simp_all [Value.as, Value.pack]

private theorem typed_offered {input : Input} (kind : hosted input.ty = Bool.true)
    (typed : Typed ctx env input) : Offered ctx env input := by
  obtain ⟨v, raw, good⟩ := typed
  obtain ⟨value, at_, as_⟩ := Option.bind_eq_some_iff.mp raw
  cases pack_as kind as_
  exact ⟨v, at_, (admitted_iff kind).mpr good⟩

private theorem supplied_typed {input : Input} (kind : hosted input.ty = Bool.true)
    {v : input.ty.Denote} (at_ : env.lookup input.name = some (Value.pack input.ty v))
    (good : Admitted ctx input.ty v) : Typed ctx env input := by
  have canon := (admitted_iff kind).mp good
  exact ⟨v, by rw [at_]; exact admitted_back kind canon, canon⟩

theorem checkIn_parts (checked : checkIn decls call circuit = Bool.true) : ∃ steps p,
    circuitRows circuit = .ok steps ∧ compileParts steps decls call = some p ∧
      accounts steps call p = Bool.true ∧ observable call = Bool.true ∧
      validates call = Bool.true ∧ uniqueNames (call.circuit.inputs.map (·.name)) = Bool.true ∧
      (decls.map (·.name)).Nodup ∧ applicable decls call.circuit.inputs = Bool.true := by
  unfold checkIn at checked
  split at checked <;> try contradiction
  rename_i steps decoded
  split at checked <;> try contradiction
  rename_i p compiled
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, _⟩ := checked
  exact ⟨steps, p, decoded, compiled, a, b, c, d, e, f⟩

theorem check_in (checked : check decls call circuit = Bool.true) :
    checkIn decls call circuit = Bool.true ∧
      ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below := by
  rw [check, Bool.and_eq_true] at checked
  refine ⟨checked.1, fun item inside reads => ?_⟩
  have := List.all_eq_true.mp checked.2 item inside
  rw [reads] at this
  cases this

theorem check_parts (checked : check decls call circuit = Bool.true) : ∃ steps p,
    circuitRows circuit = .ok steps ∧ compileParts steps decls call = some p ∧
      accounts steps call p = Bool.true ∧ observable call = Bool.true ∧
      validates call = Bool.true ∧ uniqueNames (call.circuit.inputs.map (·.name)) = Bool.true ∧
      (decls.map (·.name)).Nodup ∧ applicable decls call.circuit.inputs = Bool.true := by
  rw [check, Bool.and_eq_true] at checked
  exact checkIn_parts checked.1


theorem parts_inputs {p : Parts} (compiled : compileParts steps decls call = some p)
    (accounted : accounts steps call p = Bool.true) :
    compileInputs steps call.circuit.inputs = some p.inputs ∧
      (call.circuit.inputs.map (·.name)).Nodup := by
  have first : compileInputs steps call.circuit.inputs = some p.inputs := by
    obtain ⟨i, inputs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨k, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨o, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨final, slices⟩, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨r, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨arguments, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact inputs
  simp only [accounts, Bool.and_eq_true, decide_eq_true_eq] at accounted
  have distinct := accounted.1.1.1.1.1.1.1.1
  rw [List.map_append, List.nodup_append, input_names first] at distinct
  exact ⟨first, distinct.2.1⟩

theorem parts_outputs {p : Parts} (compiled : compileParts steps decls call = some p) :
    compileOutputs steps p.inputs.binds call.circuit.outputs = some p.outputs := by
  obtain ⟨i, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨k, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨o, outputs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨final, slices⟩, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨r, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨arguments, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  exact outputs

/-! ### The premises can hold -/

/-- An accepted contract has an encodable state, and its inputs have canonical values. -/
theorem check_applicable (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) :
    (∃ state xs, encodeState decls state = some xs) ∧ ∃ env : EvalEnv,
      env.map Prod.fst = call.circuit.inputs.map (·.name) ∧
        ∀ input ∈ call.circuit.inputs, Typed ctx env input := by
  obtain ⟨_, _, _, compiled, accounted, _, _, _, _, usable⟩ := check_parts checked
  rw [applicable, Bool.and_eq_true, Bool.and_eq_true] at usable
  obtain ⟨xs, encoded⟩ := Option.isSome_iff_exists.mp usable.1.2
  refine ⟨⟨_, xs, encoded⟩, ?_⟩
  have each := List.all_eq_true.mp usable.2
  have distinct := (parts_inputs compiled accounted).2
  clear usable accounted compiled checked
  generalize call.circuit.inputs = inputs at each distinct ⊢
  induction inputs with
  | nil => exact ⟨[], rfl, nofun⟩
  | cons input inputs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨env, names, typed⟩ := ih (fun i inside => each i (List.mem_cons_of_mem _ inside))
      distinct.2
    obtain ⟨c, enc⟩ := Option.isSome_iff_exists.mp (each input List.mem_cons_self)
    obtain ⟨v, same, back, canon⟩ := encodeValue_typed (ctx := ctx) modulus enc
    refine ⟨(input.name, Value.pack input.ty v) :: env, by rw [List.map_cons, names]; rfl,
      List.forall_mem_cons.mpr ⟨⟨v, ?_, canon⟩, fun other inside => ?_⟩⟩
    · rw [List.lookup_cons_self, Option.bind_some, ← same]
      exact back
    · obtain ⟨u, raw, good⟩ := typed other inside
      refine ⟨u, ?_, good⟩
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr]
      · exact raw
      · exact fun eq => distinct.1 (eq ▸ List.mem_map_of_mem (f := (·.name)) inside)

theorem check_encodes (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) :
    (∃ xs, encodeState decls state = some xs) ↔ TypedState ctx decls state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, usable⟩ := check_parts checked
  rw [applicable, Bool.and_eq_true, Bool.and_eq_true] at usable
  exact state_encodes modulus usable.1.1

/-! ### Equivalence -/

theorem to_accepted_in (checked : checkIn decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (scene : ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below)
    (encoded : encodeState decls state = some xs)
    (source : Called decls call ctx state out) :
    AcceptedIn circuit ctx hash below xs state.events out := by
  obtain ⟨steps, p, decoded, compiled, accounted, observed, valid, _, names, _⟩ :=
    checkIn_parts checked
  obtain ⟨streams, after, events, fields⟩ := out
  obtain ⟨env, made, final, results, next, log, _, ran, seen, answered, rfl, done, rfl, rfl⟩ :=
    source
  obtain ⟨log, seen, same⟩ := observe_shift (opening call) seen
  obtain ⟨_, _, declared, typed, constraints, produced⟩ := circuit_iff.mp ran
  have inputs := (parts_inputs compiled accounted).1
  have kinds := inputs_hosted inputs
  obtain ⟨defined, supplied, carried⟩ := assign_supplies (ctx := ctx) compiled accounted
    modulus (fun input inside => typed_offered (kinds input inside)
      (typed input inside)) (start_known declared (input_names inputs)
        (output_names (parts_outputs compiled) produced)) seen
  obtain ⟨made', final', results', next', log', ys, both⟩ := call_ran (ctx := ctx)
    (hash := hash) (state := entering state) (xs := xs) compiled accounted modulus
    names defined declared supplied encoded scene
    (.inr ⟨law, constraints, made, final, next, log, results,
      produced, seen, answered, carried⟩)
  cases Except.ok.inj (produced.symm.trans both.outputs)
  cases Except.ok.inj (seen.symm.trans both.effects)
  cases Except.ok.inj (answered.symm.trans both.returns)
  cases Option.some.inj (done.symm.trans both.encoded)
  exact ⟨steps, _, decoded,
    ⟨modulus, both.rows, both.tested, (same ▸ both.publicTape).symm, both.privateTape.symm⟩,
    both.moved, both.answer.symm⟩

/-- A run of the source entrypoint with the arguments `env` has an outcome that the circuit
accepts. The next state has an encoding; that is a result here and not a premise. -/
theorem run_accepted_in (checked : checkIn decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (scene : ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below)
    (encoded : encodeState decls state = some xs) {outputs : EvalEnv} {next : LedgerState}
    (ran : call.run ctx env state = .ok (outputs, next)) :
    ∃ out, CalledWith decls call ctx state env out ∧ encodeState decls next = some out.state ∧
      AcceptedIn circuit ctx hash below xs state.events out := by
  obtain ⟨_, _, _, compiled, accounted, observed, _, _, names, _⟩ := checkIn_parts checked
  obtain ⟨made, final, log, results, made_, seen, answered, rfl⟩ := (run_iff observed).mp ran
  obtain ⟨_, shifted, _⟩ := observe_shift (opening call) seen
  obtain ⟨_, _, declared, typed, constraints, produced⟩ := circuit_iff.mp made_
  have inputs := (parts_inputs compiled accounted).1
  have kinds := inputs_hosted inputs
  obtain ⟨defined, supplied, carried⟩ := assign_supplies (ctx := ctx) compiled accounted
    modulus (fun input inside => typed_offered (kinds input inside)
      (typed input inside)) (start_known declared (input_names inputs)
        (output_names (parts_outputs compiled) produced)) shifted
  obtain ⟨_, _, _, _, _, ys, both⟩ := call_ran (ctx := ctx) (hash := hash)
    (state := entering state) (xs := xs) compiled accounted modulus names defined declared
    supplied encoded scene (.inr ⟨law, constraints, made, final, next, _, results, produced,
      shifted, answered, carried⟩)
  cases Except.ok.inj (produced.symm.trans both.outputs)
  cases Except.ok.inj (shifted.symm.trans both.effects)
  have called : CalledWith decls call ctx state env ⟨⟨_, _⟩, ys, _, _⟩ :=
    ⟨made, final, results, next, log, ran, made_, seen, answered, rfl, both.encoded, rfl, rfl⟩
  exact ⟨_, called, both.encoded,
    to_accepted_in checked modulus law hash scene encoded ⟨env, called⟩⟩

/-- A successful source call has an accepted native call. The witness is built from the
call. No premise mentions it. -/
theorem to_accepted (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (source : Called decls call ctx state out) :
    Accepted circuit ctx hash xs state.events out :=
  let ⟨checked, scene⟩ := check_in checked
  to_accepted_in checked modulus law hash scene encoded source

/-- The source run behind accepted wires. The last environment binds every name to the wires
that carry its value. -/
structure Behind (decls : List StateDecl) (call : Entrypoint) (ctx : EvalContext)
    (state : LedgerState) (w : Witness) (names : Symbols) (env final : EvalEnv) (out : Outcome) :
    Prop where
  order : env.map Prod.fst = call.circuit.inputs.map (·.name)
  called : CalledWith decls call ctx state env out
  seen : ∃ made next log, call.circuit.run ctx env = .ok made ∧
    observe ctx (conditional call) (made ++ env) (entering state) = .ok (final, next, log)
  bound : Bound ctx w names final

/-- An accepted native call has a source run behind its wires. No law of the hash or curve
oracles is assumed. -/
theorem to_behind_in (checked : checkIn decls call circuit = Bool.true)
    (scene : ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below)
    (encoded : encodeState decls state = some xs)
    (native : AcceptedIn circuit ctx hash below xs state.events out) :
    ∃ steps w p env final, circuitRows circuit = .ok steps ∧
      compileParts steps decls call = some p ∧ Satisfies ctx hash steps w out.streams ∧
      execute (published w steps) (holding below xs state.events) =
        some ⟨(Bool.true, .array out.state) :: below, out.events, 0⟩ ∧
      out.returned = (returnRow steps).map (·.read w.native) ∧
      Behind decls call ctx state w p.final env final out := by
  obtain ⟨steps, p, decoded, compiled, accounted, observed, valid, unique, names, _⟩ :=
    checkIn_parts checked
  obtain ⟨streams, after, events, fields⟩ := out
  obtain ⟨_, w, decoded', sat, ran, rfl⟩ := native
  cases Except.ok.inj (decoded.symm.trans decoded')
  obtain ⟨modulus, rows, _, publicInputs, privateInputs⟩ := id sat
  obtain ⟨inputs, distinct⟩ := parts_inputs compiled accounted
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  obtain ⟨env, envNames, supplied⟩ := inputs_recover (ctx := ctx) (hash := hash) modulus
    defined rows inputs distinct
  have declared : ∀ item ∈ env,
      call.circuit.inputs.any (·.name == item.1) = Bool.true := by
    intro item inside
    have : item.1 ∈ call.circuit.inputs.map (·.name) := envNames ▸ List.mem_map_of_mem inside
    obtain ⟨input, there, same⟩ := List.mem_map.mp this
    exact List.any_eq_true.mpr ⟨input, there, beq_iff_eq.mpr same⟩
  obtain ⟨made, final, results, next, log, ys, both⟩ := call_ran (ctx := ctx)
    (hash := hash) (state := entering state) (xs := xs) compiled accounted modulus
    names defined declared supplied encoded scene (.inl ⟨rows, _, ran⟩)
  have source : call.circuit.run ctx env = .ok made := circuit_iff.mpr
    ⟨validate_ok valid modulus, envNames ▸ unique, declared, fun input inside =>
      let ⟨_, at_, carries⟩ := supplied input inside
      supplied_typed (inputs_hosted inputs input inside) at_ carries.admitted,
      both.constraints,
      both.outputs⟩
  have moved := Option.some.inj (ran.symm.trans both.moved)
  simp only [holding, Machine.mk.injEq, List.cons.injEq, Prod.mk.injEq, Node.array.injEq,
    true_and, and_true] at moved
  obtain ⟨rfl, rfl⟩ := moved
  obtain ⟨log, effects, same⟩ := observe_shift 0 both.effects
  refine ⟨steps, w, p, env, final, decoded, compiled, sat, ran, rfl, envNames,
    ⟨made, final, results, next, log,
    (run_iff observed).mpr ⟨made, final, log, results, source, effects, both.returns, rfl⟩,
    source, effects, both.returns, ?_, both.encoded, rfl, both.answer⟩,
    ⟨made, next, log, source, effects⟩, both.bound⟩
  obtain ⟨publicValues, privateValues⟩ := streams
  rw [show publicValues = _ from publicInputs, show privateValues = _ from privateInputs,
    both.publicTape, both.privateTape, same]

/-- An accepted native call has a successful source call whose arguments follow the declared
order. -/
theorem to_called_in (checked : checkIn decls call circuit = Bool.true)
    (scene : ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below)
    (encoded : encodeState decls state = some xs)
    (native : AcceptedIn circuit ctx hash below xs state.events out) :
    ∃ env, env.map Prod.fst = call.circuit.inputs.map (·.name) ∧
      CalledWith decls call ctx state env out :=
  let ⟨_, _, _, env, _, _, _, _, _, _, behind⟩ := to_behind_in checked scene encoded native
  ⟨env, behind.order, behind.called⟩

theorem to_called_ordered (checked : check decls call circuit = Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    ∃ env, env.map Prod.fst = call.circuit.inputs.map (·.name) ∧
      CalledWith decls call ctx state env out :=
  let ⟨checked, scene⟩ := check_in checked
  to_called_in checked scene encoded native

/-- The constraints of a checked circuit imply the additional tests of the pinned VM. So
`AcceptedIn` asks no more of a circuit whose instructions run than its constraints do. -/
theorem constraints_suffice_in (checked : checkIn decls call circuit = Bool.true)
    (scene : ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below)
    (encoded : encodeState decls state = some xs) (decoded : circuitRows circuit = .ok steps)
    (modulus : ctx.modulus = Field.modulus) (rows : ∀ step ∈ steps, Holds ctx hash w step)
    {m : Machine} (ran : launch w steps below xs state.events = some m) :
    ∀ step ∈ steps, Tested w step := by
  obtain ⟨_, _, decoded', compiled, accounted, _, _, _, names, _⟩ := checkIn_parts checked
  cases Except.ok.inj (decoded.symm.trans decoded')
  obtain ⟨inputs, distinct⟩ := parts_inputs compiled accounted
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  obtain ⟨env, envNames, supplied⟩ := inputs_recover (ctx := ctx) (hash := hash) modulus
    defined rows inputs distinct
  have declared : ∀ item ∈ env, call.circuit.inputs.any (·.name == item.1) = Bool.true := by
    intro item inside
    have : item.1 ∈ call.circuit.inputs.map (·.name) := envNames ▸ List.mem_map_of_mem inside
    obtain ⟨input, there, same⟩ := List.mem_map.mp this
    exact List.any_eq_true.mpr ⟨input, there, beq_iff_eq.mpr same⟩
  obtain ⟨_, _, _, _, _, _, both⟩ := call_ran (ctx := ctx) (hash := hash)
    (state := entering state) (xs := xs) compiled accounted modulus names defined
    declared supplied encoded scene (.inl ⟨rows, m, ran⟩)
  exact both.tested

/-- The same for a call that does not read the query context. -/
theorem constraints_suffice (checked : check decls call circuit = Bool.true)
    (encoded : encodeState decls state = some xs) (decoded : circuitRows circuit = .ok steps)
    (modulus : ctx.modulus = Field.modulus) (rows : ∀ step ∈ steps, Holds ctx hash w step)
    {m : Machine} (ran : launch w steps [] xs state.events = some m) :
    ∀ step ∈ steps, Tested w step :=
  let ⟨checked, scene⟩ := check_in checked
  constraints_suffice_in checked scene encoded decoded modulus rows ran

/-- `constraints_suffice` for the rows as they were emitted, before guards are shared. No test of
the VM is a premise. -/
theorem constraints_suffice_unshared (checked : check decls call circuit = Bool.true)
    (encoded : encodeState decls state = some xs) (decoded : unsharedRows circuit = .ok steps)
    (modulus : ctx.modulus = Field.modulus) (rows : ∀ step ∈ steps, Holds ctx hash w step)
    {m : Machine} (ran : launch w steps [] xs state.events = some m) :
    ∀ step ∈ steps, Tested w step := by
  obtain ⟨⟨_, shared⟩, tests, _, pub, _⟩ := shareGuards_rows (.inl rows)
  refine tests.mp (constraints_suffice checked encoded ?_ modulus shared (m := m) ?_)
  · rw [circuitRows, decoded]; rfl
  · rw [launch, pub]; exact ran

/-- For a checked circuit, `Accepted` asks for the constraints of the emitted rows, a run of the
instructions that they publish and the two transcripts. It asks for nothing else. -/
theorem accepted_emitted (checked : check decls call circuit = Bool.true)
    (encoded : encodeState decls state = some xs) :
    Accepted circuit ctx hash xs state.events out ↔
      ctx.modulus = Field.modulus ∧ ∃ steps w, unsharedRows circuit = .ok steps ∧
        (∀ step ∈ steps, Holds ctx hash w step) ∧
        out.streams.publicValues = consumed w.native (inputNames .«public» steps) ∧
        out.streams.privateValues = consumed w.native (inputNames .«private» steps) ∧
        execute (published w steps) (holding [] xs state.events) =
          some ⟨[(Bool.true, .array out.state)], out.events, 0⟩ ∧
        out.returned = (returnRow steps).map (·.read w.native) := by
  rw [accepted_unshared]
  constructor
  · rintro ⟨steps, w, decoded, sat, ran, returned⟩
    exact ⟨sat.modulus, steps, w, decoded, sat.constraints, sat.publicInputs, sat.privateInputs,
      ran, returned⟩
  · rintro ⟨modulus, steps, w, decoded, rows, shown, hidden, ran, returned⟩
    exact ⟨steps, w, decoded, ⟨modulus, rows,
      constraints_suffice_unshared checked encoded decoded modulus rows ran, shown, hidden⟩, ran,
      returned⟩

/-- An accepted native call has a successful source call. -/
theorem to_called (checked : check decls call circuit = Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Called decls call ctx state out :=
  let ⟨env, _, called⟩ := to_called_ordered checked encoded native
  ⟨env, called⟩

/-- The checked circuit accepts exactly the source calls, with the same outcome. -/
theorem iff_source (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) :
    Accepted circuit ctx hash xs state.events out ↔ Called decls call ctx state out :=
  ⟨to_called checked encoded, to_accepted checked modulus law hash encoded⟩

/-- The equivalence for a call that may read the query context. The lower stack holds the address
and the block time of the source context, and the call leaves it as it was. -/
theorem iff_source_in (checked : checkIn decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (scene : Surrounds ctx below) (encoded : encodeState decls state = some xs) :
    AcceptedIn circuit ctx hash below xs state.events out ↔ Called decls call ctx state out :=
  ⟨fun native => let ⟨env, _, called⟩ := to_called_in checked (fun _ _ _ => scene) encoded native
    ⟨env, called⟩,
    to_accepted_in checked modulus law hash (fun _ _ _ => scene) encoded⟩

end Noctium.EffectCall
