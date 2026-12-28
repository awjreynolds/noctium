import proofs.EffectCallExact

/-! What a checked circuit decides for one list of arguments. `outcome` computes the source
call. The circuit accepts transcripts that carry those arguments exactly when `outcome` has a
value, and only with the outcome that it computes. -/
namespace Noctium.EffectCall

open Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative

/-- The outcome of the source call with the arguments `env`, or none when it fails. -/
def outcome (decls : List StateDecl) (call : Entrypoint) (ctx : EvalContext)
    (state : LedgerState) (env : EvalEnv) : Option Outcome := do
  let made ← (call.circuit.run ctx env).toOption
  let (final, next, log) ←
    (observe ctx (conditional call) (made ++ env) (entering state)).toOption
  let results ← (call.evalReturns ctx final).toOption
  let ys ← encodeState decls next
  return ⟨⟨argumentTape .«public» call.circuit.inputs env ++ log.flatMap Seen.tape,
    argumentTape .«private» call.circuit.inputs env⟩, ys, next.events.map eventNode,
    results.flatMap fun r => valueFields r.2⟩

/-- Canonical arguments in the declared order. -/
def offers (inputs : List Input) (env : EvalEnv) : _root_.Bool :=
  env.map Prod.fst = inputs.map (·.name) &&
    inputs.all fun i => ((env.lookup i.name).bind (encodeValue i.ty)).isSome

/-- The transcripts carry these arguments. Ledger reads follow the public arguments. -/
def Passes (call : Entrypoint) (env : EvalEnv) (streams : InputStreams) : Prop :=
  streams.privateValues = argumentTape .«private» call.circuit.inputs env ∧
    argumentTape .«public» call.circuit.inputs env <+: streams.publicValues

variable {ctx : EvalContext} {hash : Hash} {env other : EvalEnv} {state : LedgerState}
  {xs : List Node} {decls : List StateDecl} {call : Entrypoint}
  {circuit : ArtifactBytes.Bytes} {out : Outcome} {inputs : List Input}

private theorem toOption_some {α : Type} {r : Except String α} {a : α} :
    r.toOption = some a ↔ r = .ok a := by
  cases r <;> simp [Except.toOption]

theorem outcome_iff (observed : observable call = Bool.true) :
    outcome decls call ctx state env = some out ↔ CalledWith decls call ctx state env out := by
  constructor
  · intro found
    obtain ⟨made, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨final, next, log⟩, two, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨results, three, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨ys, four, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    have one := toOption_some.mp one
    have two := toOption_some.mp two
    have three := toOption_some.mp three
    exact ⟨made, final, results, next, log,
      (run_iff observed).mpr ⟨made, final, log, results, one, two, three, rfl⟩,
      one, two, three, rfl, four, rfl, rfl⟩
  · rintro ⟨made, final, results, next, log, _, one, two, three, streams, four, events, fields⟩
    obtain ⟨_, _, _, _⟩ := out
    cases streams
    cases events
    cases fields
    exact Option.bind_eq_some_iff.mpr ⟨made, toOption_some.mpr one,
      Option.bind_eq_some_iff.mpr ⟨_, toOption_some.mpr two,
        Option.bind_eq_some_iff.mpr ⟨_, toOption_some.mpr three,
          Option.bind_eq_some_iff.mpr ⟨_, four, rfl⟩⟩⟩⟩

/-- One argument is packed and canonical. -/
private def Clean (ctx : EvalContext) (env : EvalEnv) (input : Input) : Prop :=
  hosted input.ty = Bool.true ∧ ∃ v, env.lookup input.name = some (Value.pack input.ty v) ∧
    v ∈ (Value.pack input.ty v).as input.ty ∧ Admitted ctx input.ty v

private theorem tape_cons {visibility : Visibility} {input : Input} {v : input.ty.Denote}
    (at_ : (env.lookup input.name).bind (·.as input.ty) = some v) :
    argumentTape visibility (input :: inputs) env =
      (if input.visibility = visibility then encode visibility input.ty v else []) ++
        argumentTape visibility inputs env := by
  rw [argumentTape, List.flatMap_cons, at_]
  rfl

/-- The transcript of one visibility determines the arguments of that visibility. -/
private theorem tape_unique (modulus : ctx.modulus = Field.modulus) {visibility : Visibility}
    {r t : List Scalar} (one : ∀ input ∈ inputs, Clean ctx env input)
    (two : ∀ input ∈ inputs, Clean ctx other input)
    (same : argumentTape visibility inputs env ++ r = argumentTape visibility inputs other ++ t) :
    ∀ input ∈ inputs, input.visibility = visibility →
      env.lookup input.name = other.lookup input.name := by
  induction inputs with
  | nil => exact nofun
  | cons input inputs ih =>
    obtain ⟨⟨kind, v, atV, asV, canonV⟩, one⟩ := List.forall_mem_cons.mp one
    obtain ⟨⟨_, u, atU, asU, canonU⟩, two⟩ := List.forall_mem_cons.mp two
    rw [tape_cons (v := v) (by rw [atV]; exact asV), tape_cons (v := u) (by rw [atU]; exact asU),
      List.append_assoc, List.append_assoc] at same
    by_cases match_ : input.visibility = visibility
    · rw [ite_eq_left match_, ite_eq_left match_] at same
      obtain ⟨here, rest⟩ := List.append_inj same
        ((encode_length input.name visibility kind canonV).symm.trans
          (encode_length input.name visibility kind canonU))
      cases encode_inj modulus kind canonV canonU here
      exact List.forall_mem_cons.mpr ⟨fun _ => atV.trans atU.symm, ih one two rest⟩
    · rw [ite_eq_right match_, ite_eq_right match_] at same
      exact List.forall_mem_cons.mpr ⟨fun eq => absurd eq match_, ih one two same⟩

private theorem env_ext (names : env.map Prod.fst = other.map Prod.fst)
    (distinct : (env.map Prod.fst).Nodup)
    (same : ∀ name ∈ env.map Prod.fst, env.lookup name = other.lookup name) : env = other := by
  induction env generalizing other with
  | nil => cases other <;> first | rfl | cases names
  | cons item env ih =>
    cases other with
    | nil => cases names
    | cons first other =>
      obtain ⟨name, value⟩ := item
      obtain ⟨name', value'⟩ := first
      simp only [List.map_cons, List.cons.injEq] at names
      obtain ⟨rfl, names⟩ := names
      rw [List.map_cons, List.nodup_cons] at distinct
      have here := same name List.mem_cons_self
      rw [List.lookup_cons_self, List.lookup_cons_self] at here
      cases here
      rw [ih names distinct.2 fun n inside => ?_]
      have ne : (n == name) = Bool.false :=
        beq_eq_false_iff_ne.mpr fun eq => distinct.1 (eq ▸ inside)
      have there := same n (List.mem_cons_of_mem _ inside)
      rwa [List.lookup_cons, List.lookup_cons, ne] at there

private theorem offered_clean (modulus : ctx.modulus = Field.modulus)
    (kinds : ∀ input ∈ inputs, hosted input.ty = Bool.true)
    (offered : offers inputs env = Bool.true) : ∀ input ∈ inputs, Clean ctx env input := by
  intro input inside
  rw [offers, Bool.and_eq_true] at offered
  obtain ⟨c, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp offered.2 input inside)
  obtain ⟨value, at_, enc⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v, rfl, back, canon⟩ := encodeValue_typed (ctx := ctx) modulus enc
  exact ⟨kinds input inside, v, at_, back, (admitted_iff (kinds input inside)).mpr canon⟩

private theorem called_clean (kinds : ∀ input ∈ call.circuit.inputs, hosted input.ty = Bool.true)
    (called : CalledWith decls call ctx state env out) :
    ∀ input ∈ call.circuit.inputs, Clean ctx env input := by
  intro input inside
  obtain ⟨_, _, _, _, _, _, ran, _⟩ := called
  obtain ⟨v, raw, canon⟩ := (circuit_iff.mp ran).2.2.2.1 input inside
  obtain ⟨value, at_, as_⟩ := Option.bind_eq_some_iff.mp raw
  have kind := kinds input inside
  cases pack_as kind as_
  exact ⟨kind, v, at_, as_, (admitted_iff kind).mpr canon⟩

private theorem called_passes (called : CalledWith decls call ctx state env out) :
    Passes call env out.streams := by
  obtain ⟨_, _, _, _, _, _, _, _, _, streams, _⟩ := called
  rw [streams]
  exact ⟨rfl, List.prefix_append _ _⟩

private theorem same_arguments (modulus : ctx.modulus = Field.modulus)
    (distinct : (call.circuit.inputs.map (·.name)).Nodup)
    (mine : ∀ input ∈ call.circuit.inputs, Clean ctx env input)
    (theirs : ∀ input ∈ call.circuit.inputs, Clean ctx other input)
    (passes : Passes call env out.streams) (called : CalledWith decls call ctx state other out)
    (order : env.map Prod.fst = call.circuit.inputs.map (·.name))
    (names : other.map Prod.fst = call.circuit.inputs.map (·.name)) : env = other := by
  obtain ⟨secret, start, open_⟩ := passes
  obtain ⟨_, _, _, _, _, _, _, _, _, streams, _⟩ := called
  rw [streams] at secret open_
  have shown := tape_unique modulus mine theirs open_
  have hidden := tape_unique (r := []) (t := []) modulus mine theirs (by simpa using secret.symm)
  refine env_ext (order.trans names.symm) (order ▸ distinct) fun name inside => ?_
  rw [order] at inside
  obtain ⟨input, there, rfl⟩ := List.mem_map.mp inside
  cases side : input.visibility with
  | «public» => exact shown input there side
  | «private» => exact hidden input there side

private theorem decides_scene {below : List (_root_.Bool × Node)}
    (checked : checkIn decls call circuit = Bool.true)
    (scene : ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (offered : offers call.circuit.inputs env = Bool.true) :
    (Passes call env out.streams ∧ AcceptedIn circuit ctx hash below xs state.events out) ↔
      outcome decls call ctx state env = some out := by
  obtain ⟨_, _, _, compiled, accounted, observed, _⟩ := checkIn_parts checked
  obtain ⟨located, distinct⟩ := parts_inputs compiled accounted
  have kinds := inputs_hosted located
  rw [outcome_iff observed]
  constructor
  · rintro ⟨passes, native⟩
    obtain ⟨found, names, called⟩ := to_called_in checked scene encoded native
    have order : env.map Prod.fst = call.circuit.inputs.map (·.name) := by
      rw [offers, Bool.and_eq_true, decide_eq_true_eq] at offered
      exact offered.1
    rw [same_arguments modulus distinct (offered_clean modulus kinds offered)
      (called_clean kinds called) passes called order names]
    exact called
  · exact fun called => ⟨called_passes called,
      to_accepted_in checked modulus law hash scene encoded ⟨env, called⟩⟩

/-- For one list of arguments, a checked circuit accepts exactly the outcome of the source
call. When the source call fails, it accepts nothing. -/
theorem decides (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (offered : offers call.circuit.inputs env = Bool.true) :
    (Passes call env out.streams ∧ Accepted circuit ctx hash xs state.events out) ↔
      outcome decls call ctx state env = some out :=
  let ⟨checked, scene⟩ := check_in checked
  decides_scene checked scene modulus law hash encoded offered

/-- `decides` for a call that may read the query context. -/
theorem decides_in {below : List (_root_.Bool × Node)}
    (checked : checkIn decls call circuit = Bool.true) (modulus : ctx.modulus = Field.modulus)
    (law : Coordinates ctx) (hash : Hash) (scene : Surrounds ctx below)
    (encoded : encodeState decls state = some xs)
    (offered : offers call.circuit.inputs env = Bool.true) :
    (Passes call env out.streams ∧ AcceptedIn circuit ctx hash below xs state.events out) ↔
      outcome decls call ctx state env = some out :=
  decides_scene checked (fun _ _ _ => scene) modulus law hash encoded offered

/-- Two source calls with one outcome have the same arguments. -/
theorem called_same (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (order : env.map Prod.fst = call.circuit.inputs.map (·.name))
    (names : other.map Prod.fst = call.circuit.inputs.map (·.name))
    (one : CalledWith decls call ctx state env out)
    (two : CalledWith decls call ctx state other out) : env = other := by
  obtain ⟨_, _, _, compiled, accounted, _⟩ := check_parts checked
  obtain ⟨located, distinct⟩ := parts_inputs compiled accounted
  have kinds := inputs_hosted located
  exact same_arguments modulus distinct (called_clean kinds one) (called_clean kinds two)
    (called_passes one) two order names

/-- A run of the source entrypoint with fixed arguments, from a state that encodes. The next
state encodes, and the circuit accepts these arguments with the outcome of the run. -/
theorem run_accepted (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) {outputs : EvalEnv} {next : LedgerState}
    (ran : call.run ctx env state = .ok (outputs, next)) :
    ∃ out, CalledWith decls call ctx state env out ∧ encodeState decls next = some out.state ∧
      Passes call env out.streams ∧ Accepted circuit ctx hash xs state.events out :=
  let ⟨checked, scene⟩ := check_in checked
  let ⟨out, called, after, native⟩ := run_accepted_in checked modulus law hash scene encoded ran
  ⟨out, called, after, called_passes called, native⟩

/-- For canonical arguments the source entrypoint runs exactly when the circuit accepts them. -/
theorem runs_iff (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (offered : offers call.circuit.inputs env = Bool.true) :
    (∃ outputs next, call.run ctx env state = .ok (outputs, next)) ↔
      ∃ out, Passes call env out.streams ∧ Accepted circuit ctx hash xs state.events out := by
  constructor
  · rintro ⟨_, _, ran⟩
    obtain ⟨out, _, _, passes, native⟩ := run_accepted checked modulus law hash encoded ran
    exact ⟨out, passes, native⟩
  · rintro ⟨_, both⟩
    obtain ⟨_, _, _, _, _, observed, _⟩ := check_parts checked
    obtain ⟨_, _, _, _, _, ran, _⟩ :=
      (outcome_iff observed).mp ((decides checked modulus law hash encoded offered).mp both)
    exact ⟨_, _, ran⟩

end Noctium.EffectCall
