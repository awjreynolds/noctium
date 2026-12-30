import proofs.EffectCallCircuit

/-! A whole call. The source entrypoint succeeds exactly when every decoded row accepts and
the published instructions run, on wires that carry the typed inputs and ledger reads. -/
namespace Noctium.EffectCall

open Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open Zkir (Constraint Witness)
open Zkir.Constraint (Holds Tested)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

/-! ### Compilation -/

/-- The atoms of a public argument. The transcript holds a scalar argument as one field element,
whatever its stored width. -/
def argumentTags : Ty → List Scalar
  | .bytes length => [scalar length]
  | _ => [fieldTag]

/-- The compiler gives every scalar argument the atoms that `argumentTags` names. The theorems
below hold for the bytes that the check accepts, so a wrong width here would not break them. It
would only make the check refuse every call with such an argument. -/
theorem argument_atoms {input : Input} (shown : input.visibility = .«public»)
    (scalar_ : Backend.Impact.publicInputScalarCompatible input) :
    argumentTags input.ty = [scalar (Field.modulus - 2)] ∧
      ∃ value : Backend.Impact.Scalar,
        (Backend.Impact.publicInputScalarOperations input).map (·.fields) =
          [[.native 0x10, .native 1, .native 1, .native (Field.modulus - 2), value],
            [.native 0x0c, .native 1, .native (Field.modulus - 2), value]] := by
  obtain ⟨name, ty, visibility, span⟩ := input
  cases shown
  cases ty <;> first | exact ⟨rfl, _, rfl⟩ | exact absurd scalar_ (by nofun)

/-- Each public argument is pushed and compared with itself, so the transcript binds it. -/
def argumentSyms (Γ : Symbols) : List Input → Option (List Sym)
  | [] => some []
  | input :: rest => do
    let syms ← argumentSyms Γ rest
    if input.visibility = .«public» then
      let (ty, rep) ← Γ.lookup input.name
      let c ← cellOf ty rep
      let shown : SymCell := ⟨argumentTags ty, c.parts⟩
      return .push Bool.false shown :: .popeq Bool.false shown :: syms
    else return syms

/-- The transcript names that a source call supplies, in order. -/
def tapeNames (visibility : Visibility) (inputs : List Input) : List (Option String × String) :=
  inputs.flatMap fun input => if input.visibility = visibility then
    (inputWires input.name visibility input.ty).map (none, ·) else []

/-- The wires of the declared returns. -/
def returnWires (binds : Symbols) : Option (List Operand) := do
  let cells ← binds.mapM fun b => cellOf b.2.1 b.2.2
  return cells.flatMap fun c => c.parts.map (·.wire)

/-- The wires that the transcript supplies. -/
def suppliedNames (call : Entrypoint) (slices : List Slice) : List String :=
  call.circuit.inputs.flatMap (fun i => inputWires i.name i.visibility i.ty) ++
    (slices.flatMap Slice.names).map Prod.snd

/-- The number of public arguments, which come before the ledger reads in the transcript. -/
def opening (call : Entrypoint) : Nat :=
  (call.circuit.inputs.filter (·.visibility = .«public»)).length

/-- The parts of a compiled entrypoint. -/
structure Parts where
  inputs : Located
  constraints : Located
  outputs : Located
  final : Symbols
  slices : List Slice
  returns : Located
  arguments : List Sym

def Parts.rows (p : Parts) : List Constraint :=
  p.inputs.rows ++ (p.constraints.rows ++ (p.outputs.rows ++
    (p.slices.flatMap (·.rows) ++ p.returns.rows)))

def Parts.bits (p : Parts) : List Operand :=
  p.inputs.bits ++ (p.constraints.bits ++ (p.outputs.bits ++
    (p.slices.flatMap (·.bits) ++ p.returns.bits)))

def Parts.items (p : Parts) : List Guarded :=
  p.arguments.map (.immediate one, ·) ++ p.slices.flatMap (·.items)

def compileParts (steps : List Constraint) (decls : List StateDecl) (call : Entrypoint) :
    Option Parts := do
  let i ← compileInputs steps call.circuit.inputs
  let k ← compileConstraints steps i.binds call.circuit.constraints
  let o ← compileOutputs steps i.binds call.circuit.outputs
  let (final, slices) ← compileItems steps decls (opening call) (o.binds ++ i.binds)
    (conditional call)
  let r ← compileOutputs steps final call.returns
  let arguments ← argumentSyms i.binds call.circuit.inputs
  return ⟨i, k, o, final, slices, r, arguments⟩

theorem parts_compiled {steps : List Constraint} {decls : List StateDecl} {call : Entrypoint} {p : Parts}
    (compiled : compileParts steps decls call = some p) :
    compileInputs steps call.circuit.inputs = some p.inputs ∧
      compileConstraints steps p.inputs.binds call.circuit.constraints = some p.constraints ∧
      compileOutputs steps p.inputs.binds call.circuit.outputs = some p.outputs ∧
      compileItems steps decls (opening call) (p.outputs.binds ++ p.inputs.binds)
        (conditional call) = some (p.final, p.slices) ∧
      compileOutputs steps p.final call.returns = some p.returns ∧
      argumentSyms p.inputs.binds call.circuit.inputs = some p.arguments := by
  obtain ⟨i, inputs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨k, constraints, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨o, outputs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨final, slices⟩, items, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨r, returns, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨arguments, argued, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  exact ⟨inputs, constraints, outputs, items, returns, argued⟩

/-- The circuit has no row, transcript value, instruction or return beyond the source call. -/
def accounts (steps : List Constraint) (call : Entrypoint) (p : Parts) : _root_.Bool :=
  ((p.outputs.binds ++ p.inputs.binds).map Prod.fst).Nodup &&
    tied steps p.items (steps.filterMap impactRow) &&
    returnWires p.returns.binds = some (returnRow steps) &&
    ordered [] steps && steps.all (covered steps p.rows p.bits) &&
    inputNames .«public» steps =
      tapeNames .«public» call.circuit.inputs ++ p.slices.flatMap Slice.names &&
    inputNames .«private» steps = tapeNames .«private» call.circuit.inputs &&
    (suppliedNames call p.slices).Nodup &&
    steps.all fun step => (outNames step).all fun n => !(suppliedNames call p.slices).contains n

/-! ### The statement for one call -/

/-- The transcript values of the declared inputs. -/
def argumentTape (visibility : Visibility) (inputs : List Input) (env : EvalEnv) : List Scalar :=
  inputs.flatMap fun input => if input.visibility = visibility then
    match (env.lookup input.name).bind (·.as input.ty) with
    | some v => encode visibility input.ty v
    | none => []
  else []

/-- The field elements that return one value. Bytes32 returns its high byte first. -/
def valueFields : Value → List Scalar
  | .native n | .uint _ n => [scalar n]
  | .bool b => [bit b]
  | .bytes _ bs => [scalar (high bs), scalar (low bs)]
  | _ => []

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint} {Γ : Symbols}
  {env : EvalEnv} {state : LedgerState} {xs : List Node} {decls : List StateDecl}
  {below : List (_root_.Bool × Node)}

private theorem encodeValue_fields {ty : Ty} {v : Value} {c : Cell}
    (enc : encodeValue ty v = some c) : c.limbs = valueFields v := by
  unfold encodeValue at enc
  split at enc <;> try contradiction
  all_goals first
    | (rw [Option.ite_none_right_eq_some] at enc; cases enc.2; rfl)
    | (cases enc; rfl)

private theorem arguments_run (bound : Bound ctx w Γ env) {inputs : List Input} {syms : List Sym}
    (compiled : argumentSyms Γ inputs = some syms) : (∀ s ∈ syms, s.Fine w) ∧
      ∀ stack events, run (syms.map (·.op w)) ⟨stack, events, 0⟩ =
        some ⟨stack, events, 0⟩ := by
  induction inputs generalizing syms with
  | nil => cases compiled; exact ⟨nofun, fun _ _ => rfl⟩
  | cons input inputs ih =>
    obtain ⟨rest, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨fine, ran⟩ := ih tail
    split at compiled
    · obtain ⟨⟨ty, rep⟩, look, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨c, cell_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      cases compiled
      obtain ⟨v, _, is⟩ := bound _ _ _ look
      have parts := (cellOf_sound cell_ is).2
      refine ⟨List.forall_mem_cons.mpr ⟨push_fine parts, List.forall_mem_cons.mpr
        ⟨popeq_fine parts, fine⟩⟩, fun stack events => ?_⟩
      let shown : SymCell := ⟨argumentTags ty, c.parts⟩
      have pushed : step ⟨stack, events, 0⟩ (.push Bool.false (.cell (shown.read w))) =
          some ⟨(Bool.false, .cell (shown.read w)) :: stack, events, 0⟩ := rfl
      have popped : step ⟨(Bool.false, .cell (shown.read w)) :: stack, events, 0⟩
          (.popeq (shown.read w)) =
          some ⟨stack, events, 0⟩ := ite_eq_left rfl
      change run (.push Bool.false (.cell (shown.read w)) :: .popeq (shown.read w) ::
        rest.map (·.op w)) _ = _
      rw [run_cons, pushed, Option.bind_some, run_cons, popped, Option.bind_some, ran]
    · cases compiled
      exact ⟨fine, ran⟩

/-- The declared returns with their range checks. -/
abbrev returned (ctx : EvalContext) (outs : List Output) (env : EvalEnv) :
    Except String EvalEnv := outs.mapM fun out => do
  let value ← out.value.eval ctx env
  if !Noctium.canonical ctx out.ty value then
    throw s!"noncanonical entrypoint return '{out.name}'"
  pure (out.name, Value.pack out.ty value)

theorem evalReturns_eq (call : Entrypoint) :
    call.evalReturns ctx env = returned ctx call.returns env := rfl

private theorem returnWires_cons {b : String × (Ty × Rep)} {binds : Symbols}
    {wires : List Operand} (found : returnWires (b :: binds) = some wires) : ∃ c rest,
      cellOf b.2.1 b.2.2 = some c ∧ returnWires binds = some rest ∧
        wires = c.parts.map (·.wire) ++ rest := by
  obtain ⟨cells, all, eq⟩ := Option.bind_eq_some_iff.mp found
  rw [List.mapM_cons] at all
  obtain ⟨c, one_, all⟩ := Option.bind_eq_some_iff.mp all
  obtain ⟨cs, two, all⟩ := Option.bind_eq_some_iff.mp all
  cases all
  cases eq
  refine ⟨c, cs.flatMap fun c => c.parts.map (·.wire), one_, ?_, rfl⟩
  unfold returnWires
  rw [two]
  rfl

private theorem returned_cons {out : Output} {outs : List Output} {made : EvalEnv} :
    returned ctx (out :: outs) env = .ok made ↔ ∃ v rest, out.value.eval ctx env = .ok v ∧
      Noctium.canonical ctx out.ty v = Bool.true ∧ returned ctx outs env = .ok rest ∧
        made = (out.name, Value.pack out.ty v) :: rest := by
  have split_ : returned ctx (out :: outs) env = (do
      let value ← out.value.eval ctx env
      if !Noctium.canonical ctx out.ty value then
        throw s!"noncanonical entrypoint return '{out.name}'"
      let rest ← returned ctx outs env
      pure ((out.name, Value.pack out.ty value) :: rest)) := by
    unfold returned
    rw [List.mapM_cons]
    cases out.value.eval ctx env with
    | error _ => rfl
    | ok v =>
      simp only [bind, Except.bind]
      cases Noctium.canonical ctx out.ty v <;> rfl
  rw [split_]
  cases out.value.eval ctx env with
  | error _ => exact ⟨nofun, nofun⟩
  | ok v =>
    simp only [bind, Except.bind]
    cases canon : Noctium.canonical ctx out.ty v
    · simp only [Bool.not_false, ite_true]
      exact ⟨nofun, fun ⟨_, _, eq, good, _⟩ => by cases eq; rw [canon] at good; cases good⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure]
      cases returned ctx outs env with
      | error _ => exact ⟨nofun, nofun⟩
      | ok rest =>
        constructor
        · intro eq; cases eq; exact ⟨v, rest, rfl, canon, rfl, rfl⟩
        · rintro ⟨_, _, one_, _, two, rfl⟩; cases one_; cases two; rfl

private theorem returns_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    {outs : List Output} {p : Located} {wires : List Operand}
    (compiled : compileOutputs steps Γ outs = some p) (wired : returnWires p.binds = some wires)
    (tried : (∀ step ∈ steps, Holds ctx hash w step) ∨
      (Coordinates ctx ∧ ∃ made, returned ctx outs env = .ok made)) :
    ∃ made, returned ctx outs env = .ok made ∧ (∀ step ∈ p.rows, Holds ctx hash w step) ∧
      (∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) ∧
      wires.map (·.read w.native) = made.flatMap fun r => valueFields r.2 := by
  induction outs generalizing p wires with
  | nil => cases compiled; cases wired; exact ⟨[], rfl, by simp, by simp, rfl⟩
  | cons out outs ih =>
    obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    obtain ⟨c, rest, cell_, later, rfl⟩ := returnWires_cons wired
    obtain ⟨v, value, is, fine⟩ := locate_sound (hash := hash) modulus defined located bound
      (tried.imp id fun ⟨law, _, ran⟩ => ⟨law,
        let ⟨v, _, value, _⟩ := returned_cons.mp ran; ⟨v, value⟩⟩)
    obtain ⟨made, ran, rows, bits, fields⟩ := ih tail later
      (tried.imp id fun ⟨law, _, ran⟩ => ⟨law,
        let ⟨_, rest, _, _, ran, _⟩ := returned_cons.mp ran; ⟨rest, ran⟩⟩)
    refine ⟨_, returned_cons.mpr ⟨v, made, value, is.canonical modulus, ran, rfl⟩,
      List.forall_mem_append.mpr ⟨fine.rows, rows⟩,
      List.forall_mem_append.mpr ⟨fine.bits, bits⟩, ?_⟩
    rw [List.map_append, List.flatMap_cons, fields]
    dsimp only
    rw [← encodeValue_fields (cellOf_sound cell_ is).1]
    simp only [SymCell.read, List.map_map]
    rfl

private theorem consumed_append (w : Assignment) (a b : List (Option String × String)) :
    consumed w (a ++ b) = consumed w a ++ consumed w b := List.filterMap_append ..

private theorem consumed_plain (w : Assignment) (names : List String) :
    consumed w (names.map (none, ·)) = names.map w := by
  unfold consumed
  rw [List.filterMap_map]
  exact congrFun List.filterMap_eq_map _

theorem admitted_iff {ty : Ty} {v : ty.Denote} (kind : hosted ty = Bool.true) :
    Admitted ctx ty v ↔ Noctium.canonical ctx ty v = Bool.true := by
  unfold hosted at kind
  split at kind <;> first | contradiction | exact Iff.rfl

theorem inputs_hosted {inputs : List Input} {p : Located}
    (compiled : compileInputs steps inputs = some p) :
    ∀ input ∈ inputs, hosted input.ty = Bool.true := by
  induction inputs generalizing p with
  | nil => simp
  | cons input inputs ih =>
    obtain ⟨_, kind, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨f, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, _⟩ := Option.bind_eq_some_iff.mp compiled
    exact List.forall_mem_cons.mpr ⟨by simpa [guard] using kind, ih tail⟩

/-- The transcript carries the declared inputs in order. -/
private theorem argument_tape {inputs : List Input} (visibility : Visibility)
    (kinds : ∀ input ∈ inputs, hosted input.ty = Bool.true)
    (supplied : Supplied ctx w inputs env) :
    consumed w.native (tapeNames visibility inputs) = argumentTape visibility inputs env := by
  induction inputs with
  | nil => rfl
  | cons input inputs ih =>
    obtain ⟨⟨v, at_, carries⟩, others⟩ := List.forall_mem_cons.mp supplied
    obtain ⟨kind, kinds⟩ := List.forall_mem_cons.mp kinds
    have rest := ih kinds others
    unfold tapeNames argumentTape at rest ⊢
    rw [List.flatMap_cons, List.flatMap_cons, consumed_append, rest]
    congr 1
    split
    · rename_i same
      subst same
      rw [consumed_plain, at_, Option.bind_some,
        admitted_back kind ((admitted_iff kind).mp carries.admitted)]
      exact carries.wires
    · rfl

/-! ### One call on both sides -/

/-- The instructions that the circuit publishes, run from a contract state. -/
abbrev launch (w : Witness) (steps : List Constraint) (below : List (_root_.Bool × Node))
    (xs : List Node) (events : List (EventKind × List Nat)) : Option Machine :=
  execute (published w steps) (holding below xs events)

/-- What both sides of a call agree on. -/
structure CallRan (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Constraint)
    (decls : List StateDecl) (call : Entrypoint) (env : EvalEnv) (state : LedgerState)
    (below : List (_root_.Bool × Node)) (xs : List Node) (final : Symbols)
    (made last results : EvalEnv) (next : LedgerState) (log : List Seen) (ys : List Node) :
    Prop where
  bound : Bound ctx w final last
  constraints : runConstraints ctx env call.circuit.constraints = .ok ()
  outputs : evaluated ctx env call.circuit.outputs = .ok made
  effects : observeFrom ctx (opening call) (conditional call) (made ++ env) state =
    .ok (last, next, log)
  returns : returned ctx call.returns last = .ok results
  encoded : encodeState decls next = some ys
  rows : ∀ step ∈ steps, Holds ctx hash w step
  tested : ∀ step ∈ steps, Tested w step
  moved : launch w steps below xs state.events = some (holding below ys next.events)
  answer : (returnRow steps).map (·.read w.native) = results.flatMap fun r => valueFields r.2
  publicTape : consumed w.native (inputNames .«public» steps) =
    argumentTape .«public» call.circuit.inputs env ++ log.flatMap Seen.tape
  privateTape : consumed w.native (inputNames .«private» steps) =
    argumentTape .«private» call.circuit.inputs env

/-- The source side of a call, with wires that carry its reads. -/
def CallTried (ctx : EvalContext) (w : Witness) (call : Entrypoint) (env : EvalEnv)
    (state : LedgerState) : Prop :=
  Coordinates ctx ∧ runConstraints ctx env call.circuit.constraints = .ok () ∧
    ∃ made last next log results, evaluated ctx env call.circuit.outputs = .ok made ∧
      observeFrom ctx (opening call) (conditional call) (made ++ env) state =
        .ok (last, next, log) ∧
      returned ctx call.returns last = .ok results ∧
      ∀ e ∈ log, Carried ctx w e.name e.ty e.value

private theorem both_bound {i o : Located} {made : EvalEnv}
    (distinct : ((o.binds ++ i.binds).map Prod.fst).Nodup)
    (names : made.map Prod.fst = o.binds.map Prod.fst) (first : Bound ctx w o.binds made)
    (second : Bound ctx w i.binds env) : Bound ctx w (o.binds ++ i.binds) (made ++ env) := by
  have known {β : Type} {n : String} {v : β} {entries : List (String × β)}
      (found : entries.lookup n = some v) : n ∈ entries.map Prod.fst := by
    induction entries with
    | nil => cases found
    | cons e entries ih =>
      rw [List.lookup_cons] at found
      split at found
      · rename_i same
        exact List.mem_cons.mpr (.inl (beq_iff_eq.mp same))
      · exact List.mem_cons_of_mem _ (ih found)
  intro n ty rep found
  rw [List.lookup_append] at found ⊢
  cases here : o.binds.lookup n with
  | some s =>
    rw [here] at found
    cases found
    obtain ⟨v, at_, is⟩ := first n _ _ here
    exact ⟨v, by rw [at_]; rfl, is⟩
  | none =>
    rw [here] at found
    obtain ⟨v, at_, is⟩ := second n ty rep found
    refine ⟨v, ?_, is⟩
    cases other : made.lookup n with
    | none => rw [at_]; rfl
    | some _ =>
      rw [List.map_append, List.nodup_append] at distinct
      exact absurd rfl (distinct.2.2 n (names ▸ known other) n (known found))

theorem input_names {inputs : List Input} {p : Located}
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

/-- The outputs have the same names on both sides. -/
theorem output_names {outs : List Output} {p : Located} {made : EvalEnv}
    (compiled : compileOutputs steps Γ outs = some p)
    (produced : evaluated ctx env outs = .ok made) :
    made.map Prod.fst = p.binds.map Prod.fst := by
  unfold evaluated at produced
  induction outs generalizing p made with
  | nil => cases compiled; cases produced; rfl
  | cons out outs ih =>
    obtain ⟨f, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    rw [List.mapM_cons] at produced
    cases one : out.value.eval ctx env with
    | error _ => simp only [one, bind, Except.bind] at produced; cases produced
    | ok v =>
      simp only [one, bind, Except.bind, pure, Except.pure] at produced
      split at produced <;> cases produced
      rename_i rest ran
      rw [List.map_cons, List.map_cons, ih tail ran]

/-- Every argument is declared. -/
def Declared (inputs : List Input) (env : EvalEnv) : Prop :=
  ∀ item ∈ env, inputs.any (·.name == item.1) = Bool.true

/-- Arguments and outputs have names that the search knows. -/
theorem start_known {inputs : List Input} {i o : Located} {made : EvalEnv}
    (declared : Declared inputs env) (first : i.binds.map Prod.fst = inputs.map (·.name))
    (second : made.map Prod.fst = o.binds.map Prod.fst) :
    Known (o.binds ++ i.binds) (made ++ env) := by
  intro n missing
  rw [List.lookup_append] at missing ⊢
  obtain ⟨one, two⟩ := Option.or_eq_none_iff.mp missing
  refine Option.or_eq_none_iff.mpr ⟨lookup_missing.mpr (second ▸ lookup_missing.mp one),
    lookup_missing.mpr fun inside => ?_⟩
  obtain ⟨item, there, rfl⟩ := List.mem_map.mp inside
  obtain ⟨input, listed, same⟩ := List.any_eq_true.mp (declared item there)
  exact lookup_missing.mp two (first ▸ List.mem_map.mpr ⟨input, listed, beq_iff_eq.mp same⟩)

theorem call_ran {call : Entrypoint} {p : Parts}
    (compiled : compileParts steps decls call = some p)
    (accounted : accounts steps call p = Bool.true) (modulus : ctx.modulus = Field.modulus)
    (names : (decls.map (·.name)).Nodup)
    (defined : ∀ step ∈ steps, Defines ctx w step)
    (declared : Declared call.circuit.inputs env)
    (supplied : Supplied ctx w call.circuit.inputs env)
    (encoded : encodeState decls state = some xs)
    (scene : ∀ item ∈ conditional call, contextual item.1 = Bool.true → Surrounds ctx below)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ∃ m, launch w steps below xs state.events = some m) ∨ CallTried ctx w call env state) :
    ∃ made last results next log ys, CallRan ctx hash w steps decls call env state below xs
      p.final made last results next log ys := by
  obtain ⟨inputs, constraints, outputs, items, returns, argued⟩ := parts_compiled compiled
  obtain ⟨i, k, o, final, slices, r, arguments⟩ := p
  dsimp only at inputs constraints outputs items returns argued
  simp only [accounts, Parts.items, Bool.and_eq_true, decide_eq_true_eq] at accounted
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨distinct, published_⟩, wired⟩, _⟩, covers⟩, publicNames⟩, privateNames⟩, _⟩, _⟩ :=
    accounted
  obtain ⟨bound, rowsI, bitsI, _⟩ := inputs_sound (hash := hash) modulus defined inputs supplied
  obtain ⟨accepted, rowsK, bitsK⟩ := constraints_sound modulus defined bound constraints
    (tried.imp And.left fun h => ⟨h.1, h.2.1⟩)
  obtain ⟨made, produced, madeNames, boundO, rowsO, bitsO⟩ := outputs_sound modulus defined bound
    outputs (tried.imp And.left fun ⟨law, _, made, _, _, _, _, ran, _⟩ => ⟨law, made, ran⟩)
  obtain ⟨argumentFine, argumentRan⟩ := arguments_run bound argued
  have both := both_bound distinct madeNames boundO bound
  have ready : Ready ctx w steps decls (o.binds ++ i.binds) (made ++ env) state xs :=
    ⟨modulus, defined, both, names, encoded,
      start_known declared (input_names inputs) madeNames⟩
  obtain ⟨front, back, rows_, first, second⟩ := tied_split published_
  have always : (Operand.immediate one).read w.native = one := rfl
  have argumentsPass : execute (front.filterMap (readRow w)) (holding below xs state.events) =
      some (holding below xs state.events) := by
    rw [tied_runs defined first (guarded_fine argumentFine), runWhen_guard, ite_eq_left always]
    exact argumentRan ..
  have split_ (m : Machine) : (launch w steps below xs state.events = some m) =
      (execute (back.filterMap (readRow w)) (holding below xs state.events) = some m) := by
    unfold launch published
    rw [rows_, List.filterMap_append, execute_append, argumentsPass, Option.bind_some]
  obtain ⟨last, next, log, ys, ran⟩ := walk_agrees (hash := hash) (below := below) ready items
    scene (by
    rcases tried with ⟨all, m, ran⟩ | ⟨law, _, _, last, next, log, _, again, ran, _, carried⟩
    · exact .inl ⟨all, back, m, second, (split_ m).mp ran⟩
    · cases Except.ok.inj (produced.symm.trans again)
      exact .inr ⟨law, last, next, log, ran, carried⟩)
  obtain ⟨results, answered, rowsR, bitsR, fields⟩ := returns_sound (hash := hash) modulus defined
    ran.bound returns wired (by
      rcases tried with ⟨all, _⟩ | ⟨law, _, _, _, _, _, results, again, seen, answered, _⟩
      · exact .inl all
      · cases Except.ok.inj (produced.symm.trans again)
        cases Except.ok.inj (ran.source.symm.trans seen)
        exact .inr ⟨law, results, answered⟩)
  have passed := covered_accepts (hash := hash) defined ?_ ?_ covers
  refine ⟨made, last, results, next, log, ys, ran.bound, accepted, produced, ran.source, answered,
    ran.encoded, fun s mem => (passed s mem).1, fun s mem => (passed s mem).2, ?_, fields,
    ?_, ?_⟩
  rotate_left 3
  · exact List.forall_mem_append.mpr ⟨rowsI, List.forall_mem_append.mpr ⟨rowsK,
      List.forall_mem_append.mpr ⟨rowsO, List.forall_mem_append.mpr ⟨ran.rows, rowsR⟩⟩⟩⟩
  · exact List.forall_mem_append.mpr ⟨bitsI, List.forall_mem_append.mpr ⟨bitsK,
      List.forall_mem_append.mpr ⟨bitsO, List.forall_mem_append.mpr ⟨ran.bits, bitsR⟩⟩⟩⟩
  · rw [split_, tied_runs defined second ran.fine]
    exact ran.moved
  · rw [publicNames, consumed_append, ran.tape,
      argument_tape _ (inputs_hosted inputs) supplied]
  · rw [privateNames, argument_tape _ (inputs_hosted inputs) supplied]

end Noctium.EffectCall
