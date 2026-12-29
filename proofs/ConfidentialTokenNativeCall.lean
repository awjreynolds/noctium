import proofs.ConfidentialTokenNativeCircuit

/-! A whole call. The source entrypoint succeeds exactly when every decoded row accepts
and every plan item runs, on wires that carry the typed inputs and ledger reads. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution (Concrete evaluate instantiate)
open ConfidentialTokenMintImpactPlan (Term Operation)
open Zkir (Constraint Witness)
open Zkir.Constraint (Holds Tested)
open ConfidentialTokenBurnFrom.NativeEscrow (start)

/-- The transcript values of the declared inputs. -/
def argumentTape (visibility : Visibility) (inputs : List Input) (env : EvalEnv) : List Scalar :=
  inputs.flatMap fun input => if input.visibility = visibility then
    match (env.lookup input.name).bind (·.as input.ty) with
    | some v => encode visibility input.ty v
    | none => []
  else []

/-- The cells that bind the public inputs in the machine transcript. -/
def argumentCells (inputs : List Input) (env : EvalEnv) : List Cell :=
  inputs.flatMap fun input => match input.visibility, env.lookup input.name with
    | .«public», some (.bytes 32 bs) => [.bytes32 bs]
    | .«public», some (.native n) | .«public», some (.uint _ n) => [fieldCell n]
    | .«public», some (.jubjubPoint x y) => [fieldCell x, fieldCell y]
    | _, _ => []

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint} {Γ : Symbols}
  {env : EvalEnv} {state : LedgerState} {xs : Ledger}

theorem host_hosts (w : Witness) (Γ : Symbols) : Hosts (host w Γ) w Γ := by
  intro name ty rep found
  induction Γ with
  | nil => cases found
  | cons s Γ ih =>
    unfold host at ih ⊢
    rw [List.map_cons, List.lookup_cons]
    rw [List.lookup_cons] at found
    cases same : name == s.1 <;> rw [same] at found
    · exact ih found
    · obtain ⟨n, s⟩ := s
      cases found
      rfl

/-- Push one value and compare it with itself. -/
private theorem bind_run {environment : EvalEnv} {t : Term}
    {a : ConfidentialTokenMintImpactPlan.Alignment} {x : Value} {push pop : Concrete}
    {got : Cell} (value : evaluate ctx environment t = some x)
    (first : ConfidentialTokenMintImpactExecution.aligned (some Bool.false) a x = some push)
    (second : ConfidentialTokenMintImpactExecution.aligned none a x = some pop)
    (pushed : ∀ m, op push m = step m (.push Bool.false (.cell got)))
    (popped : ∀ m, op pop m = step m (.popeq got)) (reads : List Cell) :
    runItems ctx environment [⟨none, .base (.push Bool.false a t)⟩, ⟨none, .base (.popeq a t)⟩]
      (start xs reads) = some (start xs (reads ++ [got])) := by
  have ran := unguarded_run (ctx := ctx) (host := environment)
    (ops := [.push Bool.false a t, .popeq a t]) (cs := [push, pop])
    (by simp only [List.mapM_cons, List.mapM_nil, instantiate, value, Option.bind_some, first,
          second, Option.bind_eq_bind, Option.pure_def]) (start xs reads)
  refine ran.trans ?_
  simp only [performs, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, pushed]
  simp [step, popped, guard, start]

/-- Each public argument is bound by one push and one comparison. -/
private theorem arguments_run {environment : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    (hosts : Hosts environment w Γ) (bound : Bound ctx w Γ env) {inputs : List Input}
    (known : ∀ input ∈ inputs, hosted input.ty = Bool.true ∧
      ∃ rep, Γ.lookup input.name = some (input.ty, rep)) (reads : List Cell) :
    runItems ctx environment (argumentItems inputs) (start xs reads) =
      some (start xs (reads ++ argumentCells inputs env)) := by
  induction inputs generalizing reads with
  | nil => simp [argumentItems, argumentCells, runItems]
  | cons input inputs ih =>
    obtain ⟨⟨kind, rep, look⟩, others⟩ := List.forall_mem_cons.mp known
    obtain ⟨v, at_, is⟩ := bound _ _ _ look
    have value := ref_yields modulus kind is (hosts _ _ _ look)
    have here : runItems ctx environment (argumentItems [input]) (start xs reads) =
        some (start xs (reads ++ argumentCells [input] env)) := by
      obtain ⟨name, ty, visibility, span⟩ := input
      unfold argumentItems argumentCells
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases visibility with
      | «private» => cases ty <;> simp [runItems]
      | «public» =>
        dsimp only at kind v at_ is value ⊢
        rw [at_]
        unfold hosted at kind
        split at kind <;> try contradiction
        · refine bind_run value rfl rfl ?_ ?_ reads <;>
            first | exact fun _ => rfl | exact fun m => single m _
        · simp [runItems, Value.pack]
        · rename_i maximum
          have fine := is.canonical modulus
          simp only [canonical_eq, modulus, Bool.and_eq_true, decide_eq_true_eq] at fine
          have number : evaluate ctx environment (.cast .native (.ref name)) =
              some (.native v) := by
            rw [evaluate, value]
            simp [Value.pack, ImpactScalarPrimitives.cast, guard, modulus,
              ImpactScalarPrimitives.canonical, ImpactScalarPrimitives.scalarNumber?,
              ImpactScalarPrimitives.nativeLiteral, fine]
          refine bind_run number rfl rfl ?_ ?_ reads <;>
            first | exact fun _ => rfl | exact fun m => single m _
        · refine bind_run value rfl rfl ?_ ?_ reads <;>
            first | exact fun _ => rfl | exact fun m => single m _
        · have first : evaluate ctx environment (.coordinate 0 (.ref name)) =
              some (.native v.1) := by rw [evaluate, value]; rfl
          have second : evaluate ctx environment (.coordinate 1 (.ref name)) =
              some (.native v.2) := by rw [evaluate, value]; rfl
          have both (reads : List Cell) (n : Nat) {t : Term}
              (value : evaluate ctx environment t = some (.native n)) :
              runItems ctx environment [⟨none, .base (.push Bool.false .field t)⟩,
                ⟨none, .base (.popeq .field t)⟩] (start xs reads) =
                  some (start xs (reads ++ [fieldCell n])) := by
            refine bind_run value rfl rfl ?_ ?_ reads <;>
              first | exact fun _ => rfl | exact fun m => single m _
          refine (runItems_append [_, _] [_, _] _).trans ?_
          rw [both reads _ first, Option.bind_some, both _ _ second, List.append_assoc]
          rfl
    have split_ : argumentItems (input :: inputs) =
        argumentItems [input] ++ argumentItems inputs := by
      simp only [argumentItems, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have cells_ : argumentCells (input :: inputs) env =
        argumentCells [input] env ++ argumentCells inputs env := by
      simp only [argumentCells, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [split_, runItems_append, here, Option.bind_some, ih others, cells_, List.append_assoc]

/-- The parts of a compiled entrypoint. -/
structure Parts (steps : List Constraint) (call : Entrypoint) (c : Compiled) (i k o e r : Piece)
    (reads : List (Option String × String)) : Prop where
  inputs : compileInputs steps call.circuit.inputs = some i
  constraints : compileConstraints steps i.binds call.circuit.constraints = some k
  outputs : compileOutputs steps i.binds call.circuit.outputs = some o
  distinct : ((o.binds ++ i.binds).map Prod.fst).Nodup
  effects : compileAll steps (o.binds ++ i.binds) (guarded call) = some (c.symbols, e)
  returns : compileReturns steps c.symbols call.returns = some (returnRow steps, r)
  order : ordered [] steps = Bool.true
  covers : steps.all (covered steps (i.rows ++ k.rows ++ o.rows ++ e.rows ++ r.rows)
    (i.bits ++ k.bits ++ o.bits ++ e.bits ++ r.bits)) = Bool.true
  names : readNames steps (o.binds ++ i.binds) (guarded call) = some reads
  publicNames : inputNames .«public» steps = tapeNames .«public» call.circuit.inputs ++ reads
  privateNames : inputNames .«private» steps = tapeNames .«private» call.circuit.inputs
  supplied : (call.circuit.inputs.flatMap (fun i => inputWires i.name i.visibility i.ty) ++
    reads.map Prod.snd).Nodup ∧ ∀ step ∈ steps, ∀ n ∈ outNames step, n ∉
      call.circuit.inputs.flatMap (fun i => inputWires i.name i.visibility i.ty) ++
        reads.map Prod.snd
  items : c.items = argumentItems call.circuit.inputs ++ e.items
  tests : c.tests = e.tests

theorem compile_parts {call : Entrypoint} {c : Compiled}
    (compiled : compileEntry steps call = some c) : ∃ i k o e r reads,
      Parts steps call c i k o e r reads := by
  obtain ⟨i, inputs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨k, constraints, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨o, outputs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, distinct, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨symbols, e⟩, effects, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨args, r⟩, returns, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, answer, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, order, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, covers, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨reads, names, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, publicNames, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, privateNames, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, supplied, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  exact ⟨i, k, o, e, r, reads, inputs, constraints, outputs, guard_true distinct, effects,
    by rw [guard_true answer]; exact returns, guard_true order, guard_true covers, names,
    guard_true publicNames, guard_true privateNames, guard_true supplied, rfl, rfl⟩

private theorem consumed_plain (w : Assignment) (names : List String) :
    consumed w (names.map (none, ·)) = names.map w := by
  unfold consumed
  rw [List.filterMap_map]
  exact congrFun List.filterMap_eq_map _

/-- The transcript carries the declared inputs in order. -/
private theorem argument_tape {inputs : List Input} (visibility : Visibility)
    (supplied : Supplied ctx w inputs env)
    (exact_ : ∀ input ∈ inputs, ∀ v : input.ty.Denote, Admitted ctx input.ty v →
      (Value.pack input.ty v).as input.ty = some v) :
    consumed w.native (tapeNames visibility inputs) = argumentTape visibility inputs env := by
  induction inputs with
  | nil => rfl
  | cons input inputs ih =>
    obtain ⟨⟨v, at_, carries⟩, others⟩ := List.forall_mem_cons.mp supplied
    obtain ⟨back, backs⟩ := List.forall_mem_cons.mp exact_
    have rest := ih others backs
    unfold tapeNames argumentTape at rest ⊢
    rw [List.flatMap_cons, List.flatMap_cons, consumed_append, rest]
    congr 1
    split
    · rename_i same
      subst same
      rw [consumed_plain, at_, Option.bind_some, back v carries.admitted]
      exact carries.wires
    · rfl

theorem inputs_known {inputs : List Input} {p : Piece}
    (compiled : compileInputs steps inputs = some p) : ∀ input ∈ inputs,
      hosted input.ty = Bool.true ∧ ∃ rep, (input.name, (input.ty, rep)) ∈ p.binds := by
  induction inputs generalizing p with
  | nil => simp
  | cons input inputs ih =>
    obtain ⟨_, kind, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨f, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    refine List.forall_mem_cons.mpr ⟨⟨guard_true kind, f.rep, List.mem_cons_self⟩, ?_⟩
    intro other inside
    obtain ⟨kind, rep, found⟩ := ih tail other inside
    exact ⟨kind, rep, List.mem_cons_of_mem _ found⟩

theorem admitted_back {ty : Ty} {v : ty.Denote} (kind : hosted ty = Bool.true)
    (good : Admitted ctx ty v) : (Value.pack ty v).as ty = some v := by
  unfold hosted at kind
  split at kind <;> try contradiction
  case h_4 =>
    simp only [Admitted, canonical_eq, Bool.and_eq_true, beq_iff_eq] at good
    simp [Value.pack, Value.as, good.1, good.2]
  all_goals simp [Value.pack, Value.as]

/-- What both sides of a call agree on. -/
structure CallRan (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Constraint)
    (call : Entrypoint) (c : Compiled) (env : EvalEnv) (state : LedgerState) (xs : Ledger)
    (prior : List Cell) (made last values : EvalEnv) (next : LedgerState) (log : List Event)
    (successor : Ledger) : Prop where
  constraints : runConstraints ctx env call.circuit.constraints = .ok ()
  outputs : evaluated ctx env call.circuit.outputs = .ok made
  effects : observe ctx (guarded call) (made ++ env) state = .ok (last, next, log)
  encoded : encodeState next = some successor
  returns : call.evalReturns ctx last = .ok values
  answer : (returnRow steps).map (·.read w.native) = returnTape values
  rows : ∀ step ∈ steps, Holds ctx hash w step
  tested : ∀ step ∈ steps, Tested w step
  tests : ∀ t ∈ c.tests, t.passes ctx (host w c.symbols) = Bool.true
  moved : runItems ctx (host w c.symbols) c.items (start xs prior) =
    some (start successor (prior ++ argumentCells call.circuit.inputs env ++
      log.flatMap Event.cells))
  publicTape : consumed w.native (inputNames .«public» steps) =
    argumentTape .«public» call.circuit.inputs env ++ log.flatMap Event.tape
  privateTape : consumed w.native (inputNames .«private» steps) =
    argumentTape .«private» call.circuit.inputs env

theorem call_ran {call : Entrypoint} {c : Compiled} {prior : List Cell}
    (compiled : compileEntry steps call = some c) (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step)
    (supplied : Supplied ctx w call.circuit.inputs env)
    (outside : ∀ n, n ∉ call.circuit.inputs.map (·.name) → env.lookup n = none)
    (encoded : encodeState state = some xs)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧ ∃ m,
        runItems ctx (host w c.symbols) c.items (start xs prior) = some m) ∨
      (Coordinates ctx ∧ runConstraints ctx env call.circuit.constraints = .ok () ∧
        ∃ made last values next log, evaluated ctx env call.circuit.outputs = .ok made ∧
          observe ctx (guarded call) (made ++ env) state = .ok (last, next, log) ∧
          call.evalReturns ctx last = .ok values ∧
          ∀ e ∈ log, ∀ v ∈ e.values, Wired w v.1 v.2)) :
    ∃ made last values next log successor, CallRan ctx hash w steps call c env state xs prior made
      last values next log successor := by
  obtain ⟨i, k, o, e, r, reads, parts⟩ := compile_parts compiled
  obtain ⟨bound, rowsI, bitsI, names⟩ :=
    inputs_sound (hash := hash) modulus defined parts.inputs supplied
  obtain ⟨constraints, rowsK, bitsK⟩ := constraints_sound modulus defined bound
    parts.constraints (tried.imp And.left fun h => ⟨h.1, h.2.1⟩)
  obtain ⟨made, outputs, madeNames, boundO, rowsO, bitsO⟩ := outputs_sound modulus defined bound
    parts.outputs (tried.imp And.left fun ⟨law, _, made, _, _, _, _, ran, _⟩ => ⟨law, made, ran⟩)
  have apart : ∀ n, n ∈ i.binds.map Prod.fst → made.lookup n = none := by
    intro n inside
    cases found : made.lookup n with
    | none => rfl
    | some v =>
      have other := List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup found)
      have distinct := parts.distinct
      rw [madeNames] at other
      rw [List.map_append, List.nodup_append] at distinct
      exact absurd rfl (distinct.2.2 n other n inside)
  have both : Bound ctx w (o.binds ++ i.binds) (made ++ env) := by
    intro n ty rep found
    rw [List.lookup_append] at found ⊢
    cases first : o.binds.lookup n with
    | some s =>
      rw [first] at found
      cases found
      obtain ⟨v, at_, is⟩ := boundO n _ _ first
      exact ⟨v, by rw [at_]; rfl, is⟩
    | none =>
      rw [first] at found
      obtain ⟨v, at_, is⟩ := bound n ty rep found
      refine ⟨v, ?_, is⟩
      rw [apart n (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup found)), at_]
      rfl
  have missing : ∀ n, n ∉ (o.binds ++ i.binds).map Prod.fst → (made ++ env).lookup n = none := by
    intro n away
    rw [List.map_append, List.mem_append, not_or, ← madeNames, names] at away
    rw [List.lookup_append, outside n away.2]
    cases found : made.lookup n with
    | none => rfl
    | some v => exact absurd (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup found)) away.1
  have hosts := host_hosts w c.symbols
  have known : ∀ input ∈ call.circuit.inputs, hosted input.ty = Bool.true ∧
      ∃ rep, (o.binds ++ i.binds).lookup input.name = some (input.ty, rep) := by
    intro input inside
    obtain ⟨kind, rep, found⟩ := inputs_known parts.inputs input inside
    exact ⟨kind, rep, lookup_of_mem parts.distinct (List.mem_append_right _ found)⟩
  have wide : Hosts (host w c.symbols) w (o.binds ++ i.binds) := fun n ty rep found =>
    hosts n ty rep (compileAll_extends parts.effects found)
  have arguments := arguments_run modulus wide both known (xs := xs) prior
  have same : argumentCells call.circuit.inputs (made ++ env) =
      argumentCells call.circuit.inputs env := by
    unfold argumentCells List.flatMap
    refine congrArg List.flatten (List.map_congr_left fun input inside => ?_)
    rw [List.lookup_append, apart input.name (names ▸ List.mem_map_of_mem inside)]
    rfl
  rw [same] at arguments
  obtain ⟨last, next, log, successor, effects, ran, tape⟩ :=
    walk_ran (hash := hash) (reads := prior ++ argumentCells call.circuit.inputs env)
      parts.effects modulus defined both missing hosts encoded (by
        refine tried.imp ?_ ?_
        · rintro ⟨all, m, done⟩
          rw [parts.items, runItems_append, arguments] at done
          exact ⟨all, m, done⟩
        · rintro ⟨law, _, made', last, _, next, log, again, ran, _, wired⟩
          cases Except.ok.inj (outputs.symm.trans again)
          exact ⟨law, last, next, log, ran, wired⟩)
  obtain ⟨values, returns, answer, rowsR, bitsR⟩ := returns_sound (hash := hash) modulus defined
    ran.bound parts.returns (tried.imp And.left
      fun ⟨law, _, _, _, values, _, _, again, seen, returns, _⟩ => ⟨law, values, by
        cases Except.ok.inj (outputs.symm.trans again)
        cases Except.ok.inj (effects.symm.trans seen)
        exact returns⟩)
  have passed := covered_accepts (hash := hash) defined ?_ ?_ parts.covers
  refine ⟨made, last, values, next, log, successor, {
    constraints, outputs, effects, returns, answer
    encoded := ran.encoded
    rows := fun s mem => (passed s mem).1
    tested := fun s mem => (passed s mem).2
    tests := parts.tests ▸ ran.tests
    moved := ?_
    publicTape := ?_
    privateTape := ?_ }⟩
  rotate_left 3
  · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨rowsI, rowsK⟩, rowsO⟩, ran.rows⟩, rowsR⟩
  · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨bitsI, bitsK⟩, bitsO⟩, ran.bits⟩, bitsR⟩
  · rw [parts.items, runItems_append, arguments, Option.bind_some, ran.moved]
  · rw [parts.publicNames, consumed_append, tape _ parts.names, argument_tape _ supplied]
    exact fun input inside v good => admitted_back (known input inside).1 good
  · rw [parts.privateNames, argument_tape _ supplied]
    exact fun input inside v good => admitted_back (known input inside).1 good

end OpenZeppelinPort.ConfidentialTokenNative
