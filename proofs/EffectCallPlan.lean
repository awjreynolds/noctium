import proofs.EffectCallPlanFits

/-! The plan file of one call, and its meaning. A checked plan gives exactly the program that the
circuit publishes, and its reads, tests and returns are those of the call. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation Verification.NativeRelationJson
open OpenZeppelinPort.ConfidentialTokenNative
open Zkir (Constraint Witness)
open Zkir.Constraint (Holds)
open Lean (Json)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint} {Γ : Symbols}
  {env : EvalEnv}

/-- The transcript values that the host takes, in the declared order. A value whose condition is
false is not in the transcript. -/
def activeWhen (ctx : EvalContext) (env : EvalEnv) : Option (Expr .bool) → Option _root_.Bool
  | none => some Bool.true
  | some condition => (condition.eval ctx env).toOption

def Taken.tape (ctx : EvalContext) (env : EvalEnv) (taken : Taken) : Option (List Scalar) :=
  (activeWhen ctx env taken.guard).bind fun active => if active then
    ((Expr.ref (ty := taken.ty) taken.name).eval ctx env).toOption.map fun v =>
      valueFields (Value.pack taken.ty v)
  else some []

def readTape (ctx : EvalContext) (env : EvalEnv) (reads : List Taken) : Option (List Scalar) :=
  (reads.mapM (Taken.tape ctx env)).map List.flatten

def returnTape (ctx : EvalContext) (env : EvalEnv) (returns : List Returned) :
    Option (List Scalar) :=
  (returns.mapM fun (out : Returned) => (out.value.2.eval ctx env).toOption.map fun v =>
    valueFields (Value.pack out.value.1 v)).map List.flatten

def wiresOf : Rep → Option (List Operand)
  | .field a => some [a]
  | .bytes hi lo => some [hi, lo]
  | _ => none

def valueWires (steps : List Constraint) (Γ : Symbols) {ty : Ty} (e : Expr ty) : Option (List Operand) :=
  (locate steps fuel Γ e).bind fun f => wiresOf f.rep

def named : Operand → Option String
  | .reference name => some name
  | _ => none

def conditionWire (steps : List Constraint) (Γ : Symbols) :
    Option (Expr .bool) → Option (Option String)
  | none => some none
  | some condition => match valueWires steps Γ condition with
    | some [wire] => (named wire).map some
    | _ => none

def conditionOperand : Option String → Operand
  | none => .immediate one
  | some g => .reference g

/-- The public input behind a wire. A conditional value may pass through a selection. -/
def source (steps : List Constraint) (g : Option String) (a : Operand) : Option String :=
  ((inputNames .«public» steps).map Prod.snd).find? fun name =>
    gated steps (conditionOperand g) (.reference name) a

/-- The transcript wires of one declared value, with the wire of its condition. -/
def Taken.wires (steps : List Constraint) (Γ : Symbols) (taken : Taken) :
    Option (List (Option String × String)) :=
  (conditionWire steps Γ taken.guard).bind fun g =>
    (valueWires steps Γ (Expr.ref (ty := taken.ty) taken.name)).bind fun wires =>
      (wires.mapM (source steps g)).map fun names => names.map (g, ·)

/-- The circuit asserts this condition. -/
def asserted (steps : List Constraint) (Γ : Symbols) (test : Expr .bool) : _root_.Bool :=
  match valueWires steps Γ test with
  | some [a] => a = .immediate one || steps.contains (.assert a)
  | _ => Bool.false

/-- The circuit forces this wire to zero. -/
def silent (steps : List Constraint) (a : Operand) : _root_.Bool := steps.any fun
  | .testEq b (.immediate v) d => b = a && v = zero &&
    steps.contains (.assert (.reference d))
  | _ => Bool.false

def expressionNames {ty : Ty} (e : Expr ty) : List String := Backend.Impact.expressionNames e

/-- The names that a plan uses. -/
def HostPlan.names (plan : HostPlan) : List String :=
  plan.reads.flatMap (fun taken => (taken.guard.map expressionNames).getD []) ++
    plan.tests.flatMap expressionNames ++
    plan.items.flatMap (fun item => (item.guard.map expressionNames).getD [] ++
      item.op.fieldGroups.flatten.flatMap expressionNames) ++
    plan.returns.flatMap (fun out => expressionNames out.value.2) ++
    plan.outputs.flatMap (fun out => expressionNames out.value.2) ++
    plan.constraints.flatMap expressionNames

/-- The private inputs that some part of this plan names. -/
def opened (call : Entrypoint) (plan : HostPlan) : List String :=
  ((privateInputs call).map (·.name)).filter plan.names.contains

/-- Every name except the private inputs that the plan does not need. -/
def visible (call : Entrypoint) (plan : HostPlan) (name : String) : _root_.Bool :=
  (opened call plan).contains name || !((privateInputs call).map (·.name)).contains name

/-- The declared membership reads of absent keys. The source gives them no name. -/
def HostPlan.absent (plan : HostPlan) : List String :=
  ((List.range plan.reads.length).map absence).filter fun name =>
    plan.reads.any (·.name = name)

/-- The values of the host: those of the source run, and false for each absent key. -/
def view (call : Entrypoint) (plan : HostPlan) (env : EvalEnv) : EvalEnv :=
  plan.absent.map (·, .bool Bool.false) ++ env.filter fun row => visible call plan row.1

def absentWire (name : String) : Operand := .reference ("%input_" ++ name)

def hostSymbols (call : Entrypoint) (plan : HostPlan) (Γ : Symbols) : Symbols :=
  plan.absent.map (fun name => (name, (.bool, .field (absentWire name)))) ++
    Γ.filter fun row => visible call plan row.1

/-- The assertions of the source in the form of the plan, after `count` public values. The compiler
gives a conditional assertion another form, so its place is open here. -/
def required : Nat → List Conditional → List (Option Json)
  | _, [] => []
  | count, (.require condition, guard) :: rest =>
    (if guard.isNone then some (NativeExpression.toJson condition) else none) ::
      required count rest
  | count, (.requireAbsent .., _) :: rest =>
    some (NativeExpression.toJson (.eq (.ref (absence count) : Expr .bool) (.bool Bool.false))) ::
      required (count + 1) rest
  | count, (effect, _) :: rest => required (count + reads effect) rest

/-- The plan names the assertions of the source in their order and without another test. -/
def testsSource (call : Entrypoint) (plan : HostPlan) : _root_.Bool :=
  let expected := required (opening call) (conditional call)
  match arrayField plan.file "guards" with
  | .ok written => written.size = expected.length &&
      (written.toList.zip expected).all fun (test, assertion) =>
        assertion.all (sameJson ArtifactBytes.maxDepth · test)
  | .error _ => Bool.false

/-- The plan that the compiler writes for this call of the source in a build without standalone
circuit files. Nothing when the compiler refuses the call, the state or the constructor. -/
def writtenPlans (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) : List Json :=
  let call := Passes.pruneEntrypoint call
  match Backend.Impact.lower decls call with
  | .ok lowered => (Compiler.nativePlanJsonChecked TargetProfile.current contract decls ctor call
      lowered (standaloneFile := Bool.false)).toOption.toList
  | .error _ => []

/-- The file is a plan that the compiler writes for this call of the source, in every field. -/
def describesSource (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (plan : HostPlan) : _root_.Bool :=
  (writtenPlans contract ctor decls call).any (plan.file == ·)

/-- The output expression and the output name have the same wires. -/
def computed (steps : List Constraint) (Γ : Symbols) (out : Returned) : _root_.Bool :=
  match locate steps fuel Γ out.value.2,
      locate steps fuel Γ (Expr.ref (ty := out.value.1) out.name) with
  | some value, some known => value.rep = known.rep
  | _, _ => Bool.false

/-- The plan takes the transcript values of the circuit in their order, has one instruction for
each Impact row and returns the returned wires. Its outputs are the outputs of the circuit. The
circuit asserts each test and each constraint. -/
def agreesPlan (steps : List Constraint) (call : Entrypoint) (final : Symbols) (plan : HostPlan) :
    _root_.Bool :=
  let Γ := hostSymbols call plan final
  plan.absent.all (fun name => silent steps (absentWire name)) &&
    (plan.reads.mapM (Taken.wires steps Γ)).map List.flatten = some (inputNames .«public» steps) &&
    plan.tests.all (asserted steps Γ) && fits steps Γ plan.items (steps.filterMap impactRow) &&
    (plan.returns.mapM fun (out : Returned) => valueWires steps Γ out.value.2).map List.flatten =
      some (returnRow steps) &&
    plan.outputs.all (computed steps Γ) && plan.constraints.all (asserted steps Γ)

/-- The part of `checkPlan` that follows the parsing of both files. `written` are the plans that
the compiler writes for this call of the source. -/
def checkParsed (steps : List Constraint) (call : Entrypoint) (final : Symbols) (written : List Json)
    (file : Json) : _root_.Bool :=
  match readPlan call file with
  | .ok plan => written.any (plan.file == ·) && testsSource call plan &&
      agreesPlan steps call final plan
  | .error _ => Bool.false

def checkPlan (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes) : _root_.Bool :=
  match circuitRows circuit, ArtifactBytes.parseWithLimit (1024 * 1024) impact with
  | .ok steps, .ok file => match compileParts steps decls call with
    | some p => checkParsed steps call p.final (writtenPlans contract ctor decls call) file
    | none => Bool.false
  | _, _ => Bool.false

private theorem computed_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {out : Returned}
    (ok : computed steps Γ out = Bool.true) : ∃ v, out.value.2.eval ctx env = .ok v ∧
      (Expr.ref (ty := out.value.1) out.name).eval ctx env = .ok v := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  unfold computed at ok
  split at ok <;> try contradiction
  rename_i value known here there
  obtain ⟨v, first, is, _⟩ := locate_sound (hash := hash) modulus defined here bound (.inl rows)
  obtain ⟨u, second, is', _⟩ := locate_sound (hash := hash) modulus defined there bound (.inl rows)
  rw [of_decide_eq_true ok] at is
  cases is.unique is'
  exact ⟨v, first, second⟩

private theorem wires_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {ty : Ty}
    {e : Expr ty} {wires : List Operand} (found : valueWires steps Γ e = some wires) :
    ∃ v, e.eval ctx env = .ok v ∧
      wires.map (·.read w.native) = valueFields (Value.pack ty v) := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  obtain ⟨f, located, shown⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
    (.inl rows)
  refine ⟨v, value, ?_⟩
  obtain ⟨rep, _, _⟩ := f
  cases rep <;> cases shown
  · cases ty <;> try exact is.elim
    · exact congrArg (· :: []) (field_native is)
    · exact congrArg (· :: []) is
    · exact congrArg (· :: []) (by rw [← is.1, scalar_val])
  · unfold Rep.Is at is
    split at is <;> try contradiction
    rename_i same
    cases same
    simp [is.2.1, is.2.2, Value.pack, valueFields]

private theorem source_all (rows : ∀ step ∈ steps, Holds ctx hash w step) {g : Option String}
    (active : (g.all fun g => w.native g = one) = Bool.true) {wires : List Operand}
    {found : List String} (ok : wires.mapM (source steps g) = some found) :
    wires.map (·.read w.native) = found.map w.native := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  have on : (conditionOperand g).read w.native = one := by
    cases g
    · rfl
    · simpa [conditionOperand, Operand.read] using active
  induction wires generalizing found with
  | nil => cases ok; rfl
  | cons a wires ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨n, one_, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ns, more, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have from_ : gated steps (conditionOperand g) (.reference n) a = Bool.true :=
      List.find?_some (p := fun name => gated steps (conditionOperand g) (.reference name) a) one_
    rw [List.map_cons, List.map_cons, ih more, gated_read defined from_ on]
    rfl

private theorem consumed_same (g : Option String) (found : List String) :
    consumed w.native (found.map (g, ·)) =
      if g.all fun g => w.native g = one then found.map w.native else [] := by
  induction found with
  | nil => simp [consumed]
  | cons n found ih =>
    unfold consumed at ih ⊢
    rw [List.map_cons, List.filterMap_cons]
    by_cases on : (g.all fun g => w.native g = one) = Bool.true
    · simp only [on, ite_true] at ih ⊢
      rw [ih]; rfl
    · simp only [on] at ih ⊢
      exact ih

private theorem declared_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {taken : Taken} {found : List (Option String × String)}
    (ok : taken.wires steps Γ = some found) :
    taken.tape ctx env = some (consumed w.native found) := by
  obtain ⟨g, guarded, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨wires, located, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ns, names_, rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨v, value, reads⟩ := wires_sound modulus rows bound located
  have condition : ∃ b, activeWhen ctx env taken.guard = some b ∧
      (g.all fun g => w.native g = one) = b := by
    cases when_ : taken.guard with
    | none => rw [when_] at guarded; cases guarded; exact ⟨Bool.true, rfl, rfl⟩
    | some c =>
      rw [when_, conditionWire] at guarded
      split at guarded <;> try contradiction
      rename_i wire at_
      obtain ⟨name, called, rfl⟩ := Option.map_eq_some_iff.mp guarded
      cases wire <;> cases called
      obtain ⟨b, tested, bits⟩ := wires_sound modulus rows bound at_
      refine ⟨b, by simp [activeWhen, tested, Except.toOption], ?_⟩
      have flag : w.native name = bit b := (List.cons.inj bits).1
      cases b <;> simp [flag, bit, zero_ne_one]
  obtain ⟨b, tested, flag⟩ := condition
  rw [consumed_same, flag, Taken.tape, tested, value]
  cases b
  · rfl
  · rw [source_all rows flag names_] at reads
    simp [Except.toOption, reads]

private theorem gathered_all {α β γ : Type} {f : α → Option (List β)} {g : α → Option (List γ)}
    (h : List β → List γ) (join : ∀ a b, h (a ++ b) = h a ++ h b) (start : h [] = [])
    {items : List α} (each : ∀ a ∈ items, ∀ b, f a = some b → g a = some (h b)) {all : List β}
    (ok : (items.mapM f).map List.flatten = some all) :
    (items.mapM g).map List.flatten = some (h all) := by
  induction items generalizing all with
  | nil => cases ok; exact congrArg some start.symm
  | cons a items ih =>
    obtain ⟨first, others⟩ := List.forall_mem_cons.mp each
    rw [List.mapM_cons] at ok
    cases one_ : f a with
    | none => rw [one_] at ok; cases ok
    | some b =>
      cases more : items.mapM f with
      | none => rw [one_, more] at ok; cases ok
      | some bs =>
        rw [one_, more] at ok
        cases ok
        obtain ⟨cs, ran, flat⟩ := Option.map_eq_some_iff.mp
          (ih others (all := bs.flatten) (by rw [more]; rfl))
        rw [List.mapM_cons, first b one_, ran]
        change some (h b ++ cs.flatten) = some (h (b ++ bs.flatten))
        rw [flat, join]

private theorem reads_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {reads : List Taken} {found : List (Option String × String)}
    (ok : (reads.mapM (Taken.wires steps Γ)).map List.flatten = some found) :
    readTape ctx env reads = some (consumed w.native found) :=
  gathered_all (consumed w.native) (fun _ _ => List.filterMap_append ..) rfl
    (fun _ _ _ one_ => declared_sound modulus rows bound one_) ok

private theorem returned_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {returns : List Returned} {found : List Operand}
    (ok : (returns.mapM fun (out : Returned) => valueWires steps Γ out.value.2).map List.flatten = some found) :
    returnTape ctx env returns = some (found.map (·.read w.native)) :=
  gathered_all
    (g := fun (out : Returned) => (out.value.2.eval ctx env).toOption.map fun v =>
      valueFields (Value.pack out.value.1 v))
    (List.map fun (a : Operand) => a.read w.native) (fun _ _ => List.map_append ..) rfl
    (fun _ _ _ one_ => by
      obtain ⟨v, value, reads⟩ := wires_sound modulus rows bound one_
      simp [value, Except.toOption, reads]) ok

private theorem asserted_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {test : Expr .bool} (ok : asserted steps Γ test = Bool.true) :
    test.eval ctx env = .ok Bool.true := by
  unfold asserted at ok
  split at ok <;> try contradiction
  rename_i a located
  obtain ⟨b, value, bits⟩ := wires_sound modulus rows bound located
  have wired : a.read w.native = bit b := by simpa [Value.pack, valueFields] using bits
  have nonzero : a.read w.native ≠ zero := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
    rcases ok with rfl | inside
    · exact zero_ne_one.symm
    · exact rows _ inside
  cases b
  · exact absurd wired nonzero
  · exact value

private theorem silent_sound (rows : ∀ step ∈ steps, Holds ctx hash w step) {a : Operand}
    (ok : silent steps a = Bool.true) : a.read w.native = zero := by
  obtain ⟨step, inside, ok⟩ := List.any_eq_true.mp ok
  split at ok <;> try contradiction
  rename_i b v d
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨rfl, rfl⟩, asserted_⟩ := ok
  have tested : w.native d = bit (decide (b.read w.native = zero)) := rows _ inside
  have nonzero : w.native d ≠ zero := rows _ asserted_
  by_cases same : b.read w.native = zero
  · exact same
  · simp [tested, same, bit] at nonzero

private theorem lookup_filter {α : Type} (keep : String → _root_.Bool) (rows : List (String × α))
    (name : String) : (rows.filter fun row => keep row.1).lookup name =
      if keep name then rows.lookup name else none := by
  induction rows with
  | nil => cases keep name <;> rfl
  | cons row rows ih =>
    obtain ⟨key, value⟩ := row
    rw [List.filter_cons, List.lookup_cons]
    by_cases same : name = key
    · subst same
      cases kept : keep name
      · simpa [kept] using ih
      · simp
    · have other := beq_false_of_ne same
      cases kept : keep key <;> simp [List.lookup_cons, other, ih]

private theorem bound_host {call : Entrypoint} {plan : HostPlan} (bound : Bound ctx w Γ env)
    (zeros : ∀ name ∈ plan.absent, (absentWire name).read w.native = zero) :
    Bound ctx w (hostSymbols call plan Γ) (view call plan env) := by
  unfold hostSymbols view
  generalize plan.absent = absent at zeros
  induction absent with
  | nil =>
    intro name ty rep found
    rw [List.map_nil, List.nil_append, lookup_filter] at found
    split at found <;> try contradiction
    rename_i kept
    obtain ⟨v, value, is⟩ := bound name ty rep found
    exact ⟨v, by rw [List.map_nil, List.nil_append, lookup_filter, ite_eq_left kept, value], is⟩
  | cons first rest ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp zeros
    intro name ty rep found
    rw [List.map_cons, List.cons_append, List.lookup_cons] at found ⊢
    cases same : name == first <;> rw [same] at found
    · exact ih others name ty rep found
    · cases found
      exact ⟨Bool.false, rfl, here⟩

variable {contract : Lean.Name} {ctor : Option Constructor} {decls : List StateDecl} {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes}
  {state : LedgerState} {xs : List Node} {out : Outcome}

/-- What a host gets from the parts of a plan over its values. The declared reads are the public
transcript. Each output expression has the value of that output. The operations are the program
that the circuit publishes. The returns are the returned fields. Each test and each constraint of
the plan holds. -/
structure Follows (plan : HostPlan) (ctx : EvalContext) (host : EvalEnv)
    (groups : List (List Scalar)) (out : Outcome) : Prop where
  reads : readTape ctx host plan.reads = some out.streams.publicValues
  outputs : ∀ made ∈ plan.outputs, ∃ v, made.value.2.eval ctx host = .ok v ∧
    (Expr.ref (ty := made.value.1) made.name).eval ctx host = .ok v
  program : program ctx host plan.items = some groups
  returns : returnTape ctx host plan.returns = some out.returned
  tests : ∀ test ∈ plan.tests, test.eval ctx host = .ok Bool.true
  constraints : ∀ test ∈ plan.constraints, test.eval ctx host = .ok Bool.true

/-- The host follows this plan over the values of the source run with the arguments `env`,
without the private inputs that the plan does not need. Its program is the one that the accepted
circuit publishes, and it runs from the entering state to the next state of the source call. -/
def BuildsWith (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash)
    (state : LedgerState) (xs : List Node) (env : EvalEnv) (out : Outcome) : Prop :=
  ∃ steps w plan final, circuitRows circuit = .ok steps ∧
    Satisfies ctx hash steps w out.streams ∧ hostPlan call impact = .ok plan ∧
    CalledWith decls call ctx state env out ∧
    (∃ made next log, call.circuit.run ctx env = .ok made ∧
      observe ctx (conditional call) (made ++ env) (entering state) = .ok (final, next, log)) ∧
    Follows plan ctx (view call plan final) (published w steps) out ∧
    execute (published w steps) (holding [] xs state.events) =
      some ⟨[(Bool.true, .array out.state)], out.events, 0⟩ ∧
    testsSource call plan = Bool.true ∧
    describesSource contract ctor decls call plan = Bool.true

/-- `BuildsWith` for some arguments in the declared order. -/
def Builds (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash)
    (state : LedgerState) (xs : List Node) (out : Outcome) : Prop :=
  ∃ env, env.map Prod.fst = call.circuit.inputs.map (·.name) ∧
    BuildsWith contract ctor decls call circuit impact ctx hash state xs env out

/-- The plan can be read, asserts what the source asserts and agrees with the decoded circuit. -/
def checkAgreed (decls : List StateDecl) (call : Entrypoint)
    (circuit impact : ArtifactBytes.Bytes) : _root_.Bool :=
  match circuitRows circuit, hostPlan call impact with
  | .ok steps, .ok plan => match compileParts steps decls call with
    | some p => testsSource call plan && agreesPlan steps call p.final plan
    | none => Bool.false
  | _, _ => Bool.false

/-- What `BuildsWith` says about the run of the plan. It does not compare the plan file with what
the compiler writes. -/
def FollowedBy (decls : List StateDecl) (call : Entrypoint) (circuit impact : ArtifactBytes.Bytes)
    (ctx : EvalContext) (hash : Hash) (state : LedgerState) (xs : List Node) (out : Outcome) :
    Prop :=
  ∃ env, env.map Prod.fst = call.circuit.inputs.map (·.name) ∧
    ∃ steps w plan final, circuitRows circuit = .ok steps ∧
      Satisfies ctx hash steps w out.streams ∧ hostPlan call impact = .ok plan ∧
      CalledWith decls call ctx state env out ∧
      (∃ made next log, call.circuit.run ctx env = .ok made ∧
        observe ctx (conditional call) (made ++ env) (entering state) = .ok (final, next, log)) ∧
      Follows plan ctx (view call plan final) (published w steps) out ∧
      execute (published w steps) (holding [] xs state.events) =
        some ⟨[(Bool.true, .array out.state)], out.events, 0⟩ ∧
      testsSource call plan = Bool.true

theorem accepted_followed (checked : check decls call circuit = Bool.true)
    (agreed : checkAgreed decls call circuit impact = Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    FollowedBy decls call circuit impact ctx hash state xs out := by
  obtain ⟨checked, scene⟩ := check_in checked
  obtain ⟨steps, w, p, env, final, decoded, compiled, sat, ran, answer, behind⟩ :=
    to_behind_in checked scene encoded native
  unfold checkAgreed at agreed
  rw [decoded] at agreed
  split at agreed <;> try contradiction
  rename_i plan same read_
  cases same
  simp only [compiled, agreesPlan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    at agreed
  obtain ⟨asks, ⟨⟨⟨⟨⟨zeros, reads⟩, tests⟩, rows⟩, returns⟩, outputs⟩, constraints⟩ := agreed
  have bound := bound_host (call := call) behind.bound fun name inside =>
    silent_sound sat.constraints (zeros name inside)
  refine ⟨env, behind.order, steps, w, plan, final, decoded, sat, read_, behind.called,
    behind.seen, ?_, ran, asks⟩
  exact {
    reads := by rw [reads_sound sat.modulus sat.constraints bound reads, sat.publicInputs]
    outputs := fun made inside =>
      computed_sound sat.modulus sat.constraints bound (outputs made inside)
    program := fits_sound sat.modulus sat.constraints bound rows
    returns := by rw [returned_sound sat.modulus sat.constraints bound returns, answer]
    tests := fun test inside => asserted_sound sat.modulus sat.constraints bound (tests test inside)
    constraints := fun test inside =>
      asserted_sound sat.modulus sat.constraints bound (constraints test inside) }

private theorem planned_parts
    (planned : checkPlan contract ctor decls call circuit impact = Bool.true) :
    checkAgreed decls call circuit impact = Bool.true ∧
      ∃ plan, hostPlan call impact = .ok plan ∧
        describesSource contract ctor decls call plan = Bool.true := by
  unfold checkPlan at planned
  split at planned <;> try contradiction
  rename_i steps file decoded parsed
  split at planned <;> try contradiction
  rename_i p compiled
  unfold checkParsed at planned
  split at planned <;> try contradiction
  rename_i plan read_
  have read_ : hostPlan call impact = .ok plan := by rw [hostPlan, parsed]; exact read_
  simp only [Bool.and_eq_true] at planned
  refine ⟨?_, plan, read_, planned.1.1⟩
  simp only [checkAgreed, decoded, read_, compiled, planned.1.2, planned.2, Bool.and_self]

/-- An accepted circuit has a source call, and the host follows the plan for that call. -/
theorem accepted_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    Builds contract ctor decls call circuit impact ctx hash state xs out := by
  obtain ⟨agreed, written, first, describes⟩ := planned_parts planned
  obtain ⟨env, order, steps, w, plan, final, decoded, sat, read_, called, seen, follows, ran,
    asks⟩ := accepted_followed checked agreed encoded native
  cases first.symm.trans read_
  exact ⟨env, order, steps, w, written, final, decoded, sat, first, called, seen, follows, ran,
    asks, describes⟩

/-- A successful source call has an accepted circuit, and the host follows its plan. -/
theorem called_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) (source : Called decls call ctx state out) :
    Builds contract ctor decls call circuit impact ctx hash state xs out :=
  accepted_builds checked planned encoded (to_accepted checked modulus law hash encoded source)

/-- A run of the source entrypoint with fixed arguments, from a state that encodes. The next
state encodes, the circuit accepts these arguments, and the host follows the plan over the values
of this run. -/
theorem run_builds (checked : check decls call circuit = Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) {outputs : EvalEnv} {next : LedgerState}
    (order : env.map Prod.fst = call.circuit.inputs.map (·.name))
    (ran : call.run ctx env state = .ok (outputs, next)) :
    ∃ out, encodeState decls next = some out.state ∧ Passes call env out.streams ∧
      Accepted circuit ctx hash xs state.events out ∧
      BuildsWith contract ctor decls call circuit impact ctx hash state xs env out := by
  obtain ⟨out, called, after, passes, native⟩ := run_accepted checked modulus law hash encoded ran
  obtain ⟨other, names, builds⟩ := accepted_builds checked planned encoded native
  obtain ⟨_, _, _, _, _, _, _, again, _⟩ := id builds
  cases called_same checked modulus order names called again
  exact ⟨out, after, passes, native, builds⟩

end Noctium.EffectCall
