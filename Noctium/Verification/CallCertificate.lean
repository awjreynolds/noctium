import Noctium.Verification.CallEffects
import Noctium.Verification.GenericStateKeys
import Noctium.Verification.ScalarCellZkirByteBinding
import Noctium.Verification.ShippedApplicability

/-! An executable check that ties a caller's source to a decoded relation, and
the theorem it justifies: the relation and its published operations accept a
call exactly when the source runs with the same claims to the same state. The
check compares the relation with an independent translation of the source, so
no fact about the compiler is used.

Covered callers have private native or unsigned inputs, cells of native,
unsigned or `Bytes<32>` type, and unguarded cell reads, cell writes and
contract-call claims. Constraints, returns, call arguments, maps, `require`,
guards and a read of a cell after its write are refused. So is a
contract that declares any other state, because `encodeState` has no slots for it
and the theorem would say nothing. -/

namespace Noctium.Verification.CallCertificate

open NativeRelation RelationExecution CallMachine CallExpression CallEffects
open ScalarNormalization (Canonical CanonicalInputs ScalarType)
open ShippedApplicability (assignedInputs)

/-- Run a caller and collect its claims. This is `Entrypoint.run` with
`runCalls` in place of the effect loop, for an entrypoint without guards. -/
def run (ctx : EvalContext) (sourceEntry : Entrypoint) (values : EvalEnv) (state : LedgerState) :
    Except String (List Claim × LedgerState) :=
  match Disclosure.entrypoint sourceEntry with
  | .error diagnostic => .error diagnostic.message
  | .ok _ =>
    if sourceEntry.effectGuards.all Option.isNone then
      match sourceEntry.circuit.run ctx values with
      | .error message => .error message
      | .ok outputs => runCalls ctx sourceEntry.effects (outputs ++ values) state
    else .error "a guarded effect is outside this statement"

def inputEnvironment (circuit : Circuit) : Environment :=
  circuit.inputs.map fun input => (input.name, input.ty, [.input ("%input_" ++ input.name)])

def scalarInput (input : Input) : _root_.Bool :=
  match input.ty with
  | .native => true
  | .uint maximum => decide (maximum ≤ ScalarPolicy.maxUint)
  | _ => false

/-- Whether `encodeState` has a slot for a declaration. -/
def coveredCell (declaration : StateDecl) : _root_.Bool :=
  match declaration.kind with
  | .cell .native | .cell (.bytes 32) => true
  | .cell (.uint maximum) => decide (maximum ≤ ScalarPolicy.maxUint)
  | _ => false

/-- What the input types and the types of the read cells guarantee. -/
def typeConditions (circuit : Circuit) (acts : List Act) : List Condition :=
  (circuit.inputs.flatMap fun input => typed input.ty [.input ("%input_" ++ input.name)]) ++
    acts.flatMap fun
      | .read _ ty names => typed ty (names.map .input)
      | _ => []

/-- A condition follows from a known one that is equal or bounds tighter. -/
def implied (known : List Condition) (condition : Condition) : _root_.Bool :=
  known.any fun other => other == condition ||
    match other, condition with
    | .atMost term maximum, .atMost term' maximum' => term == term' && decide (maximum ≤ maximum')
    | _, _ => false

/-- The relation inputs which the reads bind. -/
def readNames (acts : List Act) : List String :=
  acts.flatMap fun
    | .read _ _ names => names
    | _ => []

/-- A context with the relation's modulus. Validation uses no oracle of it. -/
private def validationContext : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"

private theorem capabilities_eq {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus) :
    evaluationCapabilities ctx = evaluationCapabilities validationContext := by
  simp [evaluationCapabilities, modulus, validationContext]

/-- Decide everything about the source that the theorem needs. -/
def sourceChecks (declarations : List StateDecl) (sourceEntry : Entrypoint) : _root_.Bool :=
  (Disclosure.entrypoint sourceEntry).isOk &&
  sourceEntry.effectGuards.all Option.isNone &&
  sourceEntry.circuit.constraints.isEmpty && sourceEntry.circuit.outputs.isEmpty &&
  sourceEntry.returns.isEmpty && sourceEntry.callInputs.isEmpty &&
  sourceEntry.circuit.inputs.all scalarInput &&
  (sourceEntry.circuit.validate (evaluationCapabilities validationContext)).isOk &&
  decide (declarations.map (·.name)).Nodup && declarations.all coveredCell &&
  decide (sourceEntry.effects.length < Field.modulus)

/-- Decide that a relation publishes the translated operations and nothing else,
constrains its inputs exactly as the source does, and keeps each source input in
its type. -/
def relationChecks (circuit : Circuit) (acts : List Act) (conditions : List Condition)
    (after : RelationExecution.Outcome) : _root_.Bool :=
  readable acts && acts.all Act.narrow && (acts.flatMap Act.ops).all Op.fits &&
  decide (after.groups = (acts.flatMap Act.ops).map (Op.fields .const)) &&
  after.returns.isEmpty &&
  after.conditions.all (implied (conditions ++ typeConditions circuit acts)) &&
  conditions.all (implied (after.conditions ++ typeConditions circuit acts)) &&
  decide (readNames acts).Nodup &&
  uniqueNames (circuit.inputs.map (·.name)) &&
  circuit.inputs.all fun input =>
    (typed input.ty [.input ("%input_" ++ input.name)]).all (implied after.conditions) &&
    decide ("%input_" ++ input.name ∉ readNames acts) &&
    decide (after.bindings.lookup ("%input_" ++ input.name) =
      some (.input ("%input_" ++ input.name)))

/-- Check one decoded relation against the source entrypoint. A covered caller
returns nothing, so its relation must declare no outputs. The ledger ties a call to
its proof through the communication commitment, so the relation must request it. -/
def check (declarations : List StateDecl) (sourceEntry : Entrypoint) (program : Program) :
    _root_.Bool :=
  sourceChecks declarations sourceEntry && program.outputArity == 0 &&
  program.communicationsCommitment &&
  match translate declarations sourceEntry.effects (inputEnvironment sourceEntry.circuit),
      execute program.instructions [] [] with
  | some (acts, conditions), some after =>
    relationChecks sourceEntry.circuit acts conditions after
  | _, _ => false

/-- One ledger call that a relation accepts with a given assignment. The assignment
satisfies the relation, and the fields of `operations` in order are the public
vector. The operations run from the slots of the caller, with no claimed call, to
`nextSlots` and exactly `claims`. They are whatever the transcript holds. No clause
runs the source or mentions the compiler's plan. -/
def AcceptedBy (program : Program) (hash : Hash) (assignment : Assignment)
    (slots : List (Cell Scalar)) (claims : List Claim) (nextSlots : List (Cell Scalar)) : Prop :=
  ∃ streams publicGroups operations entries,
    CircuitSatisfies hash program streams assignment publicGroups ∧
    publicGroups.flatten = (operations.map CallMachine.group).flatten ∧
    operations.all Op.fits = _root_.Bool.true ∧
    encodeClaims 0 claims = some entries ∧
    CallMachine.run operations (stack slots []) = some (stack nextSlots entries)

/-- One accepted ledger call for the source inputs in `values`. -/
def Accepted (sourceEntry : Entrypoint) (program : Program) (hash : Hash) (values : EvalEnv)
    (slots : List (Cell Scalar)) (claims : List Claim) (nextSlots : List (Cell Scalar)) : Prop :=
  ∃ assignment, CanonicalInputs sourceEntry.circuit values assignment ∧
    AcceptedBy program hash assignment slots claims nextSlots

variable {hash : Hash} {inputs : Assignment}

private theorem implied_holds {known : List Condition} {condition : Condition}
    (accepted : implied known condition = _root_.Bool.true)
    (hold : ∀ condition ∈ known, condition.Holds hash inputs) : condition.Holds hash inputs := by
  obtain ⟨other, inside, matched⟩ := List.any_eq_true.mp accepted
  rcases Bool.or_eq_true_iff.mp matched with same | weaker
  · exact beq_iff_eq.mp same ▸ hold other inside
  · split at weaker <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at weaker
    exact weaker.1 ▸ Nat.le_trans (hold _ inside) weaker.2

private theorem ok_of_isOk {ε : Type} {result : Except ε Unit}
    (accepted : result.isOk = _root_.Bool.true) : result = .ok () := by
  cases result <;> simp_all [Except.isOk, Except.toBool]

private theorem number_eq {ty : Ty} (first : ScalarType ty) (value : ty.Denote)
    (carried : List Scalar) (known : words ty value = some carried) :
    carried = [scalar (ScalarNormalization.number first value)] := by
  cases first <;> simp only [words, Option.ite_none_right_eq_some, reduceCtorEq] at known
  all_goals exact (Option.some.inj known.2).symm

/-- A canonical input carries its source value into the relation. -/
private theorem input_carries {circuit : Circuit} {values : EvalEnv}
    (scalars : circuit.inputs.all scalarInput = _root_.Bool.true)
    (admitted : CanonicalInputs circuit values inputs) {input : Input}
    (member : input ∈ circuit.inputs) :
    ∃ value : input.ty.Denote, values.lookup input.name = some (Value.pack input.ty value) ∧
      Carries hash inputs input.ty value [.input ("%input_" ++ input.name)] := by
  obtain ⟨value, present, canonical⟩ := admitted.complete input member
  have bound := admitted.binding input member value present canonical
  refine ⟨value, present, ?_⟩
  obtain ⟨carried, known⟩ : ∃ carried, words input.ty value = some carried := by
    have scalar := List.all_eq_true.mp scalars input member
    clear bound present
    obtain ⟨name, ty, visibility, span⟩ := input
    cases ty <;> simp only [scalarInput, Bool.false_eq_true] at scalar
    · exact ⟨_, by simp only [words]; exact ite_eq_left canonical.1⟩
    · exact ⟨_, by
        simp only [words]
        exact ite_eq_left ⟨canonical.2.1, canonical.2.2, canonical.1⟩⟩
  have same := (number_eq _ value carried known).trans (congrArg (fun word => [word]) bound.symm)
  rw [Carries, known, same]
  rfl

private theorem inputs_match {circuit : Circuit} {values : EvalEnv}
    (scalars : circuit.inputs.all scalarInput = _root_.Bool.true)
    (admitted : CanonicalInputs circuit values inputs) :
    Matches hash inputs values (inputEnvironment circuit) := by
  intro name ty terms found
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  have inside : (name, ty, terms) ∈ inputEnvironment circuit := by rw [same]; simp
  obtain ⟨input, member, shape⟩ := List.mem_map.mp inside
  cases shape
  exact input_carries scalars admitted member

/-- The values which the initial slots give to the inputs bound by reads. -/
private def readValues (slots : List (Cell Scalar)) (acts : List Act) : List (String × Scalar) :=
  acts.flatMap fun
    | .read slot _ names => names.zip ((slots[slot]?.map (·.values)).getD [])
    | _ => []

private def readInputs (slots : List (Cell Scalar)) (acts : List Act) (inputs : Assignment) :
    Assignment :=
  fun name => ((readValues slots acts).lookup name).getD (inputs name)

private theorem readValues_names (slots : List (Cell Scalar)) (acts : List Act) :
    ((readValues slots acts).map Prod.fst).Sublist (readNames acts) := by
  induction acts with
  | nil => exact .slnil
  | cons act rest ih =>
    simp only [readValues, readNames, List.flatMap_cons, List.map_append] at ih ⊢
    refine List.Sublist.append ?_ ih
    cases act with
    | read slot ty names =>
      simp only
      generalize (slots[slot]?.map (·.values)).getD [] = found
      induction names generalizing found with
      | nil => simp
      | cons name names ih' =>
        cases found with
        | nil => simp
        | cons value found => simpa using ih' found
    | _ => simp

private theorem lookup_distinct {α : Type} {entries : List (String × α)} {name : String} {value : α}
    (distinct : (entries.map Prod.fst).Nodup) (inside : (name, value) ∈ entries) :
    entries.lookup name = some value := by
  induction entries with
  | nil => cases inside
  | cons entry rest ih =>
    obtain ⟨key, found⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at distinct
    rw [List.lookup_cons]
    cases inside with
    | head => simp
    | tail _ inside =>
      have different : name ≠ key := by
        rintro rfl
        exact distinct.1 (List.mem_map.mpr ⟨_, inside, rfl⟩)
      simpa [beq_eq_false_iff_ne.mpr different] using ih distinct.2 inside

private theorem map_of_zip {names : List String} {values : List Scalar}
    (length : values.length = names.length)
    (agree : ∀ pair ∈ names.zip values, inputs pair.1 = pair.2) : names.map inputs = values := by
  induction names generalizing values with
  | nil => exact (List.length_eq_zero_iff.mp length).symm
  | cons name rest ih =>
    cases values with
    | nil => simp at length
    | cons value others =>
      have head := agree (name, value) (by simp)
      have tail := ih (by simpa using length) fun pair inside => agree pair (by simp [inside])
      rw [List.map_cons, head, tail]

private theorem readInputs_reads {declarations : List StateDecl} {effects : List Effect}
    {env : Environment} {acts : List Act} {conditions : List Condition} {state : LedgerState}
    {slots : List (Cell Scalar)}
    (translated : translate declarations effects env = some (acts, conditions))
    (encoded : encodeState declarations state = some slots) (distinct : (readNames acts).Nodup) :
    Reads (readInputs slots acts inputs) acts slots := by
  intro slot ty names inside
  obtain ⟨name, destination, found, rfl⟩ := translate_read translated inside
  obtain ⟨_, carried, _, held, length⟩ := read_slot (destination := destination) encoded found
  rw [held]
  refine congrArg (fun values => some (Cell.mk (atoms ty) values)) (map_of_zip length ?_).symm
  rintro ⟨wire, value⟩ pair
  have entry : (wire, value) ∈ readValues slots acts :=
    List.mem_flatMap.mpr ⟨_, inside, by simpa [held] using pair⟩
  have unique : ((readValues slots acts).map Prod.fst).Nodup :=
    distinct.sublist (readValues_names slots acts)
  simp [readInputs, lookup_distinct unique entry]

private theorem readInputs_other (slots : List (Cell Scalar)) {acts : List Act} {name : String}
    (absent : name ∉ readNames acts) : readInputs slots acts inputs name = inputs name := by
  have missing : (readValues slots acts).lookup name = none := by
    rw [List.lookup_eq_none_iff]
    intro entry inside
    refine bne_iff_ne.mpr ?_
    rintro rfl
    exact absent ((readValues_names slots acts).subset (List.mem_map.mpr ⟨entry, inside, rfl⟩))
  simp [readInputs, missing]

/-- Canonical inputs depend only on the wires of the declared inputs. -/
private theorem canonical_frame {circuit : Circuit} {values : EvalEnv} {other : Assignment}
    (admitted : CanonicalInputs circuit values inputs)
    (same : ∀ input ∈ circuit.inputs,
      other ("%input_" ++ input.name) = inputs ("%input_" ++ input.name)) :
    CanonicalInputs circuit values other :=
  ⟨admitted.unique, admitted.declared, admitted.complete,
    fun input member value present canonical =>
      (same input member).trans (admitted.binding input member value present canonical)⟩

private theorem types_hold {circuit : Circuit} {values : EvalEnv} {declarations : List StateDecl}
    {acts : List Act} {conditions : List Condition} {state : LedgerState}
    {slots : List (Cell Scalar)} {effects : List Effect} {env : Environment}
    (scalars : circuit.inputs.all scalarInput = _root_.Bool.true)
    (admitted : CanonicalInputs circuit values inputs)
    (translated : translate declarations effects env = some (acts, conditions))
    (encoded : encodeState declarations state = some slots) (reads : Reads inputs acts slots) :
    ∀ condition ∈ typeConditions circuit acts, condition.Holds hash inputs := by
  refine List.forall_mem_append.mpr ⟨?_, ?_⟩
  · intro condition inside
    obtain ⟨input, member, inside⟩ := List.mem_flatMap.mp inside
    obtain ⟨_, _, carries⟩ := input_carries scalars admitted member
    exact typed_holds carries condition inside
  · intro condition inside
    obtain ⟨act, member, inside⟩ := List.mem_flatMap.mp inside
    cases act <;> try (cases inside; done)
    next slot ty names =>
      obtain ⟨name, destination, found, rfl⟩ := translate_read translated member
      obtain ⟨value, carried, known, held, _⟩ :=
        read_slot (destination := destination) encoded found
      have same : carried = (wires ty destination).map inputs := by
        simpa using held.symm.trans (reads slot ty _ member)
      refine typed_holds (value := value) ?_ condition inside
      simpa [Carries, known, Function.comp_def, Term.value] using same

/-- The premises which `sourceChecks` decides. -/
private structure SourceFacts (declarations : List StateDecl) (sourceEntry : Entrypoint) :
    Prop where
  disclosed : ∃ report, Disclosure.entrypoint sourceEntry = .ok report
  unguarded : sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true
  constraints : sourceEntry.circuit.constraints = []
  outputs : sourceEntry.circuit.outputs = []
  scalars : sourceEntry.circuit.inputs.all scalarInput = _root_.Bool.true
  valid : ∀ ctx : EvalContext, ctx.modulus = Field.modulus →
    sourceEntry.circuit.validate (evaluationCapabilities ctx) = .ok ()
  distinct : (declarations.map (·.name)).Nodup
  covered : declarations.all coveredCell = _root_.Bool.true
  few : sourceEntry.effects.length < Field.modulus

private theorem sourceChecks_sound {declarations : List StateDecl} {sourceEntry : Entrypoint}
    (accepted : sourceChecks declarations sourceEntry = _root_.Bool.true) :
    SourceFacts declarations sourceEntry := by
  simp only [sourceChecks, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨disclosed, unguarded⟩, constraints⟩, outputs⟩, _⟩, _⟩, scalars⟩, valid⟩,
    distinct⟩, covered⟩, few⟩ := accepted
  refine ⟨?_, unguarded, constraints, outputs, scalars, ?_, distinct, covered, few⟩
  · cases found : Disclosure.entrypoint sourceEntry with
    | error => simp [found, Except.isOk, Except.toBool] at disclosed
    | ok report => exact ⟨report, rfl⟩
  · intro ctx modulus
    rw [capabilities_eq modulus]
    exact ok_of_isOk valid

/-- A checked contract has a state with slots, so no statement below is empty
for want of an initial state. -/
theorem sourceChecks_state {declarations : List StateDecl} {sourceEntry : Entrypoint}
    (accepted : sourceChecks declarations sourceEntry = _root_.Bool.true) :
    ∃ state slots, encodeState declarations state = some slots := by
  have facts := sourceChecks_sound accepted
  let cells := declarations.map fun declaration => (declaration.name, match declaration.kind with
    | .cell (.uint maximum) => Value.uint maximum 0
    | .cell (.bytes _) => .bytes 32 (List.replicate 32 0)
    | _ => .native 0)
  have distinct : (cells.map Prod.fst).Nodup := by
    simpa [cells, Function.comp_def] using facts.distinct
  have each : ∀ declaration ∈ declarations,
      (encodeDeclaration {cells} declaration).isSome = _root_.Bool.true := by
    intro declaration inside
    have present := lookup_distinct distinct (List.mem_map_of_mem inside)
    have covered := List.all_eq_true.mp facts.covered declaration inside
    simp only [coveredCell] at covered
    unfold encodeDeclaration
    simp only [present]
    split at covered <;> try contradiction
    all_goals
      rename_i kind
      simp only [kind]
    · rfl
    · rfl
    · simp [Value.as, words, of_decide_eq_true covered, Field.modulus]
  refine ⟨{cells}, ?_⟩
  clear distinct facts accepted
  generalize ({cells} : LedgerState) = state at each
  induction declarations with
  | nil => exact ⟨[], rfl⟩
  | cons declaration rest ih =>
    obtain ⟨slot, encoded⟩ := Option.isSome_iff_exists.mp (each declaration (by simp))
    obtain ⟨slots, others⟩ := ih fun other inside => each other (by simp [inside])
    exact ⟨slot :: slots, by simp only [encodeState, encoded, others]⟩

/-- With canonical inputs, only the effects decide whether a covered caller runs. -/
private theorem run_eq {declarations : List StateDecl} {sourceEntry : Entrypoint}
    (facts : SourceFacts declarations sourceEntry) {ctx : EvalContext}
    (modulus : ctx.modulus = Field.modulus) {values : EvalEnv}
    (admitted : CanonicalInputs sourceEntry.circuit values inputs) (state : LedgerState) :
    run ctx sourceEntry values state = runCalls ctx sourceEntry.effects values state := by
  obtain ⟨report, disclosed⟩ := facts.disclosed
  have circuit : sourceEntry.circuit.run ctx values = .ok [] :=
    ScalarNormalization.circuit_run_preflight ctx modulus _ values [] inputs admitted
      (facts.valid ctx modulus) (by rw [facts.constraints]; rfl) (by rw [facts.outputs]; rfl)
  simp only [run, disclosed, facts.unguarded, ite_true, circuit, List.nil_append]

private theorem evaluated_groups (operations : List (Op Term)) :
    (operations.map (Op.fields .const)).map (List.map (·.value hash inputs)) =
      (operations.map (Op.map (·.value hash inputs))).map CallMachine.group := by
  simp only [List.map_map]
  refine List.map_congr_left fun op _ => ?_
  exact Op.fields_map .const id (·.value hash inputs) (fun _ => by simp [Term.value]) op

private theorem evaluated_fit {operations : List (Op Term)}
    (fits : ∀ op ∈ operations, op.fits = _root_.Bool.true) :
    ∀ op ∈ operations.map (Op.map (·.value hash inputs)), op.fits = _root_.Bool.true := by
  intro op inside
  obtain ⟨source, member, rfl⟩ := List.mem_map.mp inside
  exact (Op.fits_map _ source).trans (fits source member)

/-- Decided facts about the relation, by name. -/
private structure RelationFacts (circuit : Circuit) (acts : List Act)
    (conditions : List Condition) (after : RelationExecution.Outcome) : Prop where
  order : readable acts = _root_.Bool.true
  narrow : acts.all Act.narrow = _root_.Bool.true
  fits : ∀ op ∈ acts.flatMap Act.ops, op.fits = _root_.Bool.true
  published : after.groups = (acts.flatMap Act.ops).map (Op.fields .const)
  silent : after.returns = []
  needed : ∀ condition ∈ after.conditions,
    implied (conditions ++ typeConditions circuit acts) condition = _root_.Bool.true
  enforced : ∀ condition ∈ conditions,
    implied (after.conditions ++ typeConditions circuit acts) condition = _root_.Bool.true
  distinct : (readNames acts).Nodup
  unique : uniqueNames (circuit.inputs.map (·.name)) = _root_.Bool.true
  ranges : ∀ input ∈ circuit.inputs,
    ∀ condition ∈ typed input.ty [.input ("%input_" ++ input.name)],
      implied after.conditions condition = _root_.Bool.true
  separate : ∀ input ∈ circuit.inputs, "%input_" ++ input.name ∉ readNames acts
  wired : ∀ input ∈ circuit.inputs, after.bindings.lookup ("%input_" ++ input.name) =
    some (.input ("%input_" ++ input.name))

private theorem relationChecks_sound {circuit : Circuit} {acts : List Act}
    {conditions : List Condition} {after : RelationExecution.Outcome}
    (accepted : relationChecks circuit acts conditions after = _root_.Bool.true) :
    RelationFacts circuit acts conditions after := by
  simp only [relationChecks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.isEmpty_iff] at accepted
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨order, narrow⟩, fits⟩, published⟩, silent⟩, needed⟩, enforced⟩, distinct⟩,
    unique⟩, wires⟩ := accepted
  exact ⟨order, List.all_eq_true.mpr narrow, fits, published, silent, needed, enforced, distinct,
    unique, fun input member => (wires input member).1.1,
    fun input member => (wires input member).1.2,
    fun input member => (wires input member).2⟩

/-- A checked program with its translation and its execution. -/
private theorem check_sound {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {program : Program} (accepted : check declarations sourceEntry program = _root_.Bool.true) :
    SourceFacts declarations sourceEntry ∧ ∃ acts conditions after,
      translate declarations sourceEntry.effects (inputEnvironment sourceEntry.circuit) =
        some (acts, conditions) ∧
      execute program.instructions [] [] = some after ∧
      RelationFacts sourceEntry.circuit acts conditions after := by
  obtain ⟨header, relation⟩ := Bool.and_eq_true_iff.mp accepted
  simp only [Bool.and_eq_true] at header
  refine ⟨sourceChecks_sound header.1.1, ?_⟩
  split at relation <;> try contradiction
  next acts conditions after translated executed =>
    exact ⟨acts, conditions, after, translated, executed, relationChecks_sound relation⟩

/-- A checked relation returns nothing, whatever satisfies it, and requests the
communication commitment. -/
theorem check_silent {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {program : Program} (accepted : check declarations sourceEntry program = _root_.Bool.true) :
    program.outputArity = 0 ∧ program.communicationsCommitment = _root_.Bool.true ∧
      ∀ {assignment : Assignment} {streams : InputStreams} {groups : List (List Scalar)},
        CircuitSatisfies hash program streams assignment groups →
          program.returns assignment = [] := by
  obtain ⟨_, acts, conditions, after, _, executed, relation⟩ := check_sound accepted
  have header := (Bool.and_eq_true_iff.mp accepted).1
  simp only [Bool.and_eq_true, beq_iff_eq] at header
  refine ⟨header.1.2, header.2, fun satisfies => ?_⟩
  rw [(satisfied executed satisfies).2.2, relation.silent, List.map_nil]

private theorem no_claims : ∀ position (entry : Cell Scalar),
    ([] : List (Cell Scalar))[position]? = some entry →
      entry.values.head? = some (scalar position) := by simp

/-- A satisfying assignment that carries the source inputs is a source run. Its
operations end in the slots of the successor and record the source claims. -/
theorem satisfied_run {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {program : Program} (accepted : check declarations sourceEntry program = _root_.Bool.true)
    {ctx : EvalContext} (agreement : Agreement ctx hash)
    {values : EvalEnv} {assignment : Assignment}
    (admitted : CanonicalInputs sourceEntry.circuit values assignment)
    {state : LedgerState} {slots nextSlots entries : List (Cell Scalar)}
    (encoded : encodeState declarations state = some slots) {streams : InputStreams}
    {publicGroups : List (List Scalar)} {operations : List (Op Scalar)}
    (satisfies : CircuitSatisfies hash program streams assignment publicGroups)
    (published : publicGroups.flatten = (operations.map CallMachine.group).flatten)
    (fit : operations.all Op.fits = _root_.Bool.true)
    (ran : CallMachine.run operations (stack slots []) = some (stack nextSlots entries)) :
    ∃ claims next, run ctx sourceEntry values state = .ok (claims, next) ∧
      encodeClaims 0 claims = some entries ∧ encodeState declarations next = some nextSlots := by
  obtain ⟨facts, acts, conditions, after, translated, executed, relation⟩ := check_sound accepted
  obtain ⟨hold, groups, _⟩ := satisfied executed satisfies
  rw [relation.published, evaluated_groups] at groups
  subst groups
  obtain rfl := flat_inj (evaluated_fit relation.fits) (List.all_eq_true.mp fit) published
  rw [acts_run relation.narrow, Option.map_eq_some_iff] at ran
  obtain ⟨⟨finalSlots, finalClaims⟩, ran, same⟩ := ran
  simp only [stack, List.cons.injEq, Node.state.injEq, Node.effects.injEq, and_true] at same
  obtain ⟨rfl, rfl⟩ := same
  have reads := reads_of_run relation.order ran
  have types := types_hold (hash := hash) facts.scalars admitted translated encoded reads
  have agrees := effects_agree agreement facts.distinct translated
    (inputs_match facts.scalars admitted) encoded relation.order reads no_claims
    (by simpa using facts.few)
  rw [run_eq facts agreement.modulus admitted]
  cases result : runCalls ctx sourceEntry.effects values state with
  | error message =>
    rw [result] at agrees
    exact (agrees fun condition inside => implied_holds (relation.enforced condition inside)
      (List.forall_mem_append.mpr ⟨hold, types⟩)).elim
  | ok found =>
    obtain ⟨claims, next⟩ := found
    rw [result] at agrees
    obtain ⟨_, reached, others, nextEncoded, recorded, reachedRun⟩ := agrees
    rw [ran] at reachedRun
    simp only [List.nil_append, Option.some.injEq, Prod.mk.injEq] at reachedRun
    obtain ⟨rfl, rfl⟩ := reachedRun
    exact ⟨claims, next, rfl, recorded, nextEncoded⟩

/-- The relation of a checked caller accepts a call with given claims exactly
when the source runs with those claims to a state with those slots.

`accepted` is the result of the executable check. `agreement` says that the
source hashes as the relation does, `admittedInputs` that some assignment
carries the source inputs within their types, and `encoded` that `slots` holds
the source state. -/
theorem accepted_iff {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {program : Program} (accepted : check declarations sourceEntry program = _root_.Bool.true)
    {ctx : EvalContext} (agreement : Agreement ctx hash)
    {values : EvalEnv} (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    {state : LedgerState} {slots : List (Cell Scalar)}
    (encoded : encodeState declarations state = some slots) (claims : List Claim)
    (nextSlots : List (Cell Scalar)) :
    Accepted sourceEntry program hash values slots claims nextSlots ↔
      ∃ next, run ctx sourceEntry values state = .ok (claims, next) ∧
        encodeState declarations next = some nextSlots := by
  constructor
  · rintro ⟨assignment, admitted, streams, groups, operations, entries, satisfies, published, fit,
      recorded, ran⟩
    obtain ⟨found, next, source, others, nextEncoded⟩ :=
      satisfied_run accepted agreement admitted encoded satisfies published fit ran
    exact ⟨next, encodeClaims_inj others recorded ▸ source, nextEncoded⟩
  · rintro ⟨next, ran, nextEncoded⟩
    obtain ⟨facts, acts, conditions, after, translated, executed, relation⟩ :=
      check_sound accepted
    have admitted : CanonicalInputs sourceEntry.circuit values (readInputs slots acts inputs) :=
      canonical_frame admittedInputs fun input member =>
        readInputs_other slots (relation.separate input member)
    have reads : Reads (readInputs slots acts inputs) acts slots :=
      readInputs_reads translated encoded relation.distinct
    have types := types_hold (hash := hash) facts.scalars admitted translated encoded reads
    have agrees := effects_agree agreement facts.distinct translated
      (inputs_match facts.scalars admitted) encoded relation.order reads no_claims
      (by simpa using facts.few)
    rw [run_eq facts agreement.modulus admittedInputs] at ran
    rw [ran] at agrees
    obtain ⟨conditionsHold, reached, entries, reachedEncoded, recorded, acted⟩ := agrees
    cases Option.some.inj (reachedEncoded.symm.trans nextEncoded)
    obtain ⟨witness, streams, kept, satisfies, _⟩ := satisfiable executed
      fun condition inside => implied_holds (relation.needed condition inside)
        (List.forall_mem_append.mpr ⟨conditionsHold, types⟩)
    rw [relation.published, evaluated_groups] at satisfies
    refine ⟨witness,
      canonical_frame admitted fun input member => kept _ (relation.wired input member),
      streams, _, _, entries, satisfies, rfl,
      List.all_eq_true.mpr (evaluated_fit relation.fits), recorded, ?_⟩
    rw [acts_run relation.narrow, acted]
    rfl

/-- The relation itself keeps its private inputs within their source types, so
a prover cannot leave the premise of `accepted_iff`. -/
theorem assigned_canonical {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {program : Program} (accepted : check declarations sourceEntry program = _root_.Bool.true)
    {assignment : Assignment} {streams : InputStreams} {groups : List (List Scalar)}
    (satisfies : CircuitSatisfies hash program streams assignment groups) :
    CanonicalInputs sourceEntry.circuit (assignedInputs sourceEntry.circuit assignment)
      assignment := by
  obtain ⟨facts, acts, conditions, after, _, executed, relation⟩ := check_sound accepted
  obtain ⟨hold, _, _⟩ := satisfied executed satisfies
  refine ShippedApplicability.assigned_canonical (Bool.and_eq_true_iff.mpr
    ⟨relation.unique, List.all_eq_true.mpr fun input member => ?_⟩) fun input member => ?_
  all_goals
    have scalar := List.all_eq_true.mp facts.scalars input member
    have range := relation.ranges input member
    obtain ⟨name, ty, visibility, span⟩ := input
    cases ty <;> simp only [scalarInput, Bool.false_eq_true, decide_eq_true_eq] at scalar
  · rfl
  · simp [GenericStateEncoding.scalarType?, scalar]
  · exact Nat.le_sub_one_of_lt (Fin.isLt _)
  · exact implied_holds (range _ (.head _)) hold

/-- Every satisfying assignment is a source run of the inputs it carries,
whatever the prover chose. Only the initial slots and the hash are assumed. -/
theorem assigned_run {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {program : Program} (accepted : check declarations sourceEntry program = _root_.Bool.true)
    {ctx : EvalContext} (agreement : Agreement ctx hash)
    {assignment : Assignment} {state : LedgerState} {slots nextSlots entries : List (Cell Scalar)}
    (encoded : encodeState declarations state = some slots) {streams : InputStreams}
    {publicGroups : List (List Scalar)} {operations : List (Op Scalar)}
    (satisfies : CircuitSatisfies hash program streams assignment publicGroups)
    (published : publicGroups.flatten = (operations.map CallMachine.group).flatten)
    (fit : operations.all Op.fits = _root_.Bool.true)
    (ran : CallMachine.run operations (stack slots []) = some (stack nextSlots entries)) :
    ∃ claims next,
      run ctx sourceEntry (assignedInputs sourceEntry.circuit assignment) state =
        .ok (claims, next) ∧
      encodeClaims 0 claims = some entries ∧ encodeState declarations next = some nextSlots :=
  satisfied_run accepted agreement (assigned_canonical accepted satisfies) encoded
    satisfies published fit ran

/-- A checked relation cannot be proved for other claims or another successor
than the source produces from the same inputs and state. -/
theorem accepted_unique {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {program : Program} (accepted : check declarations sourceEntry program = _root_.Bool.true)
    {ctx : EvalContext} (agreement : Agreement ctx hash)
    {values : EvalEnv} (admittedInputs : CanonicalInputs sourceEntry.circuit values inputs)
    {state : LedgerState} {slots : List (Cell Scalar)}
    (encoded : encodeState declarations state = some slots) {claims claims' : List Claim}
    {nextSlots nextSlots' : List (Cell Scalar)}
    (first : Accepted sourceEntry program hash values slots claims nextSlots)
    (second : Accepted sourceEntry program hash values slots claims' nextSlots') :
    claims = claims' ∧ nextSlots = nextSlots' := by
  have iff := accepted_iff accepted agreement admittedInputs encoded
  obtain ⟨next, ran, nextEncoded⟩ := (iff _ _).mp first
  obtain ⟨next', ran', nextEncoded'⟩ := (iff _ _).mp second
  cases ran.symm.trans ran'
  exact ⟨rfl, Option.some.inj (nextEncoded.symm.trans nextEncoded')⟩

/-- Check the relation file of a caller. -/
def checkBytes (declarations : List StateDecl) (sourceEntry : Entrypoint)
    (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match ScalarCellZkirByteBinding.decodeScalarCallBytes bytes with
  | .ok call => call.arguments.isEmpty && check declarations sourceEntry call.body
  | .error _ => false

/-- Bytes which pass the check decode to a relation that accepts a call with
given claims exactly when the source runs with them. Running `checkBytes`
trusts compiled Lean evaluation. The theorem does not. -/
theorem checked_bytes_accepted_iff {declarations : List StateDecl} {sourceEntry : Entrypoint}
    {bytes : ArtifactBytes.Bytes}
    (accepted : checkBytes declarations sourceEntry bytes = _root_.Bool.true) :
    ∃ call, ScalarCellZkirByteBinding.decodeScalarCallBytes bytes = .ok call ∧
      ∀ (ctx : EvalContext) (hash : Hash), Agreement ctx hash →
        ∀ (values : EvalEnv) (inputs : Assignment) (state : LedgerState)
          (slots nextSlots : List (Cell Scalar)) (claims : List Claim),
          CanonicalInputs sourceEntry.circuit values inputs →
          encodeState declarations state = some slots →
          (Accepted sourceEntry call.body hash values slots claims nextSlots ↔
            ∃ next, run ctx sourceEntry values state = .ok (claims, next) ∧
              encodeState declarations next = some nextSlots) := by
  unfold checkBytes at accepted
  split at accepted <;> try contradiction
  next call decoded =>
    exact ⟨call, decoded, fun _ _ agreement _ _ _ _ nextSlots claims admittedInputs
      encoded => accepted_iff (Bool.and_eq_true_iff.mp accepted).2 agreement
        admittedInputs encoded claims nextSlots⟩

end Noctium.Verification.CallCertificate
