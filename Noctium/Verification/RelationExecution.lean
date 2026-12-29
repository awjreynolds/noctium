import Noctium.Verification.NativeRelation

/-! Execute a decoded relation on symbolic inputs. The result lists the
conditions on the inputs and the public groups as terms over them. The two
main theorems say that it describes the satisfying assignments exactly, for
every relation the executor accepts. No fact about the compiler is used. -/

namespace Noctium.Verification.RelationExecution

open NativeRelation

/-- A field value over the relation's inputs. `nil` and `cons` only build the
argument list of `hash`, so that equality of terms stays decidable. -/
inductive Term where
  | const (value : Scalar)
  | input (name : String)
  | add (left right : Term)
  | mul (left right : Term)
  | neg (value : Term)
  | less (left right : Term)
  | same (left right : Term)
  | not (value : Term)
  | select (condition yes no : Term)
  | hash (arguments : Term)
  | nil
  | cons (head tail : Term)
  deriving Repr, DecidableEq

mutual
def Term.value (hash : Hash) (inputs : Assignment) : Term → Scalar
  | .const value => value
  | .input name => inputs name
  | .add left right => scalar ((left.value hash inputs).val + (right.value hash inputs).val)
  | .mul left right => scalar ((left.value hash inputs).val * (right.value hash inputs).val)
  | .neg value => scalar (Field.modulus - (value.value hash inputs).val)
  | .less left right =>
    bit (decide ((left.value hash inputs).val < (right.value hash inputs).val))
  | .same left right => bit (decide (left.value hash inputs = right.value hash inputs))
  | .not value => if value.value hash inputs = zero then one else zero
  | .select condition yes no =>
    if condition.value hash inputs = one then yes.value hash inputs else no.value hash inputs
  | .hash arguments => hash (arguments.values hash inputs)
  | .nil | .cons _ _ => zero

def Term.values (hash : Hash) (inputs : Assignment) : Term → List Scalar
  | .cons head tail => head.value hash inputs :: tail.values hash inputs
  | _ => []
end

def Term.list : List Term → Term
  | [] => .nil
  | head :: tail => .cons head (Term.list tail)

@[simp] theorem Term.values_list (hash : Hash) (inputs : Assignment) (terms : List Term) :
    (Term.list terms).values hash inputs = terms.map (·.value hash inputs) := by
  induction terms with
  | nil => rfl
  | cons head tail ih => simp [Term.list, Term.values, ih]

/-- Constant operands fold, so a packed literal becomes one constant. -/
def Term.plus : Term → Term → Term
  | .const left, .const right => .const (scalar (left.val + right.val))
  | left, right => .add left right

def Term.times : Term → Term → Term
  | .const left, .const right => .const (scalar (left.val * right.val))
  | left, right => .mul left right

@[simp] theorem Term.value_plus (hash : Hash) (inputs : Assignment) (left right : Term) :
    (left.plus right).value hash inputs =
      scalar ((left.value hash inputs).val + (right.value hash inputs).val) := by
  unfold Term.plus
  split <;> simp only [Term.value]

@[simp] theorem Term.value_times (hash : Hash) (inputs : Assignment) (left right : Term) :
    (left.times right).value hash inputs =
      scalar ((left.value hash inputs).val * (right.value hash inputs).val) := by
  unfold Term.times
  split <;> simp only [Term.value]

inductive Condition where
  | atMost (term : Term) (maximum : Nat)
  | boolean (term : Term)
  | nonzero (term : Term)
  | equal (left right : Term)
  deriving Repr, DecidableEq

def Condition.Holds (hash : Hash) (inputs : Assignment) : Condition → Prop
  | .atMost term maximum => (term.value hash inputs).val ≤ maximum
  | .boolean term => term.value hash inputs = zero ∨ term.value hash inputs = one
  | .nonzero term => term.value hash inputs ≠ zero
  | .equal left right => left.value hash inputs = right.value hash inputs

abbrev Bindings := List (String × Term)

def resolve (bindings : Bindings) : Operand → Option Term
  | .immediate value => some (.const value)
  | .reference name => bindings.lookup name

/-- A native comparison is specified only for operands which fit its width. -/
def bounded (known : List Condition) (width : Nat) : Term → Bool
  | .const value => decide (value.val < 2 ^ width)
  | term => known.any fun
    | .atMost found maximum => found == term && decide (maximum < 2 ^ width)
    | _ => false

/-- What one instruction adds. At most one wire is bound. -/
structure Step where
  binding : Option (String × Term) := none
  conditions : List Condition := []

/-- An assertion about a comparison with a constant is an ordinary bound. -/
def asserted : Term → Option Condition
  | .less left (.const limit) =>
    if 0 < limit.val then some (.atMost left (limit.val - 1)) else none
  | term => some (.nonzero term)

def step (bindings : Bindings) (known : List Condition) : Instruction → Option Step
  | .input _ name => some {binding := some (name, .input name)}
  | .boolean value => do some {conditions := [.boolean (← resolve bindings value)]}
  | .bits value width => do
    some {conditions := [.atMost (← resolve bindings value) (2 ^ width - 1)]}
  | .lessThan left right width name => do
    let left ← resolve bindings left
    let right ← resolve bindings right
    if bounded known width left && bounded known width right then
      some {binding := some (name, .less left right)}
    else none
  | .add left right name => do
    some {binding := some (name, (← resolve bindings left).plus (← resolve bindings right))}
  | .mul left right name => do
    some {binding := some (name, (← resolve bindings left).times (← resolve bindings right))}
  | .neg value name => do some {binding := some (name, .neg (← resolve bindings value))}
  | .equal left right => do
    some {conditions := [.equal (← resolve bindings left) (← resolve bindings right)]}
  | .testEq left right name => do
    some {binding := some (name, .same (← resolve bindings left) (← resolve bindings right))}
  | .not value name => do
    let value ← resolve bindings value
    some {binding := some (name, .not value), conditions := [.boolean value]}
  | .select condition yes no name => do
    let condition ← resolve bindings condition
    let yes ← resolve bindings yes
    let no ← resolve bindings no
    some {binding := some (name, .select condition yes no), conditions := [.boolean condition]}
  | .hash arguments name => do
    some {binding := some (name, .hash (.list (← arguments.mapM (resolve bindings))))}
  | .assert condition => do some {conditions := [← asserted (← resolve bindings condition)]}
  | .impact guard _ => if guard = .immediate one then some {} else none
  | .output _ => some {}

/-- The public group of an instruction, if it has one. -/
def group (bindings : Bindings) : Instruction → Option (List (List Term))
  | .impact _ values => do some [← values.mapM (resolve bindings)]
  | _ => some []

def returned (bindings : Bindings) : Instruction → Option (List Term)
  | .output values => values.mapM (resolve bindings)
  | _ => some []

structure Outcome where
  bindings : Bindings
  conditions : List Condition := []
  groups : List (List Term) := []
  returns : List Term := []

/-- Execute the instructions in order. A wire may be bound once only. -/
def execute : List Instruction → Bindings → List Condition → Option Outcome
  | [], bindings, _ => some {bindings}
  | instruction :: rest, bindings, known => do
    let found ← step bindings known instruction
    let groups ← group bindings instruction
    let returns ← returned bindings instruction
    if found.binding.all fun binding => (bindings.lookup binding.1).isNone then
      let after ← execute rest (found.binding.toList ++ bindings) (found.conditions ++ known)
      some ⟨after.bindings, found.conditions ++ after.conditions, groups ++ after.groups,
        returns ++ after.returns⟩
    else none

variable {hash : Hash} {witness inputs : Assignment}

/-- The witness gives every bound wire the value of its term on `inputs`. -/
def Reads (hash : Hash) (witness inputs : Assignment) (bindings : Bindings) : Prop :=
  ∀ name term, bindings.lookup name = some term → witness name = term.value hash inputs

theorem resolve_reads {bindings : Bindings} (reads : Reads hash witness inputs bindings)
    {operand : Operand} {term : Term} (found : resolve bindings operand = some term) :
    operand.read witness = term.value hash inputs := by
  cases operand with
  | immediate value => cases found; rfl
  | reference name => exact reads name term found

theorem resolveAll_reads {bindings : Bindings} (reads : Reads hash witness inputs bindings)
    {operands : List Operand} {terms : List Term}
    (found : operands.mapM (resolve bindings) = some terms) :
    operands.map (·.read witness) = terms.map (·.value hash inputs) := by
  induction operands generalizing terms with
  | nil => cases found; rfl
  | cons operand rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨head, first, tail, others, same⟩ := found
    cases same
    simp [resolve_reads reads first, ih others]

theorem bounded_holds {known : List Condition} {width : Nat} {term : Term}
    (holds : ∀ condition ∈ known, condition.Holds hash inputs)
    (accepted : bounded known width term = true) : (term.value hash inputs).val < 2 ^ width := by
  unfold bounded at accepted
  split at accepted
  · simpa [Term.value] using accepted
  · obtain ⟨condition, inside, matched⟩ := List.any_eq_true.mp accepted
    split at matched <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at matched
    obtain ⟨rfl, small⟩ := matched
    exact Nat.lt_of_le_of_lt (holds _ inside) small

theorem asserted_holds {term : Term} {condition : Condition}
    (found : asserted term = some condition) :
    condition.Holds hash inputs ↔ term.value hash inputs ≠ zero := by
  unfold asserted at found
  split at found
  · split at found <;> cases found
    next left limit positive =>
      simp only [Condition.Holds, Term.value]
      by_cases below : (left.value hash inputs).val < limit.val
      · simp [below, bit, zero_ne_one.symm]
        omega
      · simp [below, bit]
        omega
  · cases found
    rfl

/-- One instruction holds, and its input agrees, exactly when its conditions
hold and its wire has the value of its term. -/
theorem step_iff {bindings : Bindings} {known : List Condition} {instruction : Instruction}
    {found : Step} (accepted : step bindings known instruction = some found)
    (reads : Reads hash witness inputs bindings)
    (holds : ∀ condition ∈ known, condition.Holds hash inputs) :
    (instruction.Holds hash witness ∧
        ∀ visibility name, instruction = .input visibility name → witness name = inputs name) ↔
      (∀ condition ∈ found.conditions, condition.Holds hash inputs) ∧
        ∀ binding ∈ found.binding, witness binding.1 = binding.2.value hash inputs := by
  cases instruction <;>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Option.ite_none_right_eq_some, Bool.and_eq_true] at accepted
  case input visibility name =>
    cases accepted
    simp [Instruction.Holds, Term.value]
  case boolean value =>
    obtain ⟨term, resolved, rfl⟩ := accepted
    simp [Instruction.Holds, Condition.Holds, resolve_reads reads resolved]
  case bits value width =>
    obtain ⟨term, resolved, rfl⟩ := accepted
    have positive : 0 < 2 ^ width := Nat.pow_pos (by decide)
    simp only [Instruction.Holds, Condition.Holds, resolve_reads reads resolved]
    simp
    omega
  case lessThan left right width name =>
    obtain ⟨leftTerm, leftFound, rightTerm, rightFound, ⟨leftBound, rightBound⟩, rfl⟩ := accepted
    simp [Instruction.Holds, resolve_reads reads leftFound, resolve_reads reads rightFound,
      comparison_bounded (bounded_holds holds leftBound),
      comparison_bounded (bounded_holds holds rightBound), Term.value]
  case add left right name =>
    obtain ⟨leftTerm, leftFound, rightTerm, rightFound, rfl⟩ := accepted
    simp [Instruction.Holds, resolve_reads reads leftFound, resolve_reads reads rightFound]
  case mul left right name =>
    obtain ⟨leftTerm, leftFound, rightTerm, rightFound, rfl⟩ := accepted
    simp [Instruction.Holds, resolve_reads reads leftFound, resolve_reads reads rightFound]
  case neg value name =>
    obtain ⟨term, resolved, rfl⟩ := accepted
    simp [Instruction.Holds, resolve_reads reads resolved, Term.value]
  case equal left right =>
    obtain ⟨leftTerm, leftFound, rightTerm, rightFound, rfl⟩ := accepted
    simp [Instruction.Holds, Condition.Holds, resolve_reads reads leftFound,
      resolve_reads reads rightFound]
  case testEq left right name =>
    obtain ⟨leftTerm, leftFound, rightTerm, rightFound, rfl⟩ := accepted
    simp [Instruction.Holds, resolve_reads reads leftFound, resolve_reads reads rightFound,
      Term.value]
  case not value name =>
    obtain ⟨term, resolved, rfl⟩ := accepted
    simp [Instruction.Holds, Condition.Holds, resolve_reads reads resolved, Term.value]
  case select condition yes no name =>
    obtain ⟨term, resolved, yesTerm, yesFound, noTerm, noFound, rfl⟩ := accepted
    simp [Instruction.Holds, Condition.Holds, resolve_reads reads resolved,
      resolve_reads reads yesFound, resolve_reads reads noFound, Term.value]
  case hash arguments name =>
    obtain ⟨terms, resolved, rfl⟩ := accepted
    simp [Instruction.Holds, resolveAll_reads reads resolved, Term.value]
  case assert condition =>
    obtain ⟨term, resolved, assertion, checked, rfl⟩ := accepted
    simp [Instruction.Holds, resolve_reads reads resolved, asserted_holds checked]
  case impact guard values =>
    obtain ⟨active, rfl⟩ := accepted
    simp [Instruction.Holds, active, Operand.read]
  case output values =>
    cases accepted
    simp [Instruction.Holds]

theorem group_reads {bindings : Bindings} {known : List Condition} {instruction : Instruction}
    {found : Step} {groups : List (List Term)}
    (accepted : step bindings known instruction = some found)
    (grouped : group bindings instruction = some groups)
    (reads : Reads hash witness inputs bindings) (rest : Program) :
    ({rest with instructions := instruction :: rest.instructions} : Program).groups witness =
      groups.map (List.map (·.value hash inputs)) ++ rest.groups witness := by
  cases instruction with
  | impact guard values =>
    simp only [step, Option.ite_none_right_eq_some] at accepted
    simp only [group, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at grouped
    obtain ⟨terms, resolved, rfl⟩ := grouped
    have active : guard.read witness = one := by rw [accepted.1]; rfl
    simp [Program.groups, active, resolveAll_reads reads resolved]
  | _ => cases grouped; rfl

theorem returned_reads {bindings : Bindings} {instruction : Instruction} {returns : List Term}
    (found : returned bindings instruction = some returns)
    (reads : Reads hash witness inputs bindings) (rest : Program) :
    ({rest with instructions := instruction :: rest.instructions} : Program).returns witness =
      returns.map (·.value hash inputs) ++ rest.returns witness := by
  cases instruction with
  | output values => simp [Program.returns, resolveAll_reads reads found]
  | _ => cases found; rfl

private theorem reads_cons {bindings : Bindings} {binding : Option (String × Term)}
    (reads : Reads hash witness inputs bindings)
    (bound : ∀ item ∈ binding, witness item.1 = item.2.value hash inputs) :
    Reads hash witness inputs (binding.toList ++ bindings) := by
  cases binding with
  | none => exact reads
  | some item =>
    obtain ⟨wire, value⟩ := item
    intro name term found
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.lookup_cons] at found
    split at found
    next same =>
      cases found
      rw [beq_iff_eq.mp same]
      exact bound (wire, value) rfl
    next => exact reads name term found

theorem execute_keeps {instructions : List Instruction} {bindings : Bindings}
    {known : List Condition} {after : Outcome}
    (accepted : execute instructions bindings known = some after) {name : String} {term : Term}
    (found : bindings.lookup name = some term) : after.bindings.lookup name = some term := by
  induction instructions generalizing bindings known after with
  | nil => cases accepted; exact found
  | cons instruction rest ih =>
    simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at accepted
    obtain ⟨added, _, _, _, _, _, fresh, next, ran, rfl⟩ := accepted
    show next.bindings.lookup name = some term
    refine ih ran ?_
    cases binding : added.binding with
    | none => simpa using found
    | some item =>
      obtain ⟨wire, value⟩ := item
      have different : name ≠ wire := by
        rintro rfl
        simp [binding, found] at fresh
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different, found]

/-- The whole program holds, on agreeing inputs, exactly when the collected
conditions hold and every wire has the value of its term. -/
theorem execute_iff {instructions : List Instruction} {bindings : Bindings}
    {known : List Condition} {after : Outcome}
    (accepted : execute instructions bindings known = some after)
    (reads : Reads hash witness inputs bindings)
    (holds : ∀ condition ∈ known, condition.Holds hash inputs) :
    (∀ instruction ∈ instructions, instruction.Holds hash witness ∧
        ∀ visibility name, instruction = .input visibility name → witness name = inputs name) ↔
      (∀ condition ∈ after.conditions, condition.Holds hash inputs) ∧
        Reads hash witness inputs after.bindings := by
  induction instructions generalizing bindings known after with
  | nil => cases accepted; simpa using reads
  | cons instruction rest ih =>
    simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at accepted
    obtain ⟨added, stepped, _, _, _, _, fresh, next, ran, rfl⟩ := accepted
    have head := step_iff stepped reads holds
    rw [List.forall_mem_cons, head]
    constructor
    · rintro ⟨⟨conditions, bound⟩, tail⟩
      have extended : ∀ condition ∈ added.conditions ++ known, condition.Holds hash inputs :=
        List.forall_mem_append.mpr ⟨conditions, holds⟩
      obtain ⟨others, final⟩ := (ih ran (reads_cons reads bound) extended).mp tail
      exact ⟨List.forall_mem_append.mpr ⟨conditions, others⟩, final⟩
    · rintro ⟨conditions, final⟩
      obtain ⟨conditions, others⟩ := List.forall_mem_append.mp conditions
      have bound : ∀ item ∈ added.binding, witness item.1 = item.2.value hash inputs := by
        rintro ⟨wire, value⟩ inside
        refine final wire value (execute_keeps ran ?_)
        simp [Option.mem_def.mp inside]
      have extended : ∀ condition ∈ added.conditions ++ known, condition.Holds hash inputs :=
        List.forall_mem_append.mpr ⟨conditions, holds⟩
      exact ⟨⟨conditions, bound⟩, (ih ran (reads_cons reads bound) extended).mpr ⟨others, final⟩⟩

theorem execute_public {instructions : List Instruction} {bindings : Bindings}
    {known : List Condition} {after : Outcome} (arity : Nat) (commitment : Bool)
    (accepted : execute instructions bindings known = some after)
    (final : Reads hash witness inputs after.bindings) :
    (⟨instructions, arity, commitment⟩ : Program).groups witness =
        after.groups.map (List.map (·.value hash inputs)) ∧
      (⟨instructions, arity, commitment⟩ : Program).returns witness =
        after.returns.map (·.value hash inputs) := by
  induction instructions generalizing bindings known after with
  | nil => cases accepted; exact ⟨rfl, rfl⟩
  | cons instruction rest ih =>
    have whole := accepted
    simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at accepted
    obtain ⟨added, stepped, groups, grouped, returns, found, fresh, next, ran, rfl⟩ := accepted
    have reads : Reads hash witness inputs bindings := fun name term present =>
      final name term (execute_keeps whole present)
    obtain ⟨others, results⟩ := ih ran final
    rw [List.map_append, List.map_append, ← others, ← results]
    exact ⟨group_reads stepped grouped reads ⟨rest, arity, commitment⟩,
      returned_reads found reads ⟨rest, arity, commitment⟩⟩

/-- Every satisfying assignment meets the conditions, and publishes exactly
the groups and returns which the executor computed. -/
theorem satisfied {program : Program} {after : Outcome} {streams : InputStreams}
    {groups : List (List Scalar)}
    (accepted : execute program.instructions [] [] = some after)
    (satisfies : CircuitSatisfies hash program streams witness groups) :
    (∀ condition ∈ after.conditions, condition.Holds hash witness) ∧
      groups = after.groups.map (List.map (·.value hash witness)) ∧
      program.returns witness = after.returns.map (·.value hash witness) := by
  obtain ⟨conditions, final⟩ := (execute_iff (inputs := witness) accepted
    (fun _ _ found => nomatch found) (fun _ inside => nomatch inside)).mp
      fun instruction inside => ⟨satisfies.instructions instruction inside, fun _ _ _ => rfl⟩
  obtain ⟨published, returns⟩ := execute_public program.outputArity
    program.communicationsCommitment accepted final
  exact ⟨conditions, satisfies.groups.symm.trans published, returns⟩

/-- Inputs which meet the conditions extend to a satisfying assignment. The
extension keeps the value of every declared input. -/
theorem satisfiable {program : Program} {after : Outcome}
    (accepted : execute program.instructions [] [] = some after)
    (conditions : ∀ condition ∈ after.conditions, condition.Holds hash inputs) :
    ∃ witness streams,
      (∀ name, after.bindings.lookup name = some (.input name) → witness name = inputs name) ∧
      CircuitSatisfies hash program streams witness
        (after.groups.map (List.map (·.value hash inputs))) ∧
      program.returns witness = after.returns.map (·.value hash inputs) := by
  let witness : Assignment := fun name =>
    ((after.bindings.lookup name).map (·.value hash inputs)).getD (inputs name)
  have final : Reads hash witness inputs after.bindings := by
    intro name term found
    simp [witness, found]
  have holds := (execute_iff accepted (fun _ _ found => nomatch found)
    (fun _ inside => nomatch inside)).mpr ⟨conditions, final⟩
  obtain ⟨published, returns⟩ := execute_public program.outputArity
    program.communicationsCommitment accepted final
  exact ⟨witness, ⟨program.inputValues .«public» witness, program.inputValues .«private» witness⟩,
    fun name found => final name _ found,
    ⟨fun instruction inside => (holds instruction inside).1, rfl, rfl, published⟩, returns⟩

end Noctium.Verification.RelationExecution
