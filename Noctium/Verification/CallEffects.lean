import Noctium.Verification.CallExpression
import Noctium.Verification.CallMachine
import Noctium.Verification.SourceEffects

/-! Source effects of a caller as ledger operations. The covered effects are
cell reads, cell writes and contract-call claims. -/

namespace Noctium.Verification.CallEffects

open NativeRelation RelationExecution CallMachine CallExpression

def atoms : Ty → List Scalar
  | .bytes length => [bytesAtom length]
  | ty => match ty.storedWidth with
    | some width => [bytesAtom width]
    | none => [fieldAtom]

/-- The slot of one declared cell. A value outside its type has none. -/
def encodeDeclaration (state : LedgerState) (declaration : StateDecl) : Option (Cell Scalar) :=
  match declaration.kind with
  | .cell ty =>
    (state.cells.lookup declaration.name).bind fun raw =>
      (raw.as ty).bind fun value => (words ty value).map fun carried => ⟨atoms ty, carried⟩
  | _ => none

/-- The slots of a contract state, in declaration order. -/
def encodeState (declarations : List StateDecl) (state : LedgerState) :
    Option (List (Cell Scalar)) :=
  match declarations with
  | [] => some []
  | declaration :: rest =>
    match encodeDeclaration state declaration, encodeState rest state with
    | some slot, some slots => some (slot :: slots)
    | _, _ => none

/-- A contract call which the caller requires in the same intent. -/
structure Claim where
  target : List Nat
  selector : List Nat
  commitment : Nat
  deriving Repr, DecidableEq

def claimAtoms : List Scalar := [bytesAtom 32, bytesAtom 32, fieldAtom]

def Claim.encode (claim : Claim) : Option (Cell Scalar) :=
  match words (.bytes 32) claim.target, words (.bytes 32) claim.selector,
      words .native claim.commitment with
  | some target, some selector, some commitment =>
    some ⟨claimAtoms, target ++ selector ++ commitment⟩
  | _, _, _ => none

/-- The entries which claims add to the call's effects, from number `first`. -/
def encodeClaims (first : Nat) : List Claim → Option (List (Cell Scalar))
  | [] => some []
  | claim :: rest =>
    match claim.encode, encodeClaims (first + 1) rest with
    | some entry, some entries => some (numbered first entry :: entries)
    | _, _ => none

/-- Run source effects and collect the claims. `runEffectsWithEnv` refuses a
claim, so its three values are evaluated here. The environment and the state
stay unchanged over a claim, because the callee runs as a separate call. -/
def runCalls (ctx : EvalContext) :
    List Effect → EvalEnv → LedgerState → Except String (List Claim × LedgerState)
  | [], _, state => .ok ([], state)
  | .claimContractCall target selector commitment :: rest, values, state =>
    match target.eval ctx values, selector.eval ctx values, commitment.eval ctx values with
    | .ok target, .ok selector, .ok commitment =>
      (runCalls ctx rest values state).map fun (claims, next) =>
        (⟨target, selector, commitment⟩ :: claims, next)
    | _, _, _ => .error "a claimed value does not evaluate"
  | effect :: rest, values, state =>
    match runEffectsWithEnv ctx [effect] values state with
    | .ok (values, state) => runCalls ctx rest values state
    | .error message => .error message

/-- A translated effect. A read binds inputs of the relation. -/
inductive Act where
  | read (slot : Nat) (ty : Ty) (names : List String)
  | write (slot : Nat) (value : Cell Term)
  | claim (value : Cell Term)

/-- Relation inputs which carry a cell read into `destination`. -/
def wires : Ty → String → List String
  | .bytes 32, destination => [s!"%input__noctium_bytes_{destination}_0",
      s!"%input__noctium_bytes_{destination}_1"]
  | _, destination => ["%input_" ++ destination]

def cellSlot? : List StateDecl → String → Ty → Option Nat
  | [], _, _ => none
  | declaration :: rest, name, ty =>
    if declaration.name = name then
      match declaration.kind with
      | .cell found => if found = ty then some 0 else none
      | _ => none
    else (cellSlot? rest name ty).map (· + 1)

def translate (declarations : List StateDecl) :
    List Effect → Environment → Option (List Act × List Condition)
  | [], _ => some ([], [])
  | .readCell name destination ty :: rest, env =>
    match cellSlot? declarations name ty,
        translate declarations rest
          ((destination, ty, (wires ty destination).map .input) :: env) with
    | some slot, some (acts, conditions) =>
      some (.read slot ty (wires ty destination) :: acts, conditions)
    | _, _ => none
  | .writeCell name ty value :: rest, env =>
    match cellSlot? declarations name ty, express env value, translate declarations rest env with
    | some slot, some (terms, first), some (acts, conditions) =>
      some (.write slot ⟨atoms ty, terms⟩ :: acts, first ++ conditions)
    | _, _, _ => none
  | .claimContractCall target selector commitment :: rest, env =>
    match express env target, express env selector, express env commitment,
        translate declarations rest env with
    | some (target, first), some (selector, second), some (commitment, third),
        some (acts, conditions) =>
      some (.claim ⟨claimAtoms, target ++ selector ++ commitment⟩ :: acts,
        first ++ (second ++ (third ++ conditions)))
    | _, _, _, _ => none
  | _, _ => none

def Act.ops : Act → List (Op Term)
  | .read slot ty names => readOps .const slot ⟨atoms ty, names.map .input⟩
  | .write slot value => writeOps .const slot value
  | .claim value => claimOps .const value

/-- Root slots and claimed calls between two effects. -/
abbrev Frame := List (Cell Scalar) × List (Cell Scalar)

def Act.run (hash : Hash) (inputs : Assignment) : Act → Frame → Option Frame
  | .read slot ty names, (slots, claims) =>
    if slots[slot]? = some ⟨atoms ty, names.map inputs⟩ then some (slots, claims) else none
  | .write slot value, (slots, claims) =>
    if slot < slots.length then
      some (slots.set slot (value.map (·.value hash inputs)), claims)
    else none
  | .claim value, (slots, claims) =>
    some (slots, addClaim claims (numbered claims.length (value.map (·.value hash inputs))))

def runActs (hash : Hash) (inputs : Assignment) : List Act → Frame → Option Frame
  | [], frame => some frame
  | act :: rest, frame => (act.run hash inputs frame).bind (runActs hash inputs rest)

/-- The slot number is published exactly, and a claim fits its `concat`. -/
def Act.narrow : Act → _root_.Bool
  | .read slot _ _ | .write slot _ => decide (slot < Field.modulus)
  | .claim value => decide ((value.atoms.map atomWidth).sum ≤ 152)

variable {hash : Hash} {inputs : Assignment}

theorem Act.ops_run {act : Act} (narrow : act.narrow = _root_.Bool.true)
    (slots claims : List (Cell Scalar)) :
    CallMachine.run (act.ops.map (Op.map (·.value hash inputs))) (stack slots claims) =
      (act.run hash inputs (slots, claims)).map fun frame => stack frame.1 frame.2 := by
  have constant : ∀ cell : Cell Scalar,
      (cell.map Term.const).map (·.value hash inputs) = cell.map id := by
    intro cell
    simp [Cell.map, Function.comp_def, Term.value]
  cases act with
  | read slot ty names =>
    have read := run_read (of_decide_eq_true narrow) ⟨atoms ty, names.map inputs⟩ slots claims
    simp only [Act.ops, readOps, List.map_cons, List.map_nil, Op.map, constant] at read ⊢
    rw [show (⟨atoms ty, names.map .input⟩ : Cell Term).map (·.value hash inputs) =
      ⟨atoms ty, names.map inputs⟩ by simp [Cell.map, Function.comp_def, Term.value], read]
    simp only [Act.run]
    split <;> rfl
  | write slot value =>
    have write := run_write (of_decide_eq_true narrow) (value.map (·.value hash inputs)) slots
      claims
    simp only [Act.ops, writeOps, List.map_cons, List.map_nil, Op.map, constant] at write ⊢
    rw [write]
    simp only [Act.run]
    split <;> rfl
  | claim value =>
    have claim := run_claim (value.map (·.value hash inputs)) slots claims
      (of_decide_eq_true narrow)
    simp only [Act.ops, claimOps, List.map_cons, List.map_nil, Op.map, constant] at claim ⊢
    rw [claim]
    rfl

theorem acts_run {acts : List Act} (narrow : acts.all Act.narrow = _root_.Bool.true)
    (slots claims : List (Cell Scalar)) :
    CallMachine.run ((acts.flatMap Act.ops).map (Op.map (·.value hash inputs)))
        (stack slots claims) =
      (runActs hash inputs acts (slots, claims)).map fun frame => stack frame.1 frame.2 := by
  induction acts generalizing slots claims with
  | nil => rfl
  | cons act rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at narrow
    rw [List.flatMap_cons, List.map_append, run_append, Act.ops_run narrow.1]
    cases moved : act.run hash inputs (slots, claims) with
    | none => simp [runActs, moved]
    | some frame => simpa [runActs, moved] using ih narrow.2 frame.1 frame.2

private theorem lookup_update {cells : List (String × Value)} {name other : String}
    {value : Value} :
    (updateAssoc name value cells).lookup other =
      if other = name then some value else cells.lookup other := by
  unfold updateAssoc
  rw [List.lookup_cons]
  by_cases same : other = name
  · simp [same]
  · simp only [beq_eq_false_iff_ne.mpr same, same, ite_false]
    induction cells with
    | nil => rfl
    | cons item rest ih =>
      obtain ⟨key, found⟩ := item
      by_cases replaced : key = name
      · have different : other ≠ key := by rwa [replaced]
        simp [replaced, List.lookup_cons, beq_eq_false_iff_ne.mpr same, ih]
      · simp [replaced, List.lookup_cons, ih]

private theorem encodeState_length {declarations : List StateDecl} {state : LedgerState}
    {slots : List (Cell Scalar)} (encoded : encodeState declarations state = some slots) :
    slots.length = declarations.length := by
  induction declarations generalizing slots with
  | nil => cases encoded; rfl
  | cons declaration rest ih =>
    simp only [encodeState] at encoded
    split at encoded <;> cases encoded
    next restEncoded => simp [ih restEncoded]

/-- A found slot holds the carried value of the source cell. -/
private theorem slot_read {declarations : List StateDecl} {state : LedgerState}
    {slots : List (Cell Scalar)} {name : String} {ty : Ty} {slot : Nat}
    (encoded : encodeState declarations state = some slots)
    (found : cellSlot? declarations name ty = some slot) :
    ∃ raw value carried, state.cells.lookup name = some raw ∧ raw.as ty = some value ∧
      words ty value = some carried ∧ slots[slot]? = some ⟨atoms ty, carried⟩ := by
  induction declarations generalizing slots slot with
  | nil => cases found
  | cons declaration rest ih =>
    simp only [encodeState] at encoded
    split at encoded <;> cases encoded
    next entry others entryEncoded restEncoded =>
      simp only [cellSlot?] at found
      split at found
      · next same =>
        split at found <;> try contradiction
        next _ foundTy kind =>
          split at found <;> cases found
          next sameTy =>
            simp only [encodeDeclaration, kind, Option.bind_eq_some_iff,
              Option.map_eq_some_iff] at entryEncoded
            obtain ⟨raw, present, value, typedAs, carried, known, rfl⟩ := entryEncoded
            subst same sameTy
            exact ⟨raw, value, carried, present, typedAs, known, rfl⟩
      · simp only [Option.map_eq_some_iff] at found
        obtain ⟨index, found, rfl⟩ := found
        simpa using ih restEncoded found

private theorem encodeState_other {declarations : List StateDecl} {state : LedgerState}
    {name : String} {value : Value}
    (absent : ∀ declaration ∈ declarations, declaration.name ≠ name) :
    encodeState declarations {state with cells := updateAssoc name value state.cells} =
      encodeState declarations state := by
  induction declarations with
  | nil => rfl
  | cons declaration rest ih =>
    have different := absent declaration (by simp)
    have others := ih fun other inside => absent other (by simp [inside])
    simp only [encodeState, encodeDeclaration, lookup_update, different, ite_false, others]

/-- A cell write replaces exactly its own slot. -/
private theorem slot_write {declarations : List StateDecl} {state : LedgerState}
    {slots : List (Cell Scalar)} {name : String} {ty : Ty} {slot : Nat} {value : ty.Denote}
    {carried : List Scalar} (distinct : (declarations.map (·.name)).Nodup)
    (encoded : encodeState declarations state = some slots)
    (found : cellSlot? declarations name ty = some slot) (known : words ty value = some carried) :
    encodeState declarations
        {state with cells := updateAssoc name (Value.pack ty value) state.cells} =
      some (slots.set slot ⟨atoms ty, carried⟩) := by
  induction declarations generalizing slots slot with
  | nil => cases found
  | cons declaration rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at distinct
    simp only [encodeState] at encoded
    split at encoded <;> cases encoded
    next entry others entryEncoded restEncoded =>
      simp only [cellSlot?] at found
      split at found
      · next same =>
        split at found <;> try contradiction
        next _ foundTy kind =>
          split at found <;> cases found
          next sameTy =>
            subst same sameTy
            have rest := (encodeState_other (state := state) (value := Value.pack foundTy value)
              fun other inside => distinct.1 other inside).trans restEncoded
            simp only [encodeState, rest]
            simp [encodeDeclaration, kind, lookup_update, pack_as known, known]
      · next different =>
        simp only [Option.map_eq_some_iff] at found
        obtain ⟨index, found, rfl⟩ := found
        have rest := ih distinct.2 restEncoded found
        have entry : encodeDeclaration
            {state with cells := updateAssoc name (Value.pack ty value) state.cells} declaration =
            some entry := by
          simpa only [encodeDeclaration, lookup_update, different, ite_false] using entryEncoded
        simp only [encodeState, entry, rest, List.set_cons_succ]

/-- Every claimed call of the frame is numbered by its position. -/
private def Numbered (claims : List (Cell Scalar)) : Prop :=
  ∀ position entry, claims[position]? = some entry →
    entry.values.head? = some (scalar position)

private theorem numbered_append {claims : List (Cell Scalar)} (order : Numbered claims)
    (claim : Cell Scalar) : Numbered (claims ++ [numbered claims.length claim]) := by
  intro position entry found
  by_cases inside : position < claims.length
  · exact order position entry (by rwa [List.getElem?_append_left inside] at found)
  · rw [List.getElem?_append_right (by omega)] at found
    cases rest : position - claims.length with
    | zero =>
      obtain rfl : position = claims.length := by omega
      simp only [rest, List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      rfl
    | succ => simp [rest] at found

private theorem addClaim_new {claims : List (Cell Scalar)} (order : Numbered claims)
    (few : claims.length < Field.modulus) (claim : Cell Scalar) :
    addClaim claims (numbered claims.length claim) =
      claims ++ [numbered claims.length claim] := by
  unfold addClaim
  rw [ite_eq_right]
  intro inside
  obtain ⟨position, bound, found⟩ := List.getElem_of_mem inside
  have same := order position _ (List.getElem?_eq_some_iff.mpr ⟨bound, found⟩)
  simp only [numbered, List.head?_cons, Option.some.injEq] at same
  have := scalar_inj few (Nat.lt_trans bound few) same
  omega

private theorem eval_read {ctx : EvalContext}
    (modulus : ctx.modulus = Field.modulus) {name destination : String} {ty : Ty}
    {values : EvalEnv} {state : LedgerState} {raw : Value} {value : ty.Denote}
    {carried : List Scalar} (present : state.cells.lookup name = some raw)
    (typedAs : raw.as ty = some value) (known : words ty value = some carried) :
    runEffectsWithEnv ctx [.readCell name destination ty] values state =
      .ok ((destination, Value.pack ty value) :: values, state) := by
  rw [SourceEffects.runEffectsWithEnv_cons_step ctx]
  simp only [runEffectWithEnv, present, typedAs, canonical_eq]
  cases ty <;> simp_all only [words, reduceCtorEq, Option.ite_none_right_eq_some,
    decide_true, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true] <;>
    rfl

private theorem eval_write {ctx : EvalContext} {name : String} {ty : Ty}
    {values : EvalEnv} {state : LedgerState} {raw : Value} {old : ty.Denote}
    {expression : Expr ty} (present : state.cells.lookup name = some raw)
    (typedAs : raw.as ty = some old) :
    runEffectsWithEnv ctx [.writeCell name ty expression] values state =
      (expression.eval ctx values).map fun value =>
        (values, {state with cells := updateAssoc name (Value.pack ty value) state.cells}) := by
  rw [SourceEffects.runEffectsWithEnv_cons_step ctx]
  simp only [runEffectWithEnv, present, typedAs, Option.isNone_some]
  cases expression.eval ctx values <;> rfl

/-- No cell is read after it was written, so every read sees the initial slot. -/
def readable : List Act → _root_.Bool
  | [] => true
  | .write slot _ :: rest =>
    rest.all (fun | .read other _ _ => decide (other ≠ slot) | _ => true) && readable rest
  | _ :: rest => readable rest

/-- Every cell read of the acts finds the slot which its inputs carry. -/
def Reads (inputs : Assignment) (acts : List Act) (slots : List (Cell Scalar)) : Prop :=
  ∀ slot ty names, .read slot ty names ∈ acts →
    slots[slot]? = some ⟨atoms ty, names.map inputs⟩

private theorem Reads.after_write {acts : List Act} {slots : List (Cell Scalar)} {slot : Nat}
    {value : Cell Term} {stored : Cell Scalar}
    (reads : Reads inputs (.write slot value :: acts) slots)
    (order : readable (.write slot value :: acts) = _root_.Bool.true) :
    Reads inputs acts (slots.set slot stored) := by
  intro other ty names inside
  simp only [readable, Bool.and_eq_true, List.all_eq_true] at order
  have different := of_decide_eq_true (order.1 _ inside)
  rw [List.getElem?_set_ne (Ne.symm different)]
  exact reads other ty names (by simp [inside])

/-- An execution of the operations fixes the inputs which its reads bind. -/
theorem reads_of_run {acts : List Act} {slots claims : List (Cell Scalar)} {after : Frame}
    (order : readable acts = _root_.Bool.true)
    (ran : runActs hash inputs acts (slots, claims) = some after) :
    Reads inputs acts slots := by
  induction acts generalizing slots claims with
  | nil => intro _ _ _ inside; cases inside
  | cons act rest ih =>
    simp only [runActs, Option.bind_eq_some_iff] at ran
    obtain ⟨⟨middle, others⟩, moved, ran⟩ := ran
    intro slot ty names inside
    cases act with
    | read found foundTy foundNames =>
      simp only [Act.run, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at moved
      obtain ⟨holds, rfl, rfl⟩ := moved
      cases inside with
      | head => exact holds
      | tail _ inside => exact ih order ran slot ty names inside
    | claim value =>
      simp only [Act.run, Option.some.injEq, Prod.mk.injEq] at moved
      obtain ⟨rfl, rfl⟩ := moved
      cases inside with
      | tail _ inside => exact ih order ran slot ty names inside
    | write written value =>
      simp only [Act.run, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at moved
      obtain ⟨_, rfl, rfl⟩ := moved
      simp only [readable, Bool.and_eq_true, List.all_eq_true] at order
      cases inside with
      | tail _ inside =>
        have different := of_decide_eq_true (order.1 _ inside)
        have found := ih order.2 ran slot ty names inside
        rwa [List.getElem?_set_ne (Ne.symm different)] at found

private theorem not_all_left {first second : List Condition}
    (refused : ¬ ∀ condition ∈ first, condition.Holds hash inputs) :
    ¬ ∀ condition ∈ first ++ second, condition.Holds hash inputs :=
  fun all => refused (List.forall_mem_append.mp all).1

private theorem not_all_right {first second : List Condition}
    (refused : ¬ ∀ condition ∈ second, condition.Holds hash inputs) :
    ¬ ∀ condition ∈ first ++ second, condition.Holds hash inputs :=
  fun all => refused (List.forall_mem_append.mp all).2

/-- What a run of the source effects says about the translated acts. -/
def Outcome (hash : Hash) (inputs : Assignment) (declarations : List StateDecl)
    (acts : List Act) (conditions : List Condition) (frame : Frame) :
    Except String (List Claim × LedgerState) → Prop
  | .ok (claims, next) => (∀ condition ∈ conditions, condition.Holds hash inputs) ∧
      ∃ nextSlots entries, encodeState declarations next = some nextSlots ∧
        encodeClaims frame.2.length claims = some entries ∧
        runActs hash inputs acts frame = some (nextSlots, frame.2 ++ entries)
  | .error _ => ¬ ∀ condition ∈ conditions, condition.Holds hash inputs

private theorem outcome_claim {declarations : List StateDecl} {acts : List Act}
    {conditions : List Condition} {slots claims : List (Cell Scalar)} (order : Numbered claims)
    (few : claims.length < Field.modulus) {value : Cell Term} {claim : Claim}
    (encoded : claim.encode = some (value.map (·.value hash inputs)))
    {result : Except String (List Claim × LedgerState)}
    (rest : Outcome hash inputs declarations acts conditions
      (slots, claims ++ [numbered claims.length (value.map (·.value hash inputs))]) result) :
    Outcome hash inputs declarations (.claim value :: acts) conditions (slots, claims)
      (result.map fun (others, next) => (claim :: others, next)) := by
  cases result with
  | error => exact rest
  | ok found =>
    obtain ⟨others, next⟩ := found
    obtain ⟨hold, nextSlots, entries, nextEncoded, claimsEncoded, ran⟩ := rest
    refine ⟨hold, nextSlots, numbered claims.length (value.map (·.value hash inputs)) :: entries,
      nextEncoded, ?_, ?_⟩
    · show encodeClaims claims.length (claim :: others) = _
      simp only [List.length_append, List.length_singleton] at claimsEncoded
      simp only [encodeClaims, encoded, claimsEncoded]
    · simp only [runActs, Act.run, Option.bind_some, addClaim_new order few]
      simpa using ran

/-- When the reads agree with the initial slots, the source effects succeed
exactly when the conditions hold. The operations then reach the encoding of the
source successor and record exactly the source claims. -/
theorem effects_agree {ctx : EvalContext} (agreement : Agreement ctx hash)
    {declarations : List StateDecl}
    (distinct : (declarations.map (·.name)).Nodup) {effects : List Effect} {values : EvalEnv}
    {env : Environment} {acts : List Act} {conditions : List Condition} {state : LedgerState}
    {slots claims : List (Cell Scalar)}
    (translated : translate declarations effects env = some (acts, conditions))
    (known : Matches hash inputs values env) (encoded : encodeState declarations state = some slots)
    (order : readable acts = _root_.Bool.true) (reads : Reads inputs acts slots)
    (numbers : Numbered claims) (few : claims.length + effects.length < Field.modulus) :
    Outcome hash inputs declarations acts conditions (slots, claims)
      (runCalls ctx effects values state) := by
  induction effects generalizing values env acts conditions state slots claims with
  | nil =>
    cases translated
    exact ⟨by simp, slots, [], encoded, rfl, by simp [runActs]⟩
  | cons effect rest ih =>
    simp only [List.length_cons] at few
    cases effect <;> try (simp [translate] at translated; done)
    case readCell name destination ty =>
      simp only [translate] at translated
      split at translated <;> cases translated
      next slot others found restTranslated =>
        obtain ⟨raw, value, carried, present, typedAs, valueKnown, held⟩ := slot_read encoded found
        have bound := reads slot ty _ (List.mem_cons_self)
        have same : carried = (wires ty destination).map inputs := by
          have := held.symm.trans bound
          simpa using this
        have carries : Carries hash inputs ty value ((wires ty destination).map .input) := by
          simpa [Carries, valueKnown, Function.comp_def, Term.value] using same
        have next := ih restTranslated (known.cons destination carries) encoded order
          (fun other otherTy names inside => reads other otherTy names (by simp [inside]))
          numbers (by omega)
        simp only [runCalls, eval_read agreement.modulus present typedAs valueKnown]
        simpa [Outcome, runActs, Act.run, bound] using next
    case writeCell name ty value =>
      simp only [translate] at translated
      split at translated <;> cases translated
      next slot terms first others second found expressed restTranslated =>
        obtain ⟨raw, old, _, present, typedAs, _, held⟩ := slot_read encoded found
        have agrees := express_agrees agreement value known expressed
        simp only [runCalls, eval_write present typedAs]
        cases evaluated : value.eval ctx values with
        | error message =>
          rw [evaluated] at agrees
          exact not_all_left agrees
        | ok written =>
          rw [evaluated] at agrees
          have next := ih restTranslated known (slot_write distinct encoded found agrees.1)
            (by simp only [readable, Bool.and_eq_true] at order; exact order.2)
            (reads.after_write order) numbers (by omega)
          have inside : slot < slots.length := (List.getElem?_eq_some_iff.mp held).1
          simp only [Except.map]
          generalize runCalls ctx rest values _ = result at next ⊢
          cases result with
          | error => exact not_all_right next
          | ok found =>
            obtain ⟨hold, nextSlots, entries, nextEncoded, claimsEncoded, ran⟩ := next
            refine ⟨List.forall_mem_append.mpr ⟨agrees.2, hold⟩, nextSlots, entries, nextEncoded,
              claimsEncoded, ?_⟩
            simpa [runActs, Act.run, inside, Cell.map] using ran
    case claimContractCall target selector commitment =>
      simp only [translate] at translated
      split at translated <;> cases translated
      next targetTerms first selectorTerms second commitmentTerms third others conditions
          targetFound selectorFound commitmentFound restTranslated =>
        have targetAgrees := express_agrees agreement target known targetFound
        have selectorAgrees := express_agrees agreement selector known selectorFound
        have commitmentAgrees := express_agrees agreement commitment known commitmentFound
        simp only [runCalls]
        cases targetRan : target.eval ctx values with
        | error => rw [targetRan] at targetAgrees; exact not_all_left targetAgrees
        | ok targetValue =>
        rw [targetRan] at targetAgrees
        cases selectorRan : selector.eval ctx values with
        | error =>
          rw [selectorRan] at selectorAgrees
          exact not_all_right (not_all_left selectorAgrees)
        | ok selectorValue =>
        rw [selectorRan] at selectorAgrees
        cases commitmentRan : commitment.eval ctx values with
        | error =>
          rw [commitmentRan] at commitmentAgrees
          exact not_all_right (not_all_right (not_all_left commitmentAgrees))
        | ok commitmentValue =>
        rw [commitmentRan] at commitmentAgrees
        have next := ih restTranslated known encoded order
          (fun other otherTy names inside => reads other otherTy names (by simp [inside]))
          (numbered_append numbers ((⟨claimAtoms, targetTerms ++ selectorTerms ++
            commitmentTerms⟩ : Cell Term).map (·.value hash inputs)))
          (by simp only [List.length_append, List.length_singleton]; omega)
        have claimed := outcome_claim (claim := ⟨targetValue, selectorValue, commitmentValue⟩)
          numbers (by omega) (by
            have := targetAgrees.1
            have := selectorAgrees.1
            have := commitmentAgrees.1
            simp_all [Claim.encode, Carries, Cell.map]) next
        dsimp only
        generalize Except.map _ (runCalls ctx rest values state) = result at claimed ⊢
        cases result with
        | error => exact not_all_right (not_all_right (not_all_right claimed))
        | ok found =>
          refine ⟨?_, claimed.2⟩
          simp only [List.forall_mem_append]
          exact ⟨targetAgrees.2, selectorAgrees.2, commitmentAgrees.2, claimed.1⟩

/-- Every translated read names a declared cell and the wires of its type. -/
theorem translate_read {declarations : List StateDecl} {effects : List Effect}
    {env : Environment} {acts : List Act} {conditions : List Condition}
    (translated : translate declarations effects env = some (acts, conditions))
    {slot : Nat} {ty : Ty} {names : List String} (inside : .read slot ty names ∈ acts) :
    ∃ name destination, cellSlot? declarations name ty = some slot ∧
      names = wires ty destination := by
  induction effects generalizing env acts conditions with
  | nil => cases translated; cases inside
  | cons effect rest ih =>
    cases effect <;> try (simp [translate] at translated; done)
    case readCell name destination foundTy =>
      simp only [translate] at translated
      split at translated <;> cases translated
      next found restTranslated =>
        cases inside with
        | head => exact ⟨name, destination, found, rfl⟩
        | tail _ inside => exact ih restTranslated inside
    all_goals
      simp only [translate] at translated
      split at translated <;> cases translated
      next restTranslated =>
        cases inside with
        | tail _ inside => exact ih restTranslated inside

/-- The initial slot of a translated read has the type and width of its wires. -/
theorem read_slot {declarations : List StateDecl} {state : LedgerState}
    {slots : List (Cell Scalar)} {slot : Nat} {ty : Ty} {name destination : String}
    (encoded : encodeState declarations state = some slots)
    (found : cellSlot? declarations name ty = some slot) :
    ∃ value carried, words ty value = some carried ∧
      slots[slot]? = some ⟨atoms ty, carried⟩ ∧
      carried.length = (wires ty destination).length := by
  obtain ⟨_, value, carried, _, _, known, held⟩ := slot_read encoded found
  refine ⟨value, carried, known, held, ?_⟩
  cases ty <;> simp only [words, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at known
  case bytes length =>
    obtain ⟨⟨rfl, _⟩, rfl⟩ := known
    rfl
  all_goals
    obtain ⟨_, rfl⟩ := known
    rfl

private theorem claim_encode_inj {left right : Claim} {entry : Cell Scalar}
    (first : left.encode = some entry) (second : right.encode = some entry) : left = right := by
  obtain ⟨leftTarget, leftSelector, leftCommitment⟩ := left
  obtain ⟨rightTarget, rightSelector, rightCommitment⟩ := right
  simp only [Claim.encode] at first second
  split at first <;> cases first
  next target selector commitment targetKnown selectorKnown commitmentKnown =>
    split at second <;> try contradiction
    next target' selector' commitment' targetKnown' selectorKnown' commitmentKnown' =>
      have width : ∀ {value : List Nat} {carried : List Scalar},
          words (.bytes 32) value = some carried → carried.length = 2 := by
        intro value carried known
        simp only [words, Option.ite_none_right_eq_some, Option.some.injEq] at known
        rw [← known.2]
        rfl
      simp only [Option.some.injEq, Cell.mk.injEq, true_and] at second
      obtain ⟨bytes, same⟩ := List.append_inj second (by
        simp [width targetKnown, width targetKnown', width selectorKnown, width selectorKnown'])
      obtain ⟨sameTarget, sameSelector⟩ := List.append_inj bytes (by
        simp [width targetKnown, width targetKnown'])
      subst same sameTarget sameSelector
      rw [words_inj targetKnown targetKnown', words_inj selectorKnown selectorKnown',
        words_inj commitmentKnown commitmentKnown']

/-- The recorded entries determine the claims: address, entrypoint and
commitment of every claimed call. -/
theorem encodeClaims_inj {left right : List Claim} {number : Nat} {entries : List (Cell Scalar)}
    (first : encodeClaims number left = some entries)
    (second : encodeClaims number right = some entries) : left = right := by
  induction left generalizing right number entries with
  | nil =>
    cases first
    cases right with
    | nil => rfl
    | cons claim rest =>
      simp only [encodeClaims] at second
      split at second <;> cases second
  | cons claim rest ih =>
    simp only [encodeClaims] at first
    split at first <;> cases first
    next entry others entryKnown othersKnown =>
      cases right with
      | nil => cases second
      | cons claim' rest' =>
        simp only [encodeClaims] at second
        split at second <;> try contradiction
        next entry' others' entryKnown' othersKnown' =>
          simp only [Option.some.injEq, List.cons.injEq, numbered, Cell.mk.injEq,
            true_and] at second
          obtain ⟨⟨atoms, values⟩, rfl⟩ := second
          have same : entry' = entry := by
            cases entry; cases entry'; simp_all
          subst same
          rw [claim_encode_inj entryKnown entryKnown', ih othersKnown othersKnown']

end Noctium.Verification.CallEffects
