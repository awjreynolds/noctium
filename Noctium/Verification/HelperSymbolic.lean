import Noctium.Verification.HelperSource

/-!
Run the source semantics on terms instead of numbers.

A term stands for the number it has under a `Model`: the call's inputs, its
starting ledger state and the hash. A run follows one path, a list of conditions
with their truth values, and stops when it meets a condition the path does not
decide. `simulates` says that a finished symbolic run describes the concrete run
of every model that satisfies its path.
-/

namespace Noctium.Verification.HelperSymbolic

open Helpers HelperSource

/-- What a run may depend on. -/
structure Model where
  hash : Hash
  values : EvalEnv
  start : LedgerState

mutual

/-- A number. For partial steps, `ok := true` asks whether the step succeeds and
`ok := false` is its result, or 0 when it fails. -/
inductive Sym where
  | input (name : String) (ty : Ty)
  | const (value : Nat)
  | op (op : Op) (left right : Sym)
  | boolean (value : Sym)
  | hash (ok : Bool) (domain : Nat) (left right : Sym)
  | cell (ok : Bool) (name : String) (ty : Ty) (state : SymState)
  | cellWritable (name : String) (ty : Ty) (state : SymState)
  | map (ok : Bool) (name : String) (keyTy valueTy : Ty) (key : Sym) (state : SymState)
  | member (ok : Bool) (name : String) (keyTy valueTy : Ty) (key : Sym) (state : SymState)
  | mapWritable (name : String) (keyTy valueTy : Ty) (state : SymState)

/-- The starting state with the writes made so far, latest outermost. -/
inductive SymState where
  | start
  | setCell (name : String) (ty : Ty) (value : Sym) (state : SymState)
  | setMap (name : String) (keyTy valueTy : Ty) (key value : Sym) (state : SymState)

end

deriving instance DecidableEq for Sym, SymState
deriving instance Repr for Sym, SymState

def probe (ok : Bool) (value : Option Nat) : Nat := if ok then bit value.isSome else value.getD 0

mutual

def Sym.denote (model : Model) : Sym → Nat
  | .input name ty => (inputValue model.values name ty).getD 0
  | .const value => value
  | .op op left right => op.apply (left.denote model) (right.denote model)
  | .boolean value => bit (value.denote model != 0)
  | .hash ok domain left right =>
    probe ok (hashValue model.hash domain (left.denote model) (right.denote model))
  | .cell ok name ty state => probe ok (cellValue (state.denote model) name ty)
  | .cellWritable name ty state => bit (HelperSource.cellWritable (state.denote model) name ty)
  | .map ok name keyTy valueTy key state =>
    probe ok (mapValue (state.denote model) name keyTy valueTy (key.denote model))
  | .member ok name keyTy valueTy key state =>
    probe ok (mapMember (state.denote model) name keyTy valueTy (key.denote model))
  | .mapWritable name keyTy valueTy state =>
    bit (HelperSource.mapWritable (state.denote model) name keyTy valueTy)

def SymState.denote (model : Model) : SymState → LedgerState
  | .start => model.start
  | .setCell name ty value state =>
    HelperSource.setCell (state.denote model) name ty (value.denote model)
  | .setMap name keyTy valueTy key value state =>
    HelperSource.setMap (state.denote model) name keyTy valueTy (key.denote model)
      (value.denote model)

end

/-! ### Bounds -/

def largest : Ty → Nat
  | .native => Field.modulus - 1
  | .bool => 1
  | .uint maximum => maximum
  | _ => 0

/-- A bound that holds in every model. -/
def Sym.upper : Sym → Nat
  | .input _ ty => largest ty
  | .const value => value
  | .op (.field _) _ _ => Field.modulus - 1
  | .op (.natural .add) left right => left.upper + right.upper
  | .op (.natural .mul) left right => left.upper * right.upper
  | .op (.natural .sub) left _ => left.upper
  | .op .. => 1
  | .hash false _ _ _ => Field.modulus - 1
  | .cell false _ ty _ => largest ty
  | .map false _ _ valueTy _ _ => largest valueTy
  | _ => 1

theorem bit_le (value : Bool) : bit value ≤ 1 := by cases value <;> decide

@[simp] theorem bit_ne_zero (value : Bool) : (bit value != 0) = value := by cases value <;> rfl

theorem decode_le {ty : Ty} {value : Value} {number : Nat} (found : decode ty value = some number) :
    number ≤ largest ty := by
  unfold decode at found
  split at found
  · split at found <;> cases found
    simp only [largest]
    omega
  · cases found
    exact bit_le _
  · split at found <;> cases found
    next range => exact range.2.1
  · cases found

private theorem probe_false_le {value : Option Nat} {maximum : Nat}
    (bounded : ∀ number, value = some number → number ≤ maximum) :
    probe false value ≤ maximum := by
  cases value with
  | none => simp [probe]
  | some number => simpa [probe] using bounded number rfl

private theorem probe_true_le (value : Option Nat) : probe true value ≤ 1 := by
  simpa [probe] using bit_le _

theorem mapMember_le {state : LedgerState} {name : String} {keyTy valueTy : Ty} {key number : Nat}
    (found : mapMember state name keyTy valueTy key = some number) : number ≤ 1 := by
  unfold mapMember at found
  cases entries : state.maps.lookup name with
  | none => simp [entries] at found
  | some entries =>
    simp only [entries, Option.bind_eq_bind, Option.bind_some] at found
    split at found <;> cases found
    exact bit_le _

theorem Sym.upper_sound (model : Model) (value : Sym) : value.denote model ≤ value.upper := by
  have positive : 0 < Field.modulus := by decide
  have reduced (n : Nat) : n % Field.modulus ≤ Field.modulus - 1 := by
    have := Nat.mod_lt n positive
    omega
  match value with
  | .input name ty =>
    simp only [denote, upper]
    refine probe_false_le (value := inputValue model.values name ty) fun number found => ?_
    unfold inputValue at found
    obtain ⟨_, _, decoded⟩ := Option.bind_eq_some_iff.mp found
    exact decode_le decoded
  | .const _ => simp [denote, upper]
  | .boolean _ => simpa [denote, upper] using bit_le _
  | .op operation left right =>
    have l := left.upper_sound model
    have r := right.upper_sound model
    match operation with
    | .field .add | .field .sub | .field .mul => simpa [denote, upper, Op.apply] using reduced _
    | .natural .add => simpa [denote, upper, Op.apply] using Nat.add_le_add l r
    | .natural .mul => simpa [denote, upper, Op.apply] using Nat.mul_le_mul l r
    | .natural .sub =>
      simp only [denote, upper, Op.apply]
      omega
    | .eq | .le | .lt | .and | .or | .xor => simpa [denote, upper, Op.apply] using bit_le _
  | .hash true _ _ _ | .cell true _ _ _ | .map true _ _ _ _ _ | .member true _ _ _ _ _ =>
    simpa [denote, upper] using probe_true_le _
  | .cellWritable .. | .mapWritable .. => simpa [denote, upper] using bit_le _
  | .hash false domain left right =>
    simp only [denote, upper]
    refine probe_false_le fun number found => ?_
    unfold hashValue at found
    split at found
    · split at found <;> cases found
      omega
    · cases found
  | .cell false name ty state =>
    simp only [denote, upper]
    refine probe_false_le fun number found => ?_
    obtain ⟨_, _, decoded⟩ := Option.bind_eq_some_iff.mp found
    exact decode_le decoded
  | .map false name keyTy valueTy key state =>
    simp only [denote, upper]
    refine probe_false_le fun number found => ?_
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, decoded⟩ := Option.bind_eq_some_iff.mp found
    exact decode_le decoded
  | .member false name keyTy valueTy key state =>
    simp only [denote, upper]
    exact probe_false_le fun number found => mapMember_le found

/-! ### Paths -/

/-- Conditions with the truth value the path gives them. -/
abbrev Path := List (Sym × Bool)

def Holds (model : Model) (path : Path) : Prop :=
  ∀ fact ∈ path, (fact.1.denote model != 0) = fact.2

def atMost (path : Path) (value : Sym) (maximum : Nat) : Bool :=
  value.upper ≤ maximum || path.any fun fact =>
    match fact with
    | (.op .le bounded (.const found), true) => bounded = value ∧ found ≤ maximum
    | _ => false

def exceeds (path : Path) (value : Sym) (maximum : Nat) : Bool :=
  path.any fun fact =>
    match fact with
    | (.op .le bounded (.const found), false) => bounded = value ∧ maximum ≤ found
    | _ => false

/-- A constant the path forces the value to equal. -/
def pinned (path : Path) (value : Sym) : Option Nat :=
  path.findSome? fun fact =>
    match fact with
    | (.op .eq found (.const number), true) => if found = value then some number else none
    | (found, false) => if found = value then some 0 else none
    | _ => none

def remembered (path : Path) (value : Sym) : Option Bool :=
  (path.find? fun fact => fact.1 = value).map (·.2)

/-- Whether the path makes a condition true or false. -/
def truth (path : Path) : Sym → Option Bool
  | .const value => some (value != 0)
  | .boolean value => truth path value
  | .op .and left right =>
    match truth path left, truth path right with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .op .or left right =>
    match truth path left, truth path right with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .op .xor left right =>
    match truth path left, truth path right with
    | some left, some right => some (left != right)
    | _, _ => none
  | .op .eq left right =>
    if left = right then some true
    else match right with
      | .const 0 => (truth path left).map (!·)
      | .const number =>
        match pinned path left with
        | some found => some (found == number)
        | none =>
          if number = 1 ∧ atMost path left 1 then truth path left
          else remembered path (.op .eq left right)
      | _ => remembered path (.op .eq left right)
  | .op .le left right =>
    match right with
    | .const maximum =>
      if atMost path left maximum then some true
      else if exceeds path left maximum then some false
      else remembered path (.op .le left right)
    | _ => remembered path (.op .le left right)
  | value => remembered path value

/-- The condition to decide next when `truth` does not settle `value`. -/
def undecided (path : Path) : Sym → Sym
  | .boolean value => undecided path value
  | .op .and left right | .op .or left right | .op .xor left right =>
    if (truth path left).isNone then undecided path left else undecided path right
  | .op .eq left (.const 0) => undecided path left
  | .op .eq left (.const 1) =>
    if atMost path left 1 then undecided path left else .op .eq left (.const 1)
  | value => value

theorem atMost_sound {model : Model} {path : Path} (holds : Holds model path) {value : Sym}
    {maximum : Nat} (bounded : atMost path value maximum = true) :
    value.denote model ≤ maximum := by
  simp only [atMost, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at bounded
  rcases bounded with static | ⟨fact, inside, matched⟩
  · exact Nat.le_trans (value.upper_sound model) static
  · have true_ := holds fact inside
    split at matched
    · simp only [decide_eq_true_eq] at matched
      obtain ⟨rfl, small⟩ := matched
      have true_ := of_decide_eq_true ((bit_ne_zero _).symm.trans true_)
      simp only [Sym.denote] at true_
      omega
    · cases matched

theorem exceeds_sound {model : Model} {path : Path} (holds : Holds model path) {value : Sym}
    {maximum : Nat} (exceeded : exceeds path value maximum = true) :
    ¬ value.denote model ≤ maximum := by
  simp only [exceeds, List.any_eq_true] at exceeded
  obtain ⟨fact, inside, matched⟩ := exceeded
  have false_ := holds fact inside
  split at matched
  · simp only [decide_eq_true_eq] at matched
    obtain ⟨rfl, small⟩ := matched
    have false_ := of_decide_eq_false ((bit_ne_zero _).symm.trans false_)
    simp only [Sym.denote] at false_
    omega
  · cases matched

theorem pinned_sound {model : Model} {path : Path} (holds : Holds model path) {value : Sym}
    {number : Nat} (found : pinned path value = some number) : value.denote model = number := by
  simp only [pinned, List.findSome?_eq_some_iff] at found
  obtain ⟨before, fact, after, rfl, matched, _⟩ := found
  have known := holds fact (by simp)
  split at matched
  · split at matched <;> cases matched
    next same =>
      subst same
      simpa [Sym.denote, Op.apply] using known
  · split at matched <;> cases matched
    next same =>
      subst same
      simpa using known
  · cases matched

theorem remembered_sound {model : Model} {path : Path} (holds : Holds model path) {value : Sym}
    {known : Bool} (found : remembered path value = some known) :
    (value.denote model != 0) = known := by
  simp only [remembered, Option.map_eq_some_iff] at found
  obtain ⟨fact, located, rfl⟩ := found
  have same := List.find?_some located
  simp only [decide_eq_true_eq] at same
  subst same
  exact holds fact (List.mem_of_find?_eq_some located)

theorem truth_sound {model : Model} {path : Path} (holds : Holds model path) (value : Sym)
    {known : Bool} (found : truth path value = some known) :
    (value.denote model != 0) = known := by
  fun_induction truth path value generalizing known
  case case14 left _ ih =>
    obtain ⟨inner, zero, rfl⟩ := Option.map_eq_some_iff.mp found
    have known := ih zero
    cases inner <;> simp_all [Sym.denote, Op.apply]
  case case15 found' pin =>
    cases found
    simp [Sym.denote, Op.apply, pinned_sound holds found']
  case case16 one _ ih =>
    have small := atMost_sound holds one.2
    have known := ih found
    rw [← known, one.1]
    simp only [Sym.denote, Op.apply, bit_ne_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with zero | one <;> simp_all
  case case19 bounded =>
    cases found
    simp [Sym.denote, Op.apply, atMost_sound holds bounded]
  case case20 exceeded =>
    cases found
    rw [Sym.denote, Op.apply, bit_ne_zero]
    exact decide_eq_false (exceeds_sound holds exceeded)
  all_goals first
    | exact remembered_sound holds found
    | simp_all [Sym.denote, Op.apply]

/-! ### Runs -/

/-- `need` stops at a condition the path leaves open. -/
inductive Stop where
  | fault (fault : Fault)
  | need (condition : Sym)
  deriving Repr

abbrev SymRun := ReaderT Path (StateT SymState (Except Stop))

def constantFold (op : Op) : Sym → Sym → Sym
  | .const left, .const right => .const (op.apply left right)
  | left, right => .op op left right

@[simp] theorem constantFold_denote (model : Model) (op : Op) (left right : Sym) :
    (constantFold op left right).denote model =
      op.apply (left.denote model) (right.denote model) := by
  unfold constantFold
  split <;> simp [Sym.denote]

def decideCondition (condition : Sym) : SymRun Bool := fun path state =>
  match truth path condition with
  | some known => .ok (known, state)
  | none => .error (.need (undecided path condition))

/-- Take the result of a partial step after asking that it succeeds. -/
def attempt (step : Bool → Sym) (message : String) : SymRun Sym := do
  if ← decideCondition (step true) then pure (step false) else throw (.fault (.failed message))

def symbolic : Machine SymRun Sym where
  constant := .const
  op := constantFold
  boolean value := do if atMost (← read) value 1 then pure value else pure (.boolean value)
  choose := decideCondition
  fault fault := throw (.fault fault)
  poseidon domain left right := attempt (.hash · domain left right) "hash oracle refused"
  input := .input
  readCell name ty := do
    let state ← get
    attempt (.cell · name ty state) "missing or malformed cell"
  writeCell name ty value := do
    let state ← get
    if ← decideCondition (.cellWritable name ty state) then
      set (SymState.setCell name ty value state)
    else throw (.fault (.failed "missing or mistyped cell"))
  readMap name keyTy valueTy key := do
    let state ← get
    attempt (.map · name keyTy valueTy key state) "missing key or malformed value"
  readMember name keyTy valueTy key := do
    let state ← get
    attempt (.member · name keyTy valueTy key state) "missing or malformed map"
  writeMap name keyTy valueTy key value := do
    let state ← get
    if ← decideCondition (.mapWritable name keyTy valueTy state) then
      set (SymState.setMap name keyTy valueTy key value state)
    else throw (.fault (.failed "missing or mistyped map"))

/-- A finished symbolic run predicts the concrete run: the same value and state,
or a failure. A run that stopped early predicts nothing. -/
def Sim {α β : Type} (model : Model) (path : Path) (meaning : β → α)
    (concrete : Run α) (symbolic : SymRun β) : Prop :=
  ∀ state, match symbolic path state with
    | .ok (value, next) =>
      concrete (state.denote model) = .ok (meaning value, next.denote model)
    | .error (.fault (.failed _)) =>
      ∃ message, concrete (state.denote model) = .error (.failed message)
    | .error _ => True

section Rules

variable {α β γ δ : Type} {model : Model} {path : Path}

theorem Sim.pure {meaning : β → α} {value : β} {expected : α} (same : expected = meaning value) :
    Sim model path meaning (Pure.pure expected) (Pure.pure value) := by
  intro state
  subst same
  rfl

theorem Sim.bind {meaning : β → α} {meaning' : δ → γ} {first : Run α} {first' : SymRun β}
    {next : α → Run γ} {next' : β → SymRun δ} (firstSim : Sim model path meaning first first')
    (nextSim : ∀ value, Sim model path meaning' (next (meaning value)) (next' value)) :
    Sim model path meaning' (first >>= next) (first' >>= next') := by
  intro state
  have step := firstSim state
  have symbolicStep : (first' >>= next') path state =
      (first' path state).bind fun result => next' result.1 path result.2 := rfl
  have concreteStep : (first >>= next) (state.denote model) =
      (first (state.denote model)).bind fun result => next result.1 result.2 := rfl
  rw [symbolicStep, concreteStep]
  cases ran : first' path state with
  | ok result =>
    simp only [ran] at step
    simp only [Except.bind, step]
    exact nextSim result.1 result.2
  | error stop =>
    simp only [ran] at step
    cases stop with
    | need => trivial
    | fault fault =>
      cases fault with
      | unsupported => trivial
      | failed message =>
        obtain ⟨message, failed⟩ := step
        exact ⟨message, by simp only [failed, Except.bind]⟩

theorem Sim.failed {meaning : β → α} {message message' : String} :
    Sim model path meaning ((HelperSource.concrete model.hash model.values).fault (.failed message))
      (symbolic.fault (.failed message')) :=
  fun _ => ⟨message, rfl⟩

theorem Sim.unsupported {meaning : β → α} {concrete : Run α} {message : String} :
    Sim model path meaning concrete (symbolic.fault (.unsupported message)) :=
  fun _ => trivial

theorem decide_sim (holds : Holds model path) (condition : Sym) :
    Sim model path id (pure (condition.denote model != 0)) (decideCondition condition) := by
  intro state
  unfold decideCondition
  split
  · next decided =>
    split at decided <;> cases decided
    next known => rw [truth_sound holds condition known]; rfl
  · next decided => split at decided <;> cases decided
  · trivial

theorem choose_sim (holds : Holds model path) (condition : Sym) :
    Sim model path id ((concrete model.hash model.values).choose (condition.denote model))
      (symbolic.choose condition) :=
  decide_sim holds condition

theorem attempt_sim (holds : Holds model path) (step : Bool → Sym) (value : Option Nat)
    (message message' : String)
    (denoted : ∀ ok, (step ok).denote model = probe ok value) :
    Sim model path (Sym.denote model) (orFail value message) (attempt step message') := by
  have split : orFail value message =
      (pure ((step true).denote model != 0) >>= fun found =>
        if found then pure ((step false).denote model) else throw (.failed message) : Run Nat) := by
    rw [denoted, denoted]
    cases value <;> rfl
  rw [split]
  refine Sim.bind (decide_sim holds (step true)) fun found => ?_
  cases found
  · exact fun _ => ⟨message, rfl⟩
  · exact Sim.pure rfl

theorem get_sim : Sim model path (SymState.denote model) (get : Run LedgerState)
    (get : SymRun SymState) :=
  fun _ => rfl

theorem set_sim {update : LedgerState → LedgerState} {state : LedgerState} {next : SymState}
    (same : update state = next.denote model) :
    Sim model path (fun _ : PUnit => ()) (set (update state) : Run Unit)
      (set next : SymRun PUnit) :=
  fun _ => by rw [same]; rfl

end Rules

end Noctium.Verification.HelperSymbolic
