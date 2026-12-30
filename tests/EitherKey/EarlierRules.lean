import proofs.EitherKeySource
import tests.EitherKey.NoCaller

namespace EitherKeyEarlierRules

open EitherKeyRules EitherKeySource
open Noctium (Contract Entrypoint EvalContext EvalEnv LedgerState)
open Noctium.Verification.Entry

structure EarlierCall (entry : Entrypoint) : Prop where
  accepts : ∀ H s before args, Stores before s →
    ((∃ result, entry.run (context H) args before = .ok result) ↔
      ∃ code, args = arguments code ∧ Opens H s code)
  success : ∀ H s before args outputs after, Stores before s →
    entry.run (context H) args before = .ok (outputs, after) →
      outputs.map Prod.snd = [.bool true] ∧ Stores after s.stop ∧
        (∀ name, name ≠ "stopped" → after.cells.lookup name = before.cells.lookup name) ∧
        after = {before.resetCallEffects with cells := after.cells}
  refusal : ∀ H s before args, Stores before s → (∀ code, args = arguments code → ¬ Opens H s code) →
    settled entry H (context H) args before = before

structure EarlierSource (contract : Contract) : Prop where
  interface : Interface contract
  firstState : ∀ ctor, contract.constructor = some ctor → ∀ H A B, ∃ made,
    ctor.run (context H) [("hashA", A.value), ("hashB", B.value)] contract.state = .ok made ∧
      Stores made (Switch.first A B) ∧ made = {cells := made.cells}
  calls : ∀ entry ∈ contract.entrypoints, EarlierCall entry

structure EarlierRules (contract : Contract)
    (circuit : Noctium.Verification.ArtifactBytes.Bytes) : Prop where
  source : EarlierSource contract
  circuit : CircuitRules circuit

theorem new_rules_suffice {contract : Contract} (rules : SourceRules contract) :
    EarlierSource contract where
  interface := rules.interface
  firstState ctor made H A B :=
    ⟨_, rules.firstState ctor made H (context H) A B, ⟨rfl, rfl, rfl⟩, rfl⟩
  calls entry inside := ⟨fun H => rules.accepts entry inside H (context H),
    fun H => rules.success entry inside H (context H),
    fun H => rules.refusal entry inside H (context H)⟩

def filled (byte : Nat) (small : byte < 256) : Bytes32 where
  bytes := List.replicate 32 byte
  length := List.length_replicate
  small inside member := by rw [List.eq_of_mem_replicate member]; exact small

def codeA := filled 1 (by decide)
def codeB := filled 2 (by decide)

local macro "earlier_first_state" : tactic => `(tactic| (
  intro ctor made H A B
  cases made
  have rangeA := fits H (context H) A
  have rangeB := fits H (context H) B
  apply Exists.intro
  apply And.intro
  · accept_constructor
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩))

def fourth : Contract :=
  {EitherKey with constructor := EitherKey.constructor.map fun ctor =>
    {ctor with initializers := ctor.initializers ++
      [⟨"hidden", .scalar .bool, .scalar (.bool true)⟩]}}

def firstCells (contract : Contract) : Option Nat :=
  contract.constructor.bind fun ctor =>
    (ctor.run (within id (context id)) [("hashA", codeA.value), ("hashB", codeB.value)]
      contract.state).toOption.map (·.cells.length)

theorem a_fourth_cell : EarlierSource fourth ∧ ¬ FirstState fourth := by
  have own := new_rules_suffice source_rules
  refine ⟨⟨⟨rfl, rfl, rfl, own.interface.inputs, own.interface.promoted, own.interface.returns⟩,
    by earlier_first_state, own.calls⟩, fun first => ?_⟩
  have four : firstCells fourth = some 4 := by decide +kernel
  have three : firstCells fourth = some 3 :=
    congrArg (fun made => made.toOption.map fun (state : LedgerState) => state.cells.length)
      (first _ rfl id (context id) codeA codeB)
  rw [three] at four
  cases four

def blank := List.replicate 32 0

@[entry_rule] theorem effect_readCaller {H : CodeHash} {present contract address user : String}
    {env later : EvalEnv} {state next : LedgerState}
    (ran : Noctium.runEffectWithEnv (within H (context H))
      (.readCaller ⟨present, contract, address, user⟩) env state = .ok (later, next)) :
    later = (present, .bool false) :: (contract, .bool false) :: (address, .bytes 32 blank) ::
      (user, .bytes 32 blank) :: env ∧ next = state := by
  cases ran
  exact ⟨rfl, rfl⟩

theorem accept_readCaller {H : CodeHash} {names : Noctium.CallerBindings} {env : EvalEnv}
    {state : LedgerState} :
    Noctium.runEffectWithEnv (within H (context H)) (.readCaller names) env state =
      .ok ((names.present, .bool false) :: (names.isContract, .bool false) ::
        (names.contractAddress, .bytes 32 blank) :: (names.userAddress, .bytes 32 blank) :: env,
        state) := rfl

macro_rules
  | `(tactic| accept_effect) => `(tactic| (apply accept_plain; exact accept_readCaller))

def noCaller := EitherKeyNoCaller.entrypoints[0]'(by decide)

variable {H : CodeHash} {s : Switch} {before after : LedgerState} {args outputs : EvalEnv}

theorem no_caller_facts (stores : Stores before s)
    (ran : noCaller.run (within H (context H)) args before = .ok (outputs, after)) :
    ∃ code, args = arguments code ∧ Opens H s code ∧ outputs = [("done", .bool true)] ∧
      after = setCell before.resetCallEffects "stopped" (.bool true) := by
  obtain ⟨A, B, stopped⟩ := stores
  simp only [Bytes32.value] at A B
  obtain ⟨bytes, rfl, good⟩ := run_single (name := "code") (ty := .bytes 32) rfl ran
  open_entry ran
  cases Except.ok.inj ((hashes H (context H) (fitted good)).symm.trans checked_2_hash)
  exact ⟨fitted good, rfl, ⟨checked_1, checked_2.imp Bytes32.ext Bytes32.ext⟩, outputs_are,
    after_is⟩

theorem no_caller_runs {code : Bytes32} (stores : Stores before s) (opens : Opens H s code) :
    ∃ result, noCaller.run (within H (context H)) (arguments code) before = .ok result := by
  obtain ⟨A, B, stopped⟩ := stores
  obtain ⟨running, either⟩ := opens
  have rangeA := fits H (context H) s.A
  have rangeB := fits H (context H) s.B
  have rangeCode := fits H (context H) code
  have rangeHash := fits H (context H) (H code)
  have digest := hashes H (context H) code
  have right_code := matches_key either
  accept_entry

theorem no_caller_calls : EarlierCall noCaller where
  accepts H s before args stores := by
    constructor
    · rintro ⟨⟨outputs, after⟩, ran⟩
      obtain ⟨code, given, opens, _⟩ := no_caller_facts stores ran
      exact ⟨code, given, opens⟩
    · rintro ⟨code, rfl, opens⟩
      exact no_caller_runs stores opens
  success H s before args outputs after stores ran := by
    obtain ⟨_, _, _, rfl, rfl⟩ := no_caller_facts stores ran
    obtain ⟨A, B, _⟩ := stores
    exact ⟨rfl, ⟨by simpa [Switch.stop] using A, by simpa [Switch.stop] using B,
      by simp [Switch.stop]⟩, fun name other => by simp [other], rfl⟩
  refusal H s before args stores closed := by
    change (match noCaller.run (context H) args before with
      | .ok (_, after) => after
      | .error _ => before) = before
    split
    · rename_i ran
      obtain ⟨code, given, opens, _⟩ := no_caller_facts stores ran
      exact absurd opens (closed code given)
    · rfl

def someone : EvalContext := {context id with caller := some (.user (List.replicate 32 7))}

def running : LedgerState where
  cells := [("A", codeA.value), ("B", codeB.value), ("stopped", .bool false)]

theorem a_refused_sender : EarlierSource EitherKeyNoCaller ∧ ¬ SourceAccepts noCaller := by
  refine ⟨⟨⟨rfl, rfl, rfl, List.forall_mem_singleton.mpr rfl,
    List.forall_mem_singleton.mpr ⟨rfl, rfl⟩, List.forall_mem_singleton.mpr ⟨rfl, rfl, rfl, rfl⟩⟩,
    by earlier_first_state, List.forall_mem_singleton.mpr no_caller_calls⟩, fun accepts => ?_⟩
  obtain ⟨_, ran⟩ := (accepts id someone (Switch.first codeA codeB) running (arguments codeA)
    ⟨rfl, rfl, rfl⟩).mpr ⟨codeA, rfl, rfl, .inl rfl⟩
  have refused : (match noCaller.run (within id someone) (arguments codeA) running with
      | .error message => message == "state transition guard failed"
      | .ok _ => false) = true := by decide +kernel
  rw [ran] at refused
  cases refused

theorem equal_fingerprints_leave_one_code : SourceRules EitherKey ∧
    Opens id (Switch.first codeA codeA) codeA ∧ ¬ Opens id (Switch.first codeA codeA) codeB := by
  refine ⟨source_rules, ⟨rfl, .inl rfl⟩, ?_⟩
  rintro ⟨_, same | same⟩ <;> exact absurd (congrArg Bytes32.bytes same) (by decide)

theorem fingerprints_without_a_code : SourceRules EitherKey ∧
    ∀ code, ¬ Opens (fun _ => codeA) (Switch.first codeB codeB) code := by
  have other : codeA ≠ codeB := fun same => absurd (congrArg Bytes32.bytes same) (by decide)
  exact ⟨source_rules, fun _ opens => opens.2.elim other other⟩

run_cmd do
  for root in [``new_rules_suffice, ``a_fourth_cell, ``a_refused_sender,
      ``equal_fingerprints_leave_one_code, ``fingerprints_without_a_code] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeyEarlierRules
