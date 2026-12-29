import examples.EitherKey.Contract
import Noctium.Verification.EntryAcceptTactic
import Noctium.Verification.EntryTactic
import proofs.EitherKeyRules

namespace EitherKeySource

open EitherKeyRules
open Noctium (Contract Entrypoint EvalEnv LedgerState)
open Noctium.Verification.Entry

variable {H : CodeHash} {s : Switch} {code : Bytes32} {entry : Entrypoint} {contract : Contract}

theorem fits (H : CodeHash) (b : Bytes32) : Fits (context H) (.bytes 32) b.bytes :=
  fits_bytes.mpr ⟨b.length, fun byte inside => Nat.le_of_lt_succ (b.small byte inside)⟩

def fitted {bytes : List Nat} (good : Fits (context H) (.bytes 32) bytes) : Bytes32 :=
  ⟨bytes, (fits_bytes.mp good).1, fun byte inside =>
    Nat.lt_succ_of_le ((fits_bytes.mp good).2 byte inside)⟩

theorem hashes (H : CodeHash) (code : Bytes32) :
    (context H).persistentHash32 code.bytes = .ok (H code).bytes := by
  have good : code.bytes.length = 32 ∧ ∀ byte ∈ code.bytes, byte < 256 :=
    ⟨code.length, code.small⟩
  exact dite_eq_left good

theorem matches_key (either : H code = s.A ∨ H code = s.B) :
    ((H code).bytes == s.A.bytes || (H code).bytes == s.B.bytes) = true := by
  rcases either with same | same <;> simp [same]

structure StopsByCode (entry : Entrypoint) (label : String := "done") : Prop where
  facts : ∀ H s before args outputs after, Stores before s →
    entry.run (context H) args before = .ok (outputs, after) →
      ∃ code, args = arguments code ∧ Opens H s code ∧ outputs = [(label, .bool true)] ∧
        after = setCell before.resetCallEffects "stopped" (.bool true)
  runs : ∀ H s before code, Stores before s → Opens H s code →
    ∃ result, entry.run (context H) (arguments code) before = .ok result

variable {label : String}

theorem StopsByCode.accepts (stops : StopsByCode entry label) : SourceAccepts entry := by
  intro H s before args stores
  constructor
  · rintro ⟨⟨outputs, after⟩, ran⟩
    obtain ⟨code, given, opens, _⟩ := stops.facts _ _ _ _ _ _ stores ran
    exact ⟨code, given, opens⟩
  · rintro ⟨code, rfl, opens⟩
    exact stops.runs _ _ _ _ stores opens

theorem StopsByCode.success (stops : StopsByCode entry label) : SourceSuccess entry := by
  intro H s before args outputs after stores ran
  obtain ⟨_, _, _, rfl, rfl⟩ := stops.facts _ _ _ _ _ _ stores ran
  obtain ⟨A, B, _⟩ := stores
  exact ⟨rfl, ⟨by simpa [Switch.stop] using A, by simpa [Switch.stop] using B,
    by simp [Switch.stop]⟩, fun name other => by simp [other], rfl⟩

theorem StopsByCode.refusal (stops : StopsByCode entry label) : SourceRefusal entry := by
  intro H s before args stores closed
  unfold settled
  split
  · rename_i ran
    obtain ⟨code, given, opens, _⟩ := stops.facts _ _ _ _ _ _ stores ran
    exact absurd opens (closed code given)
  · rfl

theorem source_rules_of (interface : Interface contract) (first : FirstState contract)
    (single : contract.entrypoints = [entry]) (stops : StopsByCode entry label) :
    SourceRules contract := by
  have only {P : Entrypoint → Prop} (proved : P entry) : ∀ call ∈ contract.entrypoints, P call := by
    rw [single]
    exact List.forall_mem_cons.mpr ⟨proved, List.forall_mem_nil _⟩
  exact ⟨interface, first, only stops.accepts, only stops.success, only stops.refusal⟩

macro "stop_interface" : tactic => `(tactic|
  exact ⟨rfl, rfl, rfl, List.forall_mem_singleton.mpr rfl,
    List.forall_mem_singleton.mpr ⟨rfl, rfl⟩,
    List.forall_mem_singleton.mpr ⟨rfl, rfl, rfl, rfl⟩⟩)

macro "stop_first_state" : tactic => `(tactic| (
  intro ctor made H A B
  cases made
  have rangeA := fits H A
  have rangeB := fits H B
  apply Exists.intro
  apply And.intro
  · accept_constructor
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩))

set_option hygiene false in
macro "open_stop_run" : tactic => `(tactic| (
  obtain ⟨A, B, stopped⟩ := stores
  simp only [Bytes32.value] at A B
  obtain ⟨bytes, rfl, good⟩ := run_single (name := "code") (ty := .bytes 32) rfl ran
  open_entry ran
  cases Except.ok.inj ((hashes H (fitted good)).symm.trans checked_2_hash)
  exact ⟨fitted good, rfl, ⟨checked_1, checked_2.imp Bytes32.ext Bytes32.ext⟩, outputs_are,
    after_is⟩))

set_option hygiene false in
macro "accept_stop_run" : tactic => `(tactic| (
  obtain ⟨A, B, stopped⟩ := stores
  obtain ⟨running, either⟩ := opens
  have rangeA := fits H s.A
  have rangeB := fits H s.B
  have rangeCode := fits H code
  have rangeHash := fits H (H code)
  have digest := hashes H code
  have right_code := matches_key either
  accept_entry))

set_option hygiene false in
macro "derive_stop_source " contract:ident " returning " label:str : command => do
  let declarations : Array Lean.Syntax := #[
    (← `(command|
      def stop := ($contract).entrypoints[0]'(by decide))).raw,
    (← `(command|
      theorem stop_facts : StopsByCode stop $label where
        facts H s before args outputs after stores ran := by open_stop_run
        runs H s before code stores opens := by accept_stop_run)).raw,
    (← `(command|
      theorem interface : Interface $contract := by stop_interface)).raw,
    (← `(command|
      theorem first_state : FirstState $contract := by stop_first_state)).raw,
    (← `(command|
      theorem source_rules : SourceRules $contract :=
        source_rules_of interface first_state rfl stop_facts)).raw]
  return ⟨Lean.mkNullNode declarations⟩

derive_stop_source EitherKey returning "done"

run_cmd do
  for root in [``stop_facts, ``interface, ``first_state, ``source_rules] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeySource
