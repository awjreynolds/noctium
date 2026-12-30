import proofs.CheckCall
import proofs.TwoPersonBlindSource
import tests.EitherKey.EarlierRules
import tests.TwoPerson.MoreReads
import tests.TwoPerson.NoSender

namespace TwoPersonEarlierRules

open CellTrace (code_of fits_code)
open EitherKeyRules (Bytes32 CodeHash context within)
open Noctium (Contract Entrypoint EvalContext EvalEnv LedgerState)
open Noctium.Verification
open TwoPersonBlind TwoPersonRules

structure EarlierCall (n : Names) (entry : Entrypoint) : Prop where
  accepts : ∀ H s before args, Stores n before s → s.A ≠ s.B →
    ((∃ result, entry.run (context H) args before = .ok result) ↔
      ∃ code who, args = arguments n code ∧ eligible s (H code) who)
  success : ∀ H s before args outputs after, Stores n before s → s.A ≠ s.B →
    entry.run (context H) args before = .ok (outputs, after) →
    ∃ code t answer, args = arguments n code ∧ Approves s (H code) t answer ∧
      outputs.map Prod.snd = [.bool answer] ∧ Stores n after t
  refusal : ∀ H s before args, Stores n before s → s.A ≠ s.B →
    (∀ code who, args = arguments n code → ¬ eligible s (H code) who) →
    EitherKeyRules.settled entry H (context H) args before = before

structure EarlierSource (n : Names) (contract : Contract) : Prop where
  interface : Interface n contract
  firstState : ∀ ctor, contract.constructor = some ctor → ∀ (H : CodeHash) (A B : Bytes32),
    let result := ctor.run (context H) [(n.hashA, A.value), (n.hashB, B.value)] contract.state
    (A = B → ∃ reason, result = .error reason) ∧
    (A ≠ B → ∃ made, result = .ok made ∧ Stores n made (start A B))
  calls : ∀ entry ∈ contract.entrypoints, EarlierCall n entry

structure EarlierRules (contract : Contract) (circuit : ArtifactBytes.Bytes) : Prop where
  source : ∃ n, EarlierSource n contract
  circuitRules : Exact (Runs circuit)
  historyRule : HistoryRule

theorem new_rules_suffice {n : Names} {contract : Contract} (rules : SourceRules n contract) :
    EarlierSource n contract where
  interface := rules.interface
  firstState ctor made H := rules.firstState ctor made H (context H)
  calls entry inside := ⟨fun H => rules.accepts entry inside H (context H),
    fun H => rules.success entry inside H (context H),
    fun H => rules.refusal entry inside H (context H)⟩

variable {H : CodeHash} {around : EvalContext} {s : State} {before after : LedgerState}
  {args outputs : EvalEnv} {code : Bytes32} {who : Owner}

theorem known (fits : eligible s (H code) who) :
    ((H code).bytes == s.A.bytes || (H code).bytes == s.B.bytes) = true := by
  cases who <;> simp [fits.1]

theorem unused (fits : eligible s (H code) who) :
    (((H code).bytes == s.A.bytes && (s.approvedA != true)) ||
      ((H code).bytes == s.B.bytes && (s.approvedB != true))) = true := by
  cases who <;> simp [fits.1, fits.2]

def noSender : Entrypoint := TwoCodeNoSender.entrypoints[0]'(by decide)

theorem no_sender_success (stores : Stores names before s) (apart : s.A ≠ s.B)
    (ran : noSender.run (within H (context H)) args before = .ok (outputs, after)) :
    ∃ code t answer, args = arguments names code ∧ Approves s (H code) t answer ∧
      outputs.map Prod.snd = [.bool answer] ∧ Stores names after t := by
  obtain ⟨bytes, rfl, fits⟩ := Entry.run_single (name := "code") (ty := .bytes 32) rfl ran
  obtain ⟨code, rfl⟩ := code_of fits
  have quiet := stores_quiet stores
  have kept := stores_written stores
  obtain ⟨_, _, storedA, storedB, flagA, flagB⟩ := stores
  simp only [names, Bytes32.value] at storedA storedB flagA flagB
  open_entry ran
  cases Except.ok.inj (checked_1_hash.symm.trans (hashed H (context H) code))
  obtain ⟨who, eligible_, marked⟩ := written_fits apart checked_2
  refine ⟨code, mark s who, released (mark s who), rfl, ⟨who, eligible_, rfl, rfl⟩, ?_, ?_⟩
  · rw [outputs_are, marked]
    rfl
  · rw [after_is, quiet, marked]
    exact kept _ _

theorem no_sender_runs (stores : Stores names before s) (fits : eligible s (H code) who) :
    ∃ result, noSender.run (within H (context H)) (arguments names code) before = .ok result := by
  have quiet := stores_quiet stores
  obtain ⟨_, _, storedA, storedB, flagA, flagB⟩ := stores
  simp only [names, Bytes32.value] at storedA storedB flagA flagB
  have digest := hashed H (context H) code
  have fitsA := fits_code (within H (context H)) s.A
  have fitsB := fits_code (within H (context H)) s.B
  have fitsCode := fits_code (within H (context H)) code
  have fitsHash := fits_code (within H (context H)) (H code)
  have good := known fits
  have open_ := unused fits
  rw [← quiet] at storedA storedB flagA flagB
  accept_entry

theorem no_sender_calls : EarlierCall names noSender := by
  have accepts : ∀ H s before args, Stores names before s → s.A ≠ s.B →
      ((∃ result, noSender.run (context H) args before = .ok result) ↔
        ∃ code who, args = arguments names code ∧ eligible s (H code) who) := by
    intro H s before args stores apart
    constructor
    · rintro ⟨⟨outputs, after⟩, ran⟩
      obtain ⟨code, _, _, given, ⟨who, fits, _⟩, _⟩ := no_sender_success stores apart ran
      exact ⟨code, who, given, fits⟩
    · rintro ⟨code, who, rfl, fits⟩
      exact no_sender_runs stores fits
  refine ⟨accepts, fun H s before args outputs after stores apart ran =>
    no_sender_success stores apart ran, ?_⟩
  intro H s before args stores apart closed
  change (match noSender.run (context H) args before with
    | .ok (_, after) => after
    | .error _ => before) = before
  split
  · rename_i ran
    obtain ⟨code, who, given, fits⟩ := (accepts H s before args stores apart).mp ⟨_, ran⟩
    exact absurd fits (closed code who given)
  · rfl

theorem no_sender_source : EarlierSource names TwoCodeNoSender where
  interface := by
    refine ⟨by decide, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> intro call inside <;>
      cases List.mem_singleton.mp inside
    · rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  firstState := by
    intro ctor made H
    cases made
    exact firstState setup rfl H (context H)
  calls := List.forall_mem_singleton.mpr no_sender_calls

def x : Bytes32 := ⟨List.replicate 32 0, by simp, by simp⟩
def y : Bytes32 := ⟨List.replicate 32 1, by simp, by simp⟩
theorem distinct : x ≠ y := fun same => absurd (congrArg Bytes32.bytes same) (by decide)

def first : LedgerState where
  cells := [("fingerprintA", x.value), ("fingerprintB", y.value),
    ("approvedA", .bool false), ("approvedB", .bool false)]

theorem first_stores : Stores names first (start x y) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def someone : EvalContext := {context id with caller := some (.user (List.replicate 32 7))}

theorem names_fixed {n : Names} (interface : Interface n TwoCodeNoSender) : n = names := by
  obtain ⟨a, b, flagA, flagB, hashA, hashB, code⟩ := n
  have state := interface.state
  have made := interface.constructor
  have given := interface.inputs _ List.mem_cons_self
  cases state
  cases made
  cases given
  rfl

theorem a_refused_sender {n : Names} : ¬ SourceRules n TwoCodeNoSender := by
  intro rules
  cases names_fixed rules.interface
  obtain ⟨_, ran⟩ := (rules.accepts noSender List.mem_cons_self id someone (start x y) first
    (arguments names x) first_stores distinct).mpr ⟨x, .a, rfl, rfl, rfl⟩
  have refused : (match noSender.run (within id someone) (arguments names x) first with
      | .error message => message == "state transition guard failed"
      | .ok _ => false) = true := by decide +kernel
  rw [ran] at refused
  cases refused

def moreReads : Entrypoint := TwoCodeMoreReads.entrypoints[0]'(by decide)

theorem more_reads_success : SourceSuccess names moreReads := by
  intro H around s before args outputs after stores apart ran
  obtain ⟨bytes, rfl, fits⟩ := Entry.run_single (name := "code") (ty := .bytes 32) rfl ran
  obtain ⟨code, rfl⟩ := code_of fits
  have quiet := stores_quiet stores
  have kept := stores_written stores
  obtain ⟨_, _, storedA, storedB, flagA, flagB⟩ := stores
  simp only [names, Bytes32.value] at storedA storedB flagA flagB
  open_entry ran
  cases Except.ok.inj (checked_1_hash.symm.trans (hashed H around code))
  obtain ⟨who, eligible_, marked⟩ := written_fits apart checked_2
  refine ⟨code, mark s who, released (mark s who), rfl, ⟨who, eligible_, rfl, rfl⟩, ?_, ?_⟩
  · rw [outputs_are, marked]
    rfl
  · rw [after_is, quiet, marked]
    exact kept _ _

theorem more_reads_runs (stores : Stores names before s) (fits : eligible s (H code) who) :
    ∃ result, moreReads.run (within H around) (arguments names code) before = .ok result := by
  have quiet := stores_quiet stores
  obtain ⟨_, _, storedA, storedB, flagA, flagB⟩ := stores
  simp only [names, Bytes32.value] at storedA storedB flagA flagB
  have digest := hashed H around code
  have fitsA := fits_code (within H around) s.A
  have fitsB := fits_code (within H around) s.B
  have fitsCode := fits_code (within H around) code
  have fitsHash := fits_code (within H around) (H code)
  have good := known fits
  have open_ := unused fits
  rw [← quiet] at storedA storedB flagA flagB
  accept_entry

theorem more_reads_accepts : SourceAccepts names moreReads := by
  intro H around s before args stores apart
  constructor
  · rintro ⟨⟨outputs, after⟩, ran⟩
    obtain ⟨code, _, _, given, ⟨who, fits, _⟩, _⟩ :=
      more_reads_success H around s before args outputs after stores apart ran
    exact ⟨code, who, given, fits⟩
  · rintro ⟨code, who, rfl, fits⟩
    exact more_reads_runs stores fits

theorem more_reads_refusal : SourceRefusal names moreReads := by
  intro H around s before args stores apart closed
  unfold EitherKeyRules.settled
  split
  · rename_i ran
    obtain ⟨code, who, given, fits⟩ :=
      (more_reads_accepts H around s before args stores apart).mp ⟨_, ran⟩
    exact absurd fits (closed code who given)
  · rfl

theorem more_reads_source : SourceRules names TwoCodeMoreReads where
  interface := by
    refine ⟨by decide, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> intro call inside <;>
      cases List.mem_singleton.mp inside
    · rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  firstState := by
    intro ctor made
    cases made
    exact firstState setup rfl
  accepts := List.forall_mem_singleton.mpr more_reads_accepts
  success := List.forall_mem_singleton.mpr more_reads_success
  refusal := List.forall_mem_singleton.mpr more_reads_refusal

run_cmd CellTrace.checkAxioms [``new_rules_suffice, ``no_sender_source, ``a_refused_sender,
  ``more_reads_source]

end TwoPersonEarlierRules
