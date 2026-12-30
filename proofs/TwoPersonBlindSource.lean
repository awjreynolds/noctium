import proofs.TwoPersonBlindState
import proofs.TwoPersonBlindApprove
import Noctium.Verification.EntryTactic
import Noctium.Verification.EntryAcceptTactic

namespace TwoPersonBlind
open CellTrace (code_of fits_code)
open TwoPersonRules
open EitherKeyRules (Bytes32 CodeHash settled within)
open Noctium.Verification
open Noctium (Constructor Effect Entrypoint EvalContext EvalEnv Expr LedgerState StateDecl Ty Value
  runEffectWithEnv runEffectsWithEnv_singleton runEffectsWithGuardsAndEnv updateAssoc)

theorem only {call : Entrypoint} (inside : call ∈ TwoCodeRelease.entrypoints) :
    call = approve := List.mem_singleton.mp inside

theorem interface : Interface names TwoCodeRelease where
  distinct := by decide
  state := rfl
  «constructor» := rfl
  exports := rfl
  inputs := by intro call inside; cases only inside; rfl
  promoted := by intro call inside; cases only inside; exact ⟨rfl, rfl⟩
  returns := by intro call inside; cases only inside; exact ⟨rfl, rfl, rfl, rfl⟩

theorem success : SourceSuccess names approve := by
  intro H around s before args outputs after stores apart ran
  obtain ⟨bytes, rfl, fits⟩ := Entry.run_single (name := "code") (ty := .bytes 32) rfl ran
  obtain ⟨code, rfl⟩ := code_of fits
  have quiet := stores_quiet stores
  have kept := stores_written stores
  obtain ⟨_, _, storedA, storedB, flagA, flagB⟩ := stores
  simp only [names, Bytes32.value] at storedA storedB flagA flagB
  have _reuse : (approve.effects.filter fun
      | .require _ => Bool.true
      | _ => Bool.false).length = 2 := by
    first | rfl | fail "approval requires the membership and reuse assertions"
  open_entry ran
  cases Except.ok.inj (checked_1_hash.symm.trans (hashed H around code))
  obtain ⟨who, eligible_, marked⟩ := written_fits apart checked_2
  refine ⟨code, mark s who, released (mark s who), rfl, ⟨who, eligible_, rfl, rfl⟩, ?_, ?_⟩
  · rw [outputs_are, marked]
    first | rfl | fail "release needs both approvals, including earlier approval"
  · rw [after_is, quiet, marked]
    first | exact kept _ _ | fail "write lost an earlier approval"

theorem accepted (H : CodeHash) (around : EvalContext) (s : State) (before : LedgerState) (code : Bytes32)
    (stores : Stores names before s) (who : Owner) (fits : eligible s (H code) who) :
    ∃ result, approve.run (within H around) (arguments names code) before = .ok result := by
  have quiet := stores_quiet stores
  obtain ⟨_, _, storedA, storedB, flagA, flagB⟩ := stores
  simp only [names, Bytes32.value] at storedA storedB flagA flagB
  have digest := hashed H around code
  have fitsA := fits_code (within H around) s.A
  have fitsB := fits_code (within H around) s.B
  have fitsCode := fits_code (within H around) code
  have fitsHash := fits_code (within H around) (H code)
  have good : ((H code).bytes == s.A.bytes || (H code).bytes == s.B.bytes) = Bool.true := by
    cases who <;> simp [fits.1]
  have open_ : (((H code).bytes == s.A.bytes && (s.approvedA != Bool.true)) ||
      ((H code).bytes == s.B.bytes && (s.approvedB != Bool.true))) = Bool.true := by
    cases who <;> simp [fits.1, fits.2]
  rw [← quiet] at storedA storedB flagA flagB
  accept_entry

theorem accepts : SourceAccepts names approve := by
  intro H around s before args stores apart
  refine ⟨fun ⟨result, ran⟩ => ?_, fun ⟨code, who, same, fits⟩ => ?_⟩
  · obtain ⟨code, _, _, same, ⟨who, fits, _⟩, _⟩ :=
      success H around s before args result.1 result.2 stores apart ran
    exact ⟨code, who, same, fits⟩
  · rw [same]
    exact accepted H around s before code stores who fits

theorem refusal : SourceRefusal names approve := by
  intro H around s before args stores apart none_
  unfold settled
  cases ran : approve.run (within H around) args before with
  | error => rfl
  | ok result =>
    obtain ⟨code, who, same, fits⟩ := (accepts H around s before args stores apart).mp ⟨result, ran⟩
    exact absurd fits (none_ code who same)

def setup : Constructor := TwoCodeRelease.constructor.get rfl

theorem firstState : FirstState names TwoCodeRelease := by
  intro ctor is H around A B
  obtain rfl : setup = ctor := Option.some.inj is
  have fitsA := fits_code (within H around) A
  have fitsB := fits_code (within H around) B
  have _assertion : setup.actions.length = 1 := by
    first | rfl | fail "constructor must reject equal fingerprints"
  have checked (state : LedgerState) : setup.runActions (within H around)
      [("codeHashA", A.value), ("codeHashB", B.value)] TwoCodeRelease.state state = _ :=
    Entry.actions_require (good := (A.bytes == B.bytes) != Bool.true) rfl rfl rfl rfl (by accept_value)
  change (A = B → ∃ reason, setup.run (within H around) [("codeHashA", A.value), ("codeHashB", B.value)]
    TwoCodeRelease.state = .error reason) ∧ _
  refine ⟨fun same => ?_, fun apart => ?_⟩
  · cases ran : setup.run (within H around) [("codeHashA", A.value), ("codeHashB", B.value)]
        TwoCodeRelease.state with
    | error reason => exact ⟨reason, rfl⟩
    | ok made =>
      obtain ⟨_, _, _, _, _, acted⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
      rw [checked, same] at acted
      simp at acted
  · apply Exists.intro
    apply And.intro
    case left =>
      have good : ((A.bytes == B.bytes) != Bool.true) = Bool.true := by
        simp [same_code, apart]
      accept_constructor
    case right => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sourceRules : SourceRules names TwoCodeRelease where
  interface := interface
  firstState := firstState
  accepts := by intro call inside; cases only inside; exact accepts
  success := by intro call inside; cases only inside; exact success
  refusal := by intro call inside; cases only inside; exact refusal

end TwoPersonBlind
