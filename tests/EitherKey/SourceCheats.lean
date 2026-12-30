import proofs.EitherKeySource
import tests.EitherKey.OnlyA
import tests.EitherKey.Repeat

namespace EitherKeySourceCheats

open EitherKeyRules EitherKeySource
open Noctium (EvalContext LedgerState)
open Noctium.Verification.Entry

def filled (byte : Nat) (small : byte < 256) : Bytes32 where
  bytes := List.replicate 32 byte
  length := List.length_replicate
  small inside member := by rw [List.eq_of_mem_replicate member]; exact small

def codeA := filled 1 (by decide)
def codeB := filled 2 (by decide)

def H : CodeHash := id

def running : Switch := .first (H codeA) (H codeB)

def cellsOf (s : Switch) : LedgerState where
  cells := [("A", s.A.value), ("B", s.B.value), ("stopped", .bool s.stopped)]

theorem stored (s : Switch) : Stores (cellsOf s) s := ⟨rfl, rfl, rfl⟩

variable (around : EvalContext)

def onlyA := EitherKeyOnlyA.entrypoints[0]'(by decide)

theorem only_a_refuses_b : Opens H running codeB ∧
    ¬ ∃ result, onlyA.run (within H around) (arguments codeB) (cellsOf running) = .ok result := by
  refine ⟨⟨rfl, .inr rfl⟩, fun ⟨⟨outputs, after⟩, ran⟩ => ?_⟩
  obtain ⟨A, B, stopped⟩ := stored running
  simp only [Bytes32.value] at A B
  open_entry ran
  cases ref_here code_given
  cases Except.ok.inj ((hashes H around codeB).symm.trans checked_2_hash)

theorem only_a_breaks_accepts : ¬ SourceAccepts onlyA := fun rule =>
  let refused := only_a_refuses_b (context H)
  refused.2 ((rule _ _ _ _ _ (stored running)).mpr ⟨codeB, rfl, refused.1⟩)

def again := EitherKeyRepeat.entrypoints[0]'(by decide)

theorem again_runs {s : Switch} {code : Bytes32} {before : LedgerState}
    (stores : Stores before s) (either : H code = s.A ∨ H code = s.B) :
    ∃ outputs after, again.run (within H around) (arguments code) before = .ok (outputs, after) ∧
      Stores after s.stop := by
  obtain ⟨A, B, stopped⟩ := stores
  have accepted : ∃ result, again.run (within H around) (arguments code) before = .ok result := by
    have rangeA := fits H around s.A
    have rangeB := fits H around s.B
    have rangeCode := fits H around code
    have rangeHash := fits H around (H code)
    have digest := hashes H around code
    have right_code := matches_key either
    accept_entry
  obtain ⟨⟨outputs, after⟩, ran⟩ := accepted
  refine ⟨outputs, after, ran, ?_⟩
  open_entry ran
  subst after_is
  exact ⟨by simpa [Switch.stop] using A, by simpa [Switch.stop] using B, by simp [Switch.stop]⟩

theorem repeat_accepts_b_after_a : ∃ outputs once result,
    again.run (within H around) (arguments codeA) (cellsOf running) = .ok (outputs, once) ∧
      Stores once running.stop ∧ ¬ Opens H running.stop codeB ∧
      again.run (within H around) (arguments codeB) once = .ok result := by
  obtain ⟨outputs, once, first, stores⟩ := again_runs around (stored running) (code := codeA) (.inl rfl)
  obtain ⟨more, twice, second, _⟩ := again_runs around stores (code := codeB) (.inr rfl)
  exact ⟨outputs, once, _, first, stores, nofun, second⟩

theorem repeat_breaks_accepts : ¬ SourceAccepts again := fun rule => by
  obtain ⟨_, once, result, _, stores, closed, second⟩ := repeat_accepts_b_after_a (context H)
  obtain ⟨code, given, opens⟩ := (rule _ _ _ _ _ stores).mp ⟨result, second⟩
  cases opens.1

theorem cheats_fail : ¬ SourceRules EitherKeyOnlyA ∧ ¬ SourceRules EitherKeyRepeat :=
  ⟨fun rules => only_a_breaks_accepts (rules.accepts _ List.mem_cons_self),
    fun rules => repeat_breaks_accepts (rules.accepts _ List.mem_cons_self)⟩

run_cmd do
  for root in [``only_a_refuses_b, ``only_a_breaks_accepts, ``repeat_accepts_b_after_a,
      ``repeat_breaks_accepts, ``cheats_fail] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeySourceCheats
