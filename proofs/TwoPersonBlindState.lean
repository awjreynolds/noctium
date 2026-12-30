import proofs.TwoPersonRules
import Noctium.Verification.EntryAccept

namespace TwoPersonBlind
open TwoPersonRules
open EitherKeyRules (Bytes32 CodeHash context settled bytesCell flagCell secretTape View viewOf Run)
open Noctium.Verification
open Noctium (Constructor Effect Entrypoint EvalContext EvalEnv Expr LedgerState StateDecl Ty Value
  runEffectWithEnv runEffectsWithEnv_singleton runEffectsWithGuardsAndEnv updateAssoc)

def names : Names := ⟨"fingerprintA", "fingerprintB", "approvedA", "approvedB", "codeHashA",
  "codeHashB", "code"⟩

def cellNames : List String := ["fingerprintA", "fingerprintB", "approvedA", "approvedB"]

variable {H : CodeHash} {s : State} {before after : LedgerState}

theorem hashed (H : CodeHash) (code : Bytes32) :
    (context H).persistentHash32 code.bytes = .ok (H code).bytes :=
  dite_eq_left ⟨code.length, code.small⟩

theorem fits_code (H : CodeHash) (code : Bytes32) :
    Entry.Fits (context H) (.bytes 32) code.bytes :=
  Entry.fits_bytes.mpr ⟨code.length, fun byte inside => Nat.le_of_lt_succ (code.small byte inside)⟩

theorem code_of {bytes : List Nat} (fits : Entry.Fits (context H) (.bytes 32) bytes) :
    ∃ code : Bytes32, code.bytes = bytes :=
  have good := Entry.fits_bytes.mp fits
  ⟨⟨bytes, good.1, fun byte inside => Nat.lt_succ_of_le (good.2 byte inside)⟩, rfl⟩

theorem same_code {a b : Bytes32} : a.bytes = b.bytes ↔ a = b :=
  ⟨Bytes32.ext, congrArg _⟩

theorem stores_present (stores : Stores names before s) :
    ∀ name ∈ cellNames, (before.cells.lookup name).isSome = true := by
  obtain ⟨_, _, a, b, flagA, flagB⟩ := stores
  simp only [names] at a b flagA flagB
  intro name inside
  simp only [cellNames, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl <;> simp only [a, b, flagA, flagB, Option.isSome_some]

theorem stores_quiet (stores : Stores names before s) : before.resetCallEffects = before := by
  rw [stores.2.1]
  rfl

theorem stores_written (stores : Stores names before s) (x y : Bool) :
    Stores names (Entry.setCell (Entry.setCell before "approvedA" (.bool x)) "approvedB" (.bool y))
      ⟨s.A, s.B, x, y⟩ := by
  have once := stores_present stores
  obtain ⟨four, pure_, a, b, _, _⟩ := stores
  have distinct : cellNames.Nodup := by decide
  have first := Entry.updated_length (value := Value.bool x) (key := "approvedA") distinct once
    (by decide) four
  have twice : ∀ name ∈ cellNames,
      ((updateAssoc "approvedA" (Value.bool x) before.cells).lookup name).isSome = true := by
    intro name inside
    rw [Entry.lookup_update]
    split
    · rfl
    · exact once name inside
  have second := Entry.updated_length (value := Value.bool y) (key := "approvedB") distinct twice
    (by decide) (first.trans four)
  simp only [names] at a b ⊢
  refine ⟨second.trans (first.trans four), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pure_]
    rfl
  all_goals simp [Entry.setCell, Entry.lookup_update, a, b]

theorem written_fits {digest : Bytes32} (apart : s.A ≠ s.B)
    (open_ : digest.bytes = s.A.bytes ∧ s.approvedA = false ∨
      digest.bytes = s.B.bytes ∧ s.approvedB = false) :
    ∃ who, eligible s digest who ∧ mark s who = ⟨s.A, s.B,
      s.approvedA || digest.bytes == s.A.bytes && s.approvedA != true,
      s.approvedB || digest.bytes == s.B.bytes && s.approvedB != true⟩ := by
  obtain ⟨A, B, usedA, usedB⟩ := s
  rcases open_ with ⟨same, unused⟩ | ⟨same, unused⟩ <;> cases same_code.mp same <;>
    simp only at unused apart <;> subst unused
  · exact ⟨.a, ⟨rfl, rfl⟩, by simp [mark, same_code, apart]⟩
  · exact ⟨.b, ⟨rfl, rfl⟩, by simp [mark, same_code, Ne.symm apart]⟩

end TwoPersonBlind
