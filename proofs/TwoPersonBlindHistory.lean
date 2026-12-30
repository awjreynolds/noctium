import proofs.TwoPersonRules

namespace TwoPersonBlind
open TwoPersonRules
open EitherKeyRules (Bytes32 CodeHash context settled bytesCell flagCell secretTape View viewOf Run)

variable {H : CodeHash} {A B : Bytes32} {history : List (Bytes32 × Bool)} {s : State}

structure Kept (H : CodeHash) (A B : Bytes32) (history : List (Bytes32 × Bool))
    (s : State) : Prop where
  apart : A ≠ B
  first : s.A = A
  second : s.B = B
  usedA : s.approvedA = true ↔ ∃ a, (a, true) ∈ history ∧ H a = A
  usedB : s.approvedB = true ↔ ∃ b, (b, true) ∈ history ∧ H b = B

theorem kept (series : Series H A B history s) : Kept H A B history s := by
  induction series with
  | initial installs =>
    obtain ⟨apart, rfl⟩ := installs
    exact ⟨apart, rfl, rfl, by simp [start], by simp [start]⟩
  | refused code _ _ ih =>
    exact ⟨ih.apart, ih.first, ih.second, by simpa using ih.usedA, by simpa using ih.usedB⟩
  | accepted code _ approves ih =>
    obtain ⟨apart, first, second, usedA, usedB⟩ := ih
    obtain ⟨who, fits, rfl, _⟩ := approves
    cases who with
    | a =>
      have is : H code = A := fits.1.trans first
      refine ⟨apart, first, second, iff_of_true rfl ⟨code, List.mem_cons_self, is⟩, ?_⟩
      refine usedB.trans ⟨fun ⟨b, inside, same⟩ => ⟨b, List.mem_cons_of_mem _ inside, same⟩, ?_⟩
      rintro ⟨b, inside, same⟩
      rcases List.mem_cons.mp inside with here | inside
      · cases here; exact absurd (is.symm.trans same) apart
      · exact ⟨b, inside, same⟩
    | b =>
      have is : H code = B := fits.1.trans second
      refine ⟨apart, first, second, ?_, iff_of_true rfl ⟨code, List.mem_cons_self, is⟩⟩
      refine usedA.trans ⟨fun ⟨a, inside, same⟩ => ⟨a, List.mem_cons_of_mem _ inside, same⟩, ?_⟩
      rintro ⟨a, inside, same⟩
      rcases List.mem_cons.mp inside with here | inside
      · cases here; exact absurd (same.symm.trans is) apart
      · exact ⟨a, inside, same⟩

theorem historyRule : HistoryRule := by
  intro H A B history s series
  have held := kept series
  rw [released, Bool.and_eq_true, held.usedA, held.usedB]
  constructor
  · rintro ⟨⟨a, usedA, isA⟩, b, usedB, isB⟩
    exact ⟨a, b, fun same => held.apart (by rw [← isA, ← isB, same]), usedA, usedB, isA, isB⟩
  · rintro ⟨a, b, _, usedA, usedB, isA, isB⟩
    exact ⟨⟨a, usedA, isA⟩, b, usedB, isB⟩

end TwoPersonBlind
