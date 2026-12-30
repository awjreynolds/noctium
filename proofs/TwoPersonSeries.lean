import proofs.TwoPersonRules

namespace TwoPersonRules

open Noctium (Entrypoint)
open Noctium.Verification.NativeRelation (Hash bit)
open EitherKeyRules (Bytes32 CodeHash within secretTape View Run)

def fingerprints (H : CodeHash) (history : List (Bytes32 × Bool)) : List (Bytes32 × Bool) :=
  history.map fun event => (H event.1, event.2)

variable {A B : Bytes32} {H : CodeHash} {history : List (Bytes32 × Bool)} {s : State}

theorem flags (calls : Series H A B history s) :
    A ≠ B ∧ s.A = A ∧ s.B = B ∧
      (s.approvedA = true ↔ (A, true) ∈ fingerprints H history) ∧
      (s.approvedB = true ↔ (B, true) ∈ fingerprints H history) := by
  induction calls with
  | initial installed =>
    obtain ⟨ne, rfl⟩ := installed
    simp [start, ne, fingerprints]
  | refused code _ _ ih => simpa [fingerprints] using ih
  | accepted code _ step ih =>
    obtain ⟨ne, ha, hb, a, b⟩ := ih
    obtain ⟨who, ok, rfl, _⟩ := step
    unfold fingerprints at a b
    cases who with
    | a =>
      have eq : H code = A := (show H code = _ from ok.1).trans ha
      simp [fingerprints, mark, eq, ha, hb, ne, Ne.symm ne, b]
    | b =>
      have eq : H code = B := (show H code = _ from ok.1).trans hb
      simp [fingerprints, mark, eq, ha, hb, ne, a]

theorem release_iff_both_accepted (calls : Series H A B history s) :
    released s = true ↔ (A, true) ∈ fingerprints H history ∧ (B, true) ∈ fingerprints H history := by
  obtain ⟨_, _, _, a, b⟩ := flags calls
  simp only [released, Bool.and_eq_true, a, b]

theorem two_different_codes : HistoryRule := by
  intro H A B history s calls
  rw [release_iff_both_accepted calls]
  simp only [fingerprints, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a, u⟩, left, ha, hu⟩, ⟨⟨b, v⟩, right, hb, hv⟩⟩
    change u = true at hu
    change v = true at hv
    subst u v
    refine ⟨a, b, ?_, left, right, ha, hb⟩
    intro same
    exact (flags calls).1 (ha.symm.trans ((congrArg H same).trans hb))
  · rintro ⟨a, b, _, left, right, ha, hb⟩
    exact ⟨⟨(a, true), left, ha, rfl⟩, ⟨(b, true), right, hb, rfl⟩⟩

theorem one_code_never_releases (calls : Series H A B history s) (code : Bytes32)
    (only : ∀ digest, (digest, true) ∈ fingerprints H history → digest = H code) : released s = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a, b⟩ := (release_iff_both_accepted calls).mp yes
  exact (flags calls).1 ((only A a).trans (only B b).symm)

theorem circuit_extends {runs : Behaviour} (rules : Exact runs) (calls : Series H A B history s)
    {hash : Hash} {run : Run} (ran : runs H hash s run) :
    ∃ code t, run.secrets = secretTape code ∧ run.final = machine t ∧
      run.returned = [bit (released t)] ∧ Series H A B ((code, true) :: history) t := by
  obtain ⟨ne, ha, hb, _⟩ := flags calls
  obtain ⟨view, fixed⟩ := rules H
  obtain ⟨code, who, ok, rfl⟩ := (fixed hash s run (by rwa [ha, hb])).mp ran
  exact ⟨code, mark s who, rfl, rfl, rfl,
    .accepted code calls (answer := released (mark s who)) ⟨who, ok, rfl, rfl⟩⟩

theorem source_extends {n : Names} {entry : Entrypoint} (rules : SourceSuccess n entry)
    (calls : Series H A B history s) {before args outputs after} (stores : Stores n before s)
    {around} (ran : entry.run (within H around) args before = .ok (outputs, after)) :
    ∃ code t, args = arguments n code ∧ Stores n after t ∧
      outputs.map Prod.snd = [.bool (released t)] ∧ Series H A B ((code, true) :: history) t := by
  obtain ⟨ne, ha, hb, _⟩ := flags calls
  obtain ⟨code, t, answer, given, step, out, stored⟩ :=
    rules _ _ _ _ _ _ _ stores (by rwa [ha, hb]) ran
  have next := Series.accepted code calls step
  obtain ⟨_, _, _, rfl⟩ := step
  exact ⟨code, t, given, stored, out, next⟩

theorem circuit_refused {runs : Behaviour} (rules : Exact runs) (calls : Series H A B history s)
    (hash : Hash) (code : Bytes32)
    (refusal : ∀ run, run.secrets = secretTape code → ¬ runs H hash s run) :
    Series H A B ((code, false) :: history) s := by
  obtain ⟨ne, ha, hb, _⟩ := flags calls
  obtain ⟨view, fixed⟩ := rules H
  refine .refused code calls fun who ok => ?_
  exact refusal ⟨secretTape code, machine (mark s who), [bit (released (mark s who))],
    view s who⟩ rfl ((fixed hash s _ (by rwa [ha, hb])).mpr ⟨code, who, ok, rfl⟩)

theorem source_refused {n : Names} {entry : Entrypoint} (rules : SourceAccepts n entry)
    (calls : Series H A B history s) {before} (stores : Stores n before s)
    (code : Bytes32) {around} (refusal : ¬ ∃ result,
      entry.run (within H around) (arguments n code) before = .ok result) :
    Series H A B ((code, false) :: history) s := by
  obtain ⟨ne, ha, hb, _⟩ := flags calls
  exact .refused code calls fun who ok =>
    refusal ((rules H around s before _ stores (by rwa [ha, hb])).mpr ⟨code, who, rfl, ok⟩)

end TwoPersonRules
