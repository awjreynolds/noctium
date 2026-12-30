import proofs.TwoPersonRules

namespace TwoPersonRules

open Noctium (Entrypoint)
open Noctium.Verification.NativeRelation (Hash bit)
open EitherKeyRules (Bytes32 CodeHash context secretTape View Run)

theorem persistentHash32 (H : CodeHash) (code : Bytes32) :
    (context H).persistentHash32 code.bytes = .ok (H code).bytes :=
  dite_eq_left (show code.bytes.length = 32 ∧ ∀ byte ∈ code.bytes, byte < 256 from
    ⟨code.length, code.small⟩)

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
    (ran : entry.run (context H) args before = .ok (outputs, after)) :
    ∃ code t, args = arguments n code ∧ Stores n after t ∧
      outputs.map Prod.snd = [.bool (released t)] ∧ Series H A B ((code, true) :: history) t := by
  obtain ⟨ne, ha, hb, _⟩ := flags calls
  obtain ⟨code, t, answer, given, step, out, stored⟩ :=
    rules _ _ _ _ _ _ stores (by rwa [ha, hb]) ran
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
    (code : Bytes32) (refusal : ¬ ∃ result,
      entry.run (context H) (arguments n code) before = .ok result) :
    Series H A B ((code, false) :: history) s := by
  obtain ⟨ne, ha, hb, _⟩ := flags calls
  exact .refused code calls fun who ok =>
    refusal ((rules H s before _ stores (by rwa [ha, hb])).mpr ⟨code, who, rfl, ok⟩)

namespace Models

structure Model where
  install : Bytes32 → Bytes32 → State → Prop
  accept : State → Bytes32 → Owner → Prop
  write : State → Owner → State
  reply : State → Owner → Bool
  release : State → Bool
  observe : State → Owner → Bytes32 → View

def Model.runs (m : Model) : Behaviour := fun H _ s run =>
  ∃ code who, m.accept s (H code) who ∧
    run = ⟨secretTape code, machine (m.write s who), [bit (m.reply s who)], m.observe s who code⟩

structure Conforms (m : Model) : Prop where
  installation : ∀ A B s, m.install A B s ↔ Installs A B s
  acceptance : ∀ s d who, s.A ≠ s.B → (m.accept s d who ↔ eligible s d who)
  update : ∀ s d who, s.A ≠ s.B → eligible s d who → m.write s who = mark s who
  answer : ∀ s d who, s.A ≠ s.B → eligible s d who → m.reply s who = released (mark s who)
  historyRule : ∀ {H A B history s}, Series H A B history s →
    (m.release s = true ↔ (A, true) ∈ fingerprints H history ∧ (B, true) ∈ fingerprints H history)
  exactRuns : Exact m.runs

def record (_ : State) (who : Owner) : View := ⟨[], [bit (who == .a)]⟩

def good : Model where
  install := Installs
  accept := eligible
  write := mark
  reply := fun s who => released (mark s who)
  release := released
  observe := fun s who _ => record s who

theorem possible : Conforms good where
  installation := by intros; rfl
  acceptance := by intros; rfl
  update := by intros; rfl
  answer := by intros; rfl
  historyRule := release_iff_both_accepted
  exactRuns := fun _ => ⟨record, by intros; rfl⟩

private def x : Bytes32 := ⟨List.replicate 32 0, by simp, by simp⟩
private def y : Bytes32 := ⟨List.replicate 32 1, by simp, by simp⟩
private theorem distinct : x ≠ y := fun eq => absurd (congrArg Bytes32.bytes eq) (by decide)

private theorem firstA : eligible (start x y) x .a := ⟨rfl, rfl⟩

private theorem once : Series id x y [(x, true)] (mark (start x y) .a) :=
  .accepted (s := start x y) x (.initial ⟨distinct, rfl⟩) (answer := false) ⟨.a, firstA, rfl, rfl⟩

theorem rejects_refusing_first : ¬ Series id x y [(x, false)] (start x y) := by
  intro calls
  cases calls
  have refused : ∀ who, ¬ eligible (start x y) (id x) who := by assumption
  exact refused .a firstA

def eitherEnough : Model := {good with release := fun s => s.approvedA || s.approvedB}

theorem rejects_or : ¬ Conforms eitherEnough := by
  intro ok
  have b := ((ok.historyRule once).mp rfl).2
  simp [fingerprints, Ne.symm distinct] at b

def noReplayCheck : Model := {good with accept := fun s d who =>
  match who with
  | .a => d = s.A
  | .b => d = s.B}

theorem rejects_repeat : ¬ Conforms noReplayCheck := by
  intro ok
  have h := (ok.acceptance (mark (start x y) .a) x .a distinct).mp rfl
  cases h.2

def wrongOwner : Model := {good with write := fun s _ => mark s .b}

theorem rejects_swap : ¬ Conforms wrongOwner := by
  intro ok
  have h := congrArg State.approvedA (ok.update _ _ _ distinct firstA)
  cases h

def allowEqual : Model := {good with install := fun a b s => s = start a b}

theorem rejects_equal : ¬ Conforms allowEqual := by
  intro ok
  exact ((ok.installation x x (start x x)).mp rfl).1 rfl

def alwaysFalse : Model := {good with reply := fun _ _ => false}

theorem rejects_false : ¬ Conforms alwaysFalse := by
  intro ok
  have h := ok.answer (mark (start x y) .a) y .b distinct ⟨rfl, rfl⟩
  cases h

def doubleCredit : Model := {good with write := fun s _ => mark (mark s .a) .b}

theorem rejects_double : ¬ Conforms doubleCredit := by
  intro ok
  have h := congrArg State.approvedB (ok.update _ _ _ distinct firstA)
  cases h

def firstOnly : Model :=
  {good with accept := fun s d who => eligible s d who ∧ s.approvedA = false ∧ s.approvedB = false}

theorem rejects_missing_second : ¬ Conforms firstOnly := by
  intro ok
  have h := (ok.acceptance (mark (start x y) .a) y .b distinct).mpr ⟨rfl, rfl⟩
  cases h.2.1

def extraDisclosure : Model := {good with observe := fun _ _ code => ⟨[], secretTape code⟩}

theorem rejects_disclosure : ¬ Conforms extraDisclosure := by
  intro ok
  obtain ⟨view, fixed⟩ := ok.exactRuns (fun _ => x)
  have shared (code : Bytes32) : secretTape code = (view (start x y) .a).fields := by
    let run : Run := ⟨secretTape code, machine (mark (start x y) .a), [bit false],
      ⟨[], secretTape code⟩⟩
    have ran : extraDisclosure.runs (fun _ => x) (fun _ => bit false) (start x y) run :=
      ⟨code, .a, firstA, rfl⟩
    obtain ⟨_, who, eligibleWho, eq⟩ := (fixed _ _ _ distinct).mp ran
    cases who with
    | a => exact congrArg (fun r : Run => r.view.fields) eq
    | b => exact False.elim (distinct eligibleWho.1)
  exact absurd ((shared x).trans (shared y).symm) (by decide)

end Models
end TwoPersonRules
