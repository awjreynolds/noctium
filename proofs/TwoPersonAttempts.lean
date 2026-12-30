import proofs.TwoPersonCalls

namespace TwoPersonRules

open Noctium (Contract EvalEnv LedgerState Value)
open Noctium.Verification.ArtifactBytes (Bytes)
open Noctium.Verification.NativeRelation (Hash Scalar bit)
open Noctium.EffectCall (Machine)
open EitherKeyRules (Bytes32 CodeHash within Run secretTape)

variable {n : Names} {c : Contract} {H : CodeHash} {A B : Bytes32} {bytes : Bytes}

def BothAccepted (H : CodeHash) (A B : Bytes32) (history : List (Bytes32 × Bool)) : Prop :=
  ∃ a b, a ≠ b ∧ (a, true) ∈ history ∧ (b, true) ∈ history ∧ H a = A ∧ H b = B

inductive Follows (H : CodeHash) (A B : Bytes32) {α β : Type} (input : Bytes32 → α)
    (answer : Bool → β) : List (α × Option β) → List (Bytes32 × Bool) → State → Prop where
  | initial {s} : Installs A B s → Follows H A B input answer [] [] s
  | malformed {events history s} (sent : α) : Follows H A B input answer events history s →
      (∀ code, sent ≠ input code) → Follows H A B input answer ((sent, none) :: events) history s
  | refused {events history s} (code : Bytes32) : Follows H A B input answer events history s →
      (∀ who, ¬ eligible s (H code) who) →
      Follows H A B input answer ((input code, none) :: events) ((code, false) :: history) s
  | accepted {events history s who} (code : Bytes32) (released_ : Bool) :
      Follows H A B input answer events history s → eligible s (H code) who →
      (released_ = true ↔ BothAccepted H A B ((code, true) :: history)) →
      Follows H A B input answer ((input code, some (answer released_)) :: events)
        ((code, true) :: history) (mark s who)

theorem Follows.series {α β : Type} {input : Bytes32 → α} {answer : Bool → β}
    {events history s} (follows : Follows H A B input answer events history s) :
    Series H A B history s := by
  induction follows with
  | initial installed => exact .initial installed
  | malformed _ _ _ ih => exact ih
  | refused code _ none_ ih => exact .refused code ih none_
  | accepted code _ _ fits _ ih => exact .accepted code ih ⟨_, fits, rfl, rfl⟩

theorem Follows.next {α β : Type} {input : Bytes32 → α} {answer : Bool → β} {events history s who}
    (follows : Follows H A B input answer events history s) (code : Bytes32)
    (fits : eligible s (H code) who) :
    Follows H A B input answer ((input code, some (answer (released (mark s who)))) :: events)
      ((code, true) :: history) (mark s who) :=
  .accepted code _ follows fits
    (two_different_codes (.accepted code follows.series ⟨who, fits, rfl, rfl⟩))

theorem Follows.released_iff {α β : Type} {input : Bytes32 → α} {answer : Bool → β}
    {events history s} (follows : Follows H A B input answer events history s) :
    released s = true ↔ BothAccepted H A B history := two_different_codes follows.series

inductive SourceAttempts (n : Names) (c : Contract) (H : CodeHash) (A B : Bytes32) :
    List (EvalEnv × Option (List Value)) → LedgerState → Prop where
  | initial {made} : Constructed n c H A B made → SourceAttempts n c H A B [] made
  | accepted {events before call around args outputs after} : SourceAttempts n c H A B events before →
      call ∈ c.entrypoints → call.run (within H around) args before = .ok (outputs, after) →
      SourceAttempts n c H A B ((args, some (outputs.map Prod.snd)) :: events) after
  | refused {events before call around args reason} : SourceAttempts n c H A B events before →
      call ∈ c.entrypoints → call.run (within H around) args before = .error reason →
      SourceAttempts n c H A B ((args, none) :: events) before

theorem SourceAttempts.follows {events after} (calls : SourceAttempts n c H A B events after)
    (rules : SourceRules n c) :
    ∃ history s, Stores n after s ∧
      Follows H A B (arguments n) (fun released_ => [.bool released_]) events history s := by
  induction calls with
  | initial built =>
    obtain ⟨stored, first⟩ := built.initial rules.firstState
    cases first with
    | initial installed => exact ⟨[], _, stored, .initial installed⟩
  | accepted _ inside ran ih =>
    obtain ⟨history, s, stores, follows⟩ := ih
    obtain ⟨ne, ha, hb, _⟩ := flags follows.series
    obtain ⟨code, t, value, rfl, ⟨who, fits, rfl, rfl⟩, told, stored⟩ :=
      rules.success _ inside H _ s _ _ _ _ stores (by rwa [ha, hb]) ran
    rw [told]
    exact ⟨_, _, stored, follows.next code fits⟩
  | @refused _ before call around args reason _ inside ran ih =>
    obtain ⟨history, s, stores, follows⟩ := ih
    obtain ⟨ne, ha, hb, _⟩ := flags follows.series
    by_cases formed : ∃ code, args = arguments n code
    · obtain ⟨code, rfl⟩ := formed
      refine ⟨_, s, stores, .refused code follows fun who fits => ?_⟩
      obtain ⟨_, ok⟩ := (rules.accepts _ inside H around s before _ stores (by rwa [ha, hb])).mpr
        ⟨code, who, rfl, fits⟩
      rw [ran] at ok
      contradiction
    · exact ⟨history, s, stores, .malformed args follows fun code same => formed ⟨code, same⟩⟩

inductive CircuitAttempts (n : Names) (c : Contract) (bytes : Bytes) (H : CodeHash)
    (A B : Bytes32) : List (List Scalar × Option (List Scalar)) → Machine → Prop where
  | initial {made} : Constructed n c H A B made →
      CircuitAttempts n c bytes H A B [] (machine (start A B))
  | accepted {events s run} (hash : Hash) : CircuitAttempts n c bytes H A B events (machine s) →
      Runs bytes H hash s run →
      CircuitAttempts n c bytes H A B ((run.secrets, some run.returned) :: events) run.final
  | refused {events s tape} (hash : Hash) : CircuitAttempts n c bytes H A B events (machine s) →
      (∀ run, run.secrets = tape → ¬ Runs bytes H hash s run) →
      CircuitAttempts n c bytes H A B ((tape, none) :: events) (machine s)

theorem runs_same_machine {s t : State} (same : machine s = machine t) {hash : Hash} {run : Run} :
    Runs bytes H hash s run ↔ Runs bytes H hash t run := by
  unfold Runs
  rw [same]

theorem CircuitAttempts.follows {events final}
    (calls : CircuitAttempts n c bytes H A B events final) (first : FirstState n c)
    (rules : Exact (Runs bytes)) :
    ∃ history s, final = machine s ∧
      Follows H A B secretTape (fun released_ => [bit released_]) events history s := by
  obtain ⟨view, fixed⟩ := rules H
  induction calls with
  | initial built =>
    cases (built.initial first).2 with
    | initial installed => exact ⟨[], _, rfl, .initial installed⟩
  | @accepted _ _ run hash _ ran ih =>
    obtain ⟨history, s, same, follows⟩ := ih
    obtain ⟨ne, ha, hb, _⟩ := flags follows.series
    obtain ⟨code, who, fits, rfl⟩ :=
      (fixed hash s run (by rwa [ha, hb])).mp ((runs_same_machine same).mp ran)
    exact ⟨_, _, rfl, follows.next code fits⟩
  | @refused _ _ tape hash _ none_ ih =>
    obtain ⟨history, s, same, follows⟩ := ih
    obtain ⟨ne, ha, hb, _⟩ := flags follows.series
    by_cases formed : ∃ code, tape = secretTape code
    · obtain ⟨code, rfl⟩ := formed
      refine ⟨_, s, same, .refused code follows fun who fits => ?_⟩
      exact none_ _ rfl ((runs_same_machine same).mpr
        ((fixed hash s _ (by rwa [ha, hb])).mpr ⟨code, who, fits, rfl⟩))
    · exact ⟨history, s, same, .malformed tape follows fun code eq => formed ⟨code, eq⟩⟩

end TwoPersonRules
