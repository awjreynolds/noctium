import proofs.TwoPersonSeries

namespace TwoPersonRules

open Noctium (Contract EvalEnv LedgerState)
open Noctium.Verification.ArtifactBytes (Bytes)
open Noctium.Verification.NativeRelation (Hash)
open Noctium.EffectCall (Machine)
open EitherKeyRules (Bytes32 CodeHash within Run secretTape)

variable {n : Names} {c : Contract} {H : CodeHash} {A B : Bytes32} {hash : Hash} {bytes : Bytes}

def Constructed (n : Names) (c : Contract) (H : CodeHash) (A B : Bytes32)
    (made : LedgerState) : Prop :=
  ∃ ctor around, c.constructor = some ctor ∧
    ctor.run (within H around) [(n.hashA, A.value), (n.hashB, B.value)] c.state = .ok made

theorem Constructed.initial {made} (built : Constructed n c H A B made)
    (rules : FirstState n c) : Stores n made (start A B) ∧ Series H A B [] (start A B) := by
  obtain ⟨ctor, around, found, ran⟩ := built
  obtain ⟨reject, accept⟩ := rules ctor found H around A B
  have apart : A ≠ B := by
    intro same
    obtain ⟨_, err⟩ := reject same
    rw [ran] at err
    contradiction
  obtain ⟨_, ok, stored⟩ := accept apart
  cases Except.ok.inj (ran.symm.trans ok)
  exact ⟨stored, .initial ⟨apart, rfl⟩⟩

inductive SourceCalls (n : Names) (c : Contract) (H : CodeHash) (A B : Bytes32) :
    List EvalEnv → LedgerState → Prop where
  | initial {made} : Constructed n c H A B made → SourceCalls n c H A B [] made
  | next {prior before call around args outputs after} : SourceCalls n c H A B prior before →
      call ∈ c.entrypoints → call.run (within H around) args before = .ok (outputs, after) →
      SourceCalls n c H A B (args :: prior) after

theorem SourceCalls.series {args after} (calls : SourceCalls n c H A B args after)
    (rules : SourceRules n c) :
    ∃ (codes : List Bytes32) (s : State), args = codes.map (arguments n) ∧ Stores n after s ∧
      Series H A B (codes.map fun code => (code, true)) s := by
  induction calls with
  | initial built =>
    obtain ⟨stored, first⟩ := built.initial rules.firstState
    exact ⟨[], _, rfl, stored, first⟩
  | next prior inside ran ih =>
    obtain ⟨codes, s, rfl, stores, history⟩ := ih
    obtain ⟨code, t, rfl, stored, _, extended⟩ :=
      source_extends (rules.success _ inside) history stores ran
    exact ⟨code :: codes, t, rfl, stored, extended⟩

inductive CircuitCalls (n : Names) (c : Contract) (bytes : Bytes) (H : CodeHash) (hash : Hash)
    (A B : Bytes32) : List Run → Machine → Prop where
  | initial {made} : Constructed n c H A B made →
      CircuitCalls n c bytes H hash A B [] (machine (start A B))
  | next {prior s run} : CircuitCalls n c bytes H hash A B prior (machine s) →
      Runs bytes H hash s run → CircuitCalls n c bytes H hash A B (run :: prior) run.final

theorem CircuitCalls.series {runs final} (calls : CircuitCalls n c bytes H hash A B runs final)
    (first : FirstState n c) (rules : Exact (Runs bytes)) :
    ∃ (codes : List Bytes32) (s : State), runs.map Run.secrets = codes.map secretTape ∧ final = machine s ∧
      Series H A B (codes.map fun code => (code, true)) s := by
  induction calls with
  | initial built => exact ⟨[], _, rfl, rfl, (built.initial first).2⟩
  | @next prior s₀ run previous ran ih =>
    obtain ⟨codes, s, tapes, final, history⟩ := ih
    obtain ⟨rows, w, decoded, held, input, executed, rest⟩ := ran
    rw [final] at executed
    obtain ⟨code, t, tape, stored, _, extended⟩ :=
      circuit_extends rules history (hash := hash) (run := run)
        ⟨rows, w, decoded, held, input, executed, rest⟩
    exact ⟨code :: codes, t, by simp only [List.map_cons, tape, tapes], stored, extended⟩

end TwoPersonRules
