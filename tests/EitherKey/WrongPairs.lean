import proofs.EitherKeyProof
import tests.EitherKey.EarlierRules
import tests.EitherKey.LeakRules

namespace EitherKeyWrongPairs

open EitherKeyCircuit (ledger state_encoded)
open EitherKeyEarlierRules (EarlierRules a_fourth_cell a_refused_sender new_rules_suffice)
open EitherKeyLiterals EitherKeyRefusals EitherKeyRules
open Noctium.EffectCall (Accepted accepted_emitted iff_source)

def cells (s : Switch) := [bytesCell s.A, bytesCell s.B, flagCell s.stopped]

theorem own_circuit_reads_five {out : Noctium.EffectCall.Outcome}
    (accepted : Accepted EitherKeyBytes.circuit (context id) transient (cells start)
      (ledger start).events out) : out.streams.publicValues.length = 5 := by
  obtain ⟨_, rows, w, found, holds, shown, _, ran, _⟩ :=
    (accepted_emitted EitherKeyKernel.checked (state_encoded rfl start)).mp accepted
  rw [shown]
  change (viewOf rows w).reads.length = 5
  rw [(EitherKeyView.fixed found holds ran).2.1]
  rfl

def reads (tried : Except String Run) : Nat :=
  match tried with
  | .ok run => run.view.reads.length
  | .error _ => 0

theorem leak_reads_six : ∃ out, Accepted leak (context id) transient (cells start)
    (ledger start).events out ∧ out.streams.publicValues.length = 6 := by
  have six : reads (leakRun nativesA codeA) = 6 := by decide +kernel
  cases made : leakRun nativesA codeA with
  | error _ => rw [made] at six; cases six
  | ok run =>
    rw [made] at six
    have ran := EitherKeyTest.attempt_runs made
    have final := (EitherKeyLeakRules.c _ _ _ _ ran).1
    obtain ⟨rows, w, found, holds, secrets, moved, _, seen⟩ := ran
    refine ⟨⟨⟨_, run.secrets⟩, cells start.stop, [], _⟩,
      (accepted_emitted EitherKeyLeakRules.checked (state_encoded rfl start)).mpr
        ⟨rfl, rows, w, found, holds, rfl, secrets, moved.trans (congrArg some final), rfl⟩, ?_⟩
    change (viewOf rows w).reads.length = 6
    rw [← seen]
    exact six

theorem another_circuit : EarlierRules EitherKeyLeak EitherKeyBytes.circuit ∧
    ¬ Same EitherKeyLeak EitherKeyBytes.circuit := by
  refine ⟨⟨new_rules_suffice EitherKeySourcePairs.leak_meets_source_rules, EitherKeyProof.rules.circuit⟩,
    fun same => ?_⟩
  obtain ⟨out, accepted, six⟩ := leak_reads_six
  have called := (iff_source EitherKeyLeakRules.checked rfl
    (fun {_ _ _} failed => by cases failed) transient (state_encoded rfl start)).mp accepted
  have five := own_circuit_reads_five
    ((same _ List.mem_cons_self id transient (ledger start) _ out (state_encoded rfl start)).mpr
      called)
  rw [five] at six
  cases six

theorem earlier_rules_accept_all_three : EarlierRules EitherKeyLeak EitherKeyBytes.circuit ∧
    EarlierRules EitherKeyNoCaller EitherKeyBytes.circuit ∧
    EarlierRules EitherKeyEarlierRules.fourth EitherKeyBytes.circuit :=
  ⟨another_circuit.1, ⟨a_refused_sender.1, EitherKeyProof.rules.circuit⟩,
    a_fourth_cell.1, EitherKeyProof.rules.circuit⟩

theorem rules_refuse_all_three : ¬ Rules EitherKeyLeak EitherKeyBytes.circuit ∧
    ¬ Rules EitherKeyNoCaller EitherKeyBytes.circuit ∧
    ¬ Rules EitherKeyEarlierRules.fourth EitherKeyBytes.circuit :=
  ⟨fun rules => another_circuit.2 rules.same,
    fun rules => a_refused_sender.2 (rules.source.accepts _ List.mem_cons_self),
    fun rules => a_fourth_cell.2 rules.source.firstState⟩

run_cmd do
  for root in [``another_circuit, ``earlier_rules_accept_all_three, ``rules_refuse_all_three] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeyWrongPairs
