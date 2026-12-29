import tests.EitherKey.ControlRules
import tests.EitherKey.Refusals

namespace EitherKeyLeakRules

open EitherKeyCircuit EitherKeyControlRules EitherKeyRules
open EitherKeyControlKernel (after again always before)
open EitherKeyLiterals (leak leakStop)
open EitherKeyView (digest flag reads_third slots writes)
open Noctium.Verification.NativeRelation (Operand one scalar zero)
open Noctium.EffectCall (check execute execute_run impactRow published readRow returnRow run_append
  unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (Step instr)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

theorem checked : check EitherKeyLeak.state leakStop leak = true := by decide +kernel

def guarded : Operand := .reference "%v65"

def constantWrite : Step :=
  instr (.select (.immediate one) (.immediate one) (.immediate zero) "%v78")

theorem decoded : (match unsharedRows leak with
    | .ok rows => decide (rows.filterMap impactRow =
        before.map (always, ·) ++ (again.map (guarded, ·) ++ (after "%v78").map (always, ·)) ∧
        constantWrite ∈ rows ∧ returnRow rows = [.immediate one])
    | .error _ => false) = true := by decide +kernel

theorem stops {s : Switch} {w : Witness} {m : Noctium.EffectCall.Machine}
    (written : w.native "%v78" = one)
    (ran : execute ((before.map (always, ·) ++ (again.map (guarded, ·) ++
      (after "%v78").map (always, ·))).filterMap (readRow w)) (machine s) = some m) :
    m = machine s.stop := by
  rw [List.filterMap_append, List.filterMap_append,
    (active_rows (w := w) (g := always) rfl before).1,
    (active_rows (w := w) (g := always) rfl (after "%v78")).1] at ran
  by_cases active : w.native "%v65" = one
  · rw [(active_rows (w := w) (g := guarded) active again).1] at ran
    change execute (groups (w.native "%input__noctium_bytes_a_0")
      (w.native "%input__noctium_bytes_a_1") (w.native "%input__noctium_bytes_b_0")
      (w.native "%input__noctium_bytes_b_1") (w.native "%input_already")
      (readGroups 2 [scalar 1, w.native "%input_again"]) (w.native "%v78")) _ = some m at ran
    rw [execute_run (decodes_active ..)] at ran
    obtain ⟨_, _, _, ran⟩ := state_reads (a := ⟨[scalar 32], _⟩) (b := ⟨[scalar 32], _⟩)
      (c := ⟨[scalar 1], _⟩) ran
    rw [run_append, reads_third] at ran
    split at ran
    case isFalse => cases ran
    rw [Option.bind_some, writes, written] at ran
    exact (Option.some.inj ran).symm
  · rw [(skipped_rows (w := w) (g := guarded) active again).1] at ran
    change execute (groups (w.native "%input__noctium_bytes_a_0")
      (w.native "%input__noctium_bytes_a_1") (w.native "%input__noctium_bytes_b_0")
      (w.native "%input__noctium_bytes_b_1") (w.native "%input_already") []
      (w.native "%v78")) _ = some m at ran
    rw [execute_run (decodes_skipped ..)] at ran
    obtain ⟨_, _, _, ran⟩ := state_reads (a := ⟨[scalar 32], _⟩) (b := ⟨[scalar 32], _⟩)
      (c := ⟨[scalar 1], _⟩) ran
    rw [writes, written] at ran
    exact (Option.some.inj ran).symm

theorem c : EveryRunOnlyStops leak := by
  rintro H hash s run ⟨rows, w, found, holds, _, ran, returned, _⟩
  have facts := decoded
  rw [found] at facts
  obtain ⟨impacts, constant_, last⟩ := of_decide_eq_true facts
  rw [published, impacts] at ran
  refine ⟨stops (holds _ constant_).2 ran, ?_⟩
  rw [returned, last]
  rfl

theorem joined : Joined EitherKeyLeak.state leakStop leak :=
  ⟨checked, state_encoded rfl, secret_taped rfl,
    EitherKeySourcePairs.leak_meets_source_rules.accepts _ (List.getElem_mem _)⟩

theorem only_the_view_rule_fails : SourceRules EitherKeyLeak ∧ EveryRunHasOpeningCode leak ∧
    EveryOpeningCodeRuns leak ∧ EveryRunOnlyStops leak ∧ ¬ ViewDependsOnStateForEachHash leak :=
  ⟨EitherKeySourcePairs.leak_meets_source_rules, joined.run_has_code c, joined.code_has_run, c,
    EitherKeyRefusals.leak_refuted⟩

theorem breaks_the_rules : ¬ Rules EitherKeyLeak leak :=
  fun rules => EitherKeyRefusals.leak_refuted rules.circuit.d

run_cmd do
  let used ← Lean.collectAxioms ``only_the_view_rule_fails
  Lean.logInfo m!"only_the_view_rule_fails: {used}"
  for assumed in used do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
      throwError "unapproved axiom {assumed}"

end EitherKeyLeakRules
