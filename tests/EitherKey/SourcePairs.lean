import proofs.EitherKeySource
import tests.EitherKey.Control
import tests.EitherKey.Leak

namespace EitherKeySourcePairs

open EitherKeyRules EitherKeySource
open Noctium.Verification.Entry

def leak := EitherKeyLeak.entrypoints[0]'(by decide)

theorem leak_stops : StopsByCode leak where
  facts H around s before args outputs after stores ran := by open_stop_run
  runs H around s before code stores opens := by accept_stop_run

theorem leak_meets_source_rules : SourceRules EitherKeyLeak :=
  source_rules_of (by stop_interface) (by stop_first_state) rfl leak_stops

def phrase : Bytes32 where
  bytes := [97, 32, 112, 117, 98, 108, 105, 115, 104, 101, 100, 32, 114, 101, 99, 111, 118, 101,
    114, 121, 32, 99, 111, 100, 101, 0, 0, 0, 0, 0, 0, 0]
  length := rfl
  small := by decide

def control := EitherKeyControl.entrypoints[0]'(by decide)

theorem control_stops : StopsByCode control where
  facts H around s before args outputs after stores ran := by open_stop_run
  runs H around s before code stores opens := by
    have published := hashes H around phrase
    have rangePublished := fits H around (H phrase)
    accept_stop_run

theorem control_meets_source_rules : SourceRules EitherKeyControl :=
  source_rules_of (by stop_interface) (by stop_first_state) rfl control_stops

run_cmd do
  for root in [``leak_stops, ``leak_meets_source_rules, ``control_stops,
      ``control_meets_source_rules] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeySourcePairs
