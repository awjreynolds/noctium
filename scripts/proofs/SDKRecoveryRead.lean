import Lean
import proofs.SDKRecoveryRead

open Noctium.SDKRecovery Noctium.SDKRecoveryRead

private def target : Target := ⟨"attempt", "transaction", "contract"⟩
private def pin : Finality := ⟨7, "block", "state"⟩
private def initial : Session := ⟨1, some pin, true⟩
private def retry : List RecoveryAction := [.begin, .settle 2 false ⟨target, pin⟩]
private def twoCells : List Cell := [{name := "first", decode := retry}, {name := "second"}]

theorem same_pin_counterexample :
    readPin (advance target initial retry) = some pin ∧
    capturePinOnly initial twoCells =
      [.dispatch "first" pin, .decode "first", .dispatch "second" pin, .decode "second", .release] ∧
    run target initial [] twoCells = [.dispatch "first" pin, .decode "first", .unavailable] := by
  decide

theorem competing_start_counterexample :
    let cells : List Cell := [{name := "first", provider := [.begin]}, {name := "second"}]
    capturePinOnly initial cells =
      [.dispatch "first" pin, .decode "first", .dispatch "second" pin, .decode "second", .release] ∧
    run target initial [] cells = [.dispatch "first" pin, .unavailable] := by
  decide

theorem final_cell_revokes_release :
    let cells : List Cell := [{name := "last", decode := [.begin]}]
    capturePinOnly initial cells = [.dispatch "last" pin, .decode "last", .release] ∧
    run target initial [] cells = [.dispatch "last" pin, .decode "last", .unavailable] := by
  decide

run_cmd do
  for root in [``latest_counts_starts, ``revoked_after_start, ``start_before_dispatch,
      ``start_in_provider, ``start_in_decode, ``read_without_interruption,
      ``same_pin_counterexample, ``competing_start_counterexample, ``final_cell_revokes_release] do
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"
