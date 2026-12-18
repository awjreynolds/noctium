import proofs.EligibilityEscrowLinkedFunctional
import proofs.EligibilityEscrowLinkedPrivacy
import proofs.EligibilityEscrowCommittedComparison
import Lean

open Lean Noctium

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd do
  let channels : List (String × List Name) := [
    ("vault.linked-transition", [
      ``EligibilityEscrowLinkedFunctional.functional,
      ``EligibilityEscrowLinkedFunctional.progress,
      ``EligibilityEscrowLinkedFunctional.preservation,
      ``EligibilityEscrowLinkedFunctional.refusal,
      ``EligibilityEscrowLinkedFunctional.replay_refused,
      ``EligibilityEscrowLinkedFunctional.funded_witness,
      ``EligibilityEscrowLinkedFunctional.changed_child_control,
      ``EligibilityEscrowLinkedFunctional.standalone_progress_impossible]),
    ("vault.successful-source-claim-and-ledgers", [
      ``EligibilityEscrowLinkedPrivacy.successful_observation,
      ``EligibilityEscrowLinkedPrivacy.successful_two_run_iff,
      ``EligibilityEscrowLinkedPrivacy.refused,
      ``EligibilityEscrowLinkedPrivacy.distinct_witnesses_same_observation]),
    ("vault.committed-pair", [
      ``EligibilityEscrowCommittedComparison.standalone_eq_iff,
      ``EligibilityEscrowCommittedComparison.owner_ledgers_eq_iff,
      ``EligibilityEscrowCommittedComparison.committed_observations_eq_iff,
      ``EligibilityEscrowCommittedComparison.changed_opening_separates_child_commitments,
      ``EligibilityEscrowCommittedComparison.changed_opening_separates_committed_reports])]
  let mut seen := #[]
  let mut rows := #[]
  for (channel, roots) in channels do
    for root in roots do
      if seen.contains root then throwError "duplicate observer theorem {root}"
      seen := seen.push root
      let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
      let axioms ← collectAxioms root
      for ax in axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {root}"
      let proposition ← Elab.Command.liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      rows := rows.push (Json.mkObj [("channel", toJson channel), ("declaration", toJson root.toString),
        ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress
