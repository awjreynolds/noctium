import proofs.EligibilityEscrowAtomicPairExamples
import Lean

open Lean Noctium

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd do
  let channels : List (String × List Name) := [
    ("vault.atomic-pair-source", [
      ``EligibilityEscrowAtomicPair.source_success_iff,
      ``EligibilityEscrowAtomicPair.commit_fresh_iff,
      ``EligibilityEscrowAtomicPair.intent_spent,
      ``EligibilityEscrowAtomicPair.rollback,
      ``EligibilityEscrowAtomicPair.settle_fresh]),
    ("vault.atomic-pair-controls", [
      ``EligibilityEscrowAtomicPairExamples.funded_transition,
      ``EligibilityEscrowAtomicPairExamples.crossed_target,
      ``EligibilityEscrowAtomicPairExamples.fresh_replay_refused])]
  let mut rows := #[]
  for (channel, roots) in channels do
    for root in roots do
      let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
      let axioms ← collectAxioms root
      for ax in axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {root}"
      let proposition ← Elab.Command.liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      rows := rows.push (Json.mkObj [
        ("channel", toJson channel), ("declaration", toJson root.toString),
        ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress
