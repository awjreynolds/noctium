import proofs.ConfidentialTokenMintProcessorWhole
import proofs.ConfidentialTokenMintRelease
import proofs.ConfidentialTokenMintFailureRelease
import proofs.ConfidentialTokenMintPairRelease
import proofs.ConfidentialTokenMintPairExamples
import proofs.ConfidentialTokenMintPreservation
import proofs.ConfidentialTokenMintCompilerImpact
import proofs.ConfidentialTokenMintCompleteness
import proofs.ConfidentialTokenMintReplayWitness
import proofs.ConfidentialTokenMintConstraintControls
import proofs.ConfidentialTokenMintLayout
import proofs.ConfidentialTokenMintOutputAgreement
import proofs.ConfidentialTokenMintLedgerControls
import proofs.ConfidentialTokenMintBranches
import proofs.ConfidentialTokenMintCap
import proofs.ConfidentialTokenMintExamples
import proofs.ConfidentialTokenMintHistory
import proofs.ConfidentialTokenMintObserver
import proofs.ConfidentialTokenMintWitness
import proofs.ConfidentialTokenMintAgreement
import proofs.ConfidentialTokenMintHistoryExamples
import proofs.ConfidentialTokenMintImpactPlan
import proofs.ConfidentialTokenMintProcessorTranscript

open Lean
run_cmd do
  let env ← getEnv
  for root in [``OpenZeppelinPort.ConfidentialTokenMintRelease.two_run,
      ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.release_exact,
      ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.two_run,
      ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.decision_leak,
      ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.private_value_decision_leak,
      ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.doubled_overflows,
      ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.changed_guard_hidden,
      ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.refusal_hides_reason,
      ``OpenZeppelinPort.ConfidentialTokenMintProcessorTranscript.checked_statement,
      ``OpenZeppelinPort.ConfidentialTokenMintProcessorTranscript.changed_tape_rejected,
      ``OpenZeppelinPort.ConfidentialTokenMintRelease.source_release,
      ``OpenZeppelinPort.ConfidentialTokenMintRelease.crossed_guard_rejected,
      ``OpenZeppelinPort.ConfidentialTokenMintPairRelease.two_run,
      ``OpenZeppelinPort.ConfidentialTokenMintPairRelease.preview_two_run,
      ``OpenZeppelinPort.ConfidentialTokenMintPairRelease.secret_dependent_failure,
      ``OpenZeppelinPort.ConfidentialTokenMintPair.compose,
      ``OpenZeppelinPort.ConfidentialTokenMintCaller.reference_rejects,
      ``OpenZeppelinPort.ConfidentialTokenMintPair.reviewed_increment,
      ``OpenZeppelinPort.ConfidentialTokenMintPair.committed_credit,
      ``OpenZeppelinPort.ConfidentialTokenMintPair.committed_execution,
      ``OpenZeppelinPort.ConfidentialTokenMintPairExamples.reviewed_success,
      ``OpenZeppelinPort.ConfidentialTokenMintPairExamples.substituted_identity,
      ``OpenZeppelinPort.ConfidentialTokenMintPreservation.source_execution,
      ``OpenZeppelinPort.ConfidentialTokenMintPreservation.mint_preservation,
      ``OpenZeppelinPort.ConfidentialTokenMintComparison.check_sound,
      ``OpenZeppelinPort.ConfidentialTokenMintRustImpactCompleteness.run_of_scan,
      ``OpenZeppelinPort.ConfidentialTokenMintRustImpactCompleteness.mint_impact_complete,
      ``OpenZeppelinPort.ConfidentialTokenMintRustImpactCompleteness.changed_tape_no_finished_run,
      ``OpenZeppelinPort.ConfidentialTokenMintCompilerImpact.source_impact_complete,
      ``OpenZeppelinPort.ConfidentialTokenMintSupply.mint_recipient_credit] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing mint theorem {root}"
  let mut count : Nat := 0
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if modName == `Noctium.Verification.AtomicPair || modName.toString.startsWith "proofs.ConfidentialTokenMint" then
      for info in mod.constants do
        if info.isTheorem || info.isAxiom then
          for ax in ← Lean.collectAxioms info.name do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "unapproved axiom {ax} in {info.name}"
          count := count + 1
  logInfo m!"checked {count} theorems"

open OpenZeppelinPort

def main (args : List String) : IO Unit := do
  let [original, base] := args | throw (IO.userError "expected default and comparison mint prefixes")
  let baseline ← ConfidentialTokenMintComparison.readFiles original
  let optimized ← ConfidentialTokenMintComparison.readFiles base
  unless ConfidentialTokenMintComparison.check baseline optimized do
    throw (IO.userError "mint comparison lowering or source binding changed")
  IO.println "Mint comparison reuse preserved the source-bound relation, Impact, binding and control"
  let zkir := System.FilePath.mk (base ++ ".zkir")
  let impact := System.FilePath.mk (base ++ ".impact.json")
  unless ConfidentialTokenMintSoundness.check baseline.relation.toList baseline.impact.toList do
    throw (IO.userError "mint preservation checks failed")
  unless ConfidentialTokenMintProcessorWhole.checkedArtifact optimized.relation.toList do
    throw (IO.userError "optimized mint processor certificate failed")
  unless ConfidentialTokenMintProcessorTyped.checkCoverage optimized.relation.toList do
    throw (IO.userError "optimized mint processor coverage failed")
  ConfidentialTokenMintNativeSupply.run zkir
  ConfidentialTokenMintNativeImpact.run impact
  ConfidentialTokenMintRelation.run zkir
  ConfidentialTokenMintNativeMeaning.run zkir
  ConfidentialTokenMintImpactPlan.run impact
  ConfidentialTokenMintNativeCredit.run zkir
  ConfidentialTokenMintNativeGuards.run zkir
  ConfidentialTokenMintNativeSeed.run zkir
  ConfidentialTokenMintNativeMemo.run zkir
  ConfidentialTokenMintNativeReads.run zkir impact
  ConfidentialTokenMintImpactExecution.run impact
  ConfidentialTokenMintCandidate.run zkir
  ConfidentialTokenMintConstraintControls.run zkir
  ConfidentialTokenMintCap.run zkir impact
  ConfidentialTokenMintImpactMachine.run impact
  ConfidentialTokenMintLedgerControls.run zkir impact
  ConfidentialTokenMintBranches.run zkir impact
  IO.println "Mint artifact checks and rejection controls passed"
