import proofs.ConfidentialTokenMintSoundness
import proofs.ConfidentialTokenMintBranches
import proofs.ConfidentialTokenMintLayout

namespace OpenZeppelinPort.ConfidentialTokenMintReplayWitness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintBranches ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintCandidate
open ConfidentialTokenMintRunExamples ConfidentialTokenMintSupply
open ConfidentialTokenMintTranscript ConfidentialTokenMintNativeMemo

/- Reduce the actual witness generator and every assignment constraint
in the kernel, including both private and public input tapes. -/
set_option maxHeartbeats 8000000 in
theorem all_histories (memos epochs : _root_.Bool) :
    verify ConfidentialTokenMintLayout.expected ConfidentialTokenMintImpactPlan.expected
      memos epochs = Bool.true := by
  cases memos <;> cases epochs <;> decide +kernel

/-- The only external premises are the artifact checks and successful decoding.
For each history, kernel evaluation supplies the witness and the source run. -/
theorem replay {zkir impact : ArtifactBytes.Bytes}
    (checked : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (memos epochs : _root_.Bool) :
    ∃ p plan, (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p ∧
      (ArtifactBytes.parse impact).bind ConfidentialTokenMintImpactPlan.decode = .ok plan ∧
    let w := assignment p memos epochs
    let tape := streams memos epochs
    let groups := statement p memos epochs
    let entryEnv := ConfidentialTokenMintSourceInputs.environment w tape
    let state := historyState memos epochs
    Satisfies testContext (fun _ => zero) p w capArguments tape groups ∧
    entryEnv = inputs (epoch epochs) 1 ∧
    readOutputs groups = some expectedOutputs ∧
    groups.length = 75 ∧
    ∃ next before after ops,
      mintEntry.run testContext entryEnv state = .ok (expectedOutputs, next) ∧
      encode state = some before ∧ encode next = some after ∧
      instantiateTranscript testContext plan capArguments tape groups = some ops ∧
      ops.length = activeCount memos epochs ∧
      execute before ops = some ⟨after, historyReads memos epochs⟩ := by
  obtain ⟨program, schedule⟩ := ConfidentialTokenMintSoundness.checked_layout checked
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at checked
  have reads := checked.1.1.1
  obtain ⟨parsed, parsedPlan, _⟩ := ConfidentialTokenMintNativeReads.check_sound reads
  refine ⟨_, _, program, schedule, ?_⟩
  rw [parsed] at program
  rw [parsedPlan] at schedule
  exact checked_branch reads program schedule memos epochs (all_histories memos epochs)

end OpenZeppelinPort.ConfidentialTokenMintReplayWitness
