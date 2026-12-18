import proofs.ConfidentialTokenMintTranscript
import proofs.ConfidentialTokenMintImpactMachine
import proofs.ConfidentialTokenMintSourceInputs
import proofs.ConfidentialTokenMintRelease

/-! Replay both artifacts for each combination of memo and epoch presence.
The circuit witness is synthesized from the chosen tapes. Its groups supply
the seven results to the independent decoder and ledger machine. -/
namespace OpenZeppelinPort.ConfidentialTokenMintBranches

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation (MintProgram)
open ConfidentialTokenMintImpactPlan (Plan)
open ConfidentialTokenMintImpactExecution (Concrete)
open ConfidentialTokenMintImpactGroups (Groups project project_operations checked_shape)
open ConfidentialTokenMintNativeMeaning (Witness Satisfies impactFields)
open ConfidentialTokenMintNativeMemo (readOutputs)
open ConfidentialTokenMintCandidate ConfidentialTokenMintRunExamples
open ConfidentialTokenMintAssignment ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintTranscript (instantiateTranscript)
open ConfidentialTokenMintSupply (mintEntry)
open ConfidentialTokenMintSourceInputs (reconstruct)
open ConfidentialTokenMintRelease (observe recover)

def streams (memos epochs : _root_.Bool) : InputStreams :=
  {capStreams with publicValues := historyTape memos epochs}

def assignment (p : MintProgram) (memos epochs : _root_.Bool) : Witness :=
  construct testContext p capArguments (streams memos epochs)

def statement (p : MintProgram) (memos epochs : _root_.Bool) : Groups :=
  p.rows.filterMap (impactFields (assignment p memos epochs).native)

def verify (p : MintProgram) (plan : Plan) (memos epochs : _root_.Bool) : _root_.Bool :=
  let tape := streams memos epochs
  let groups := statement p memos epochs
  validAssignment testContext (fun _ => zero) p (assignment p memos epochs) capArguments tape groups &&
    decide (readOutputs groups = some expectedOutputs) &&
    (instantiateTranscript testContext plan capArguments tape groups).isSome

private theorem replay {plan : Plan} {tape : InputStreams} {groups : Groups}
    {state : LedgerState} {n : Nat} {result : Result} {ops : List Concrete}
    (outputs : readOutputs groups = some expectedOutputs)
    (instantiated : instantiateTranscript testContext plan capArguments tape groups = some ops)
    (executed : runPlan state plan capArguments tape.publicValues expectedOutputs testContext =
      some (n, result)) :
    ∃ before env, encode state = some before ∧
      project testContext env plan = some (ops, groups) ∧
      ops.length = n ∧ execute before ops = some result := by
  unfold instantiateTranscript at instantiated
  rw [outputs] at instantiated
  simp only [Option.bind_eq_bind, Option.bind_some] at instantiated
  cases bound : ConfidentialTokenMintNativeReads.bind plan capArguments tape.publicValues
      expectedOutputs with
  | none => simp [bound] at instantiated
  | some env =>
    cases projected : project testContext env plan with
    | none => simp [bound, projected] at instantiated
    | some pair =>
      obtain ⟨active, emitted⟩ := pair
      simp [bound, projected, guard] at instantiated
      split at instantiated
      · rename_i same
        cases instantiated
        subst emitted
        cases initialState : encode state with
        | none => simp [runPlan, initialState] at executed
        | some before =>
          simp [runPlan, initialState, bound, project_operations projected] at executed
          obtain ⟨actual, outcome, equal⟩ := Option.bind_eq_some_iff.mp executed
          cases equal
          exact ⟨before, env, rfl, projected, rfl, outcome⟩
      · contradiction

theorem source_inputs (memos epochs : _root_.Bool) :
    reconstruct capArguments (streams memos epochs) = some (inputs (epoch epochs) 1) := by
  simp [reconstruct, capArguments, streams, historyTape, capStreams, guard]
  rw [ite_eq_left (by cases epochs <;> decide)]
  cases epochs <;> rfl

/-- The same reconstructed call and input tapes drive the source entry, the
typed relation and the statement decoder. Execute exactly the active list
recovered from the padded public statement. Agreement includes all fifteen
checked observations and the whole projected successor ledger. -/
theorem checked_branch {zkir impact : ArtifactBytes.Bytes} {p : MintProgram} {plan : Plan}
    (checked : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (planDecoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan)
    (memos epochs : _root_.Bool) (accepted : verify p plan memos epochs = Bool.true) :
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
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at accepted
  obtain ⟨⟨valid, outputs⟩, ops, matched⟩ := accepted
  have sat := (validAssignment_iff ..).mp valid
  have env := (ConfidentialTokenMintSourceInputs.checked_inputs checked decoded sat).1
  rw [source_inputs] at env
  have sameInputs := (Option.some.inj env).symm
  simp only [ConfidentialTokenMintNativeReads.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨_, schedule⟩, _⟩, _⟩ := checked
  obtain ⟨next, after, source, successor, machine⟩ :=
    checked_histories schedule planDecoded memos epochs
  obtain ⟨before, bindings, encoded, projected, count, execution⟩ :=
    replay outputs matched machine
  refine ⟨sat, sameInputs, outputs, (checked_shape schedule planDecoded projected).2,
    next, before, after, ops, ?_, encoded, successor, matched, count, execution⟩
  rw [sameInputs]
  exact source

private def exercise (p : MintProgram) (plan : Plan) (memos epochs : _root_.Bool) : IO Unit := do
  let tape := streams memos epochs
  let groups := statement p memos epochs
  unless verify p plan memos epochs && groups.length == 75 do
    throw (IO.userError s!"mint relation or statement failed, memos={memos} epochs={epochs}")
  let some env := reconstruct capArguments tape
    | throw (IO.userError "mint branch input reconstruction failed")
  unless env == inputs (epoch epochs) 1 &&
      env == ConfidentialTokenMintSourceInputs.environment (assignment p memos epochs) tape do
    throw (IO.userError "mint branch reconstructed different source inputs")
  let state := historyState memos epochs
  let (outputs, next) ← IO.ofExcept (mintEntry.run testContext env state)
  unless readOutputs groups == some outputs && next == historyNext memos epochs do
    throw (IO.userError "mint branch source outputs or history changed")
  let some before := encode state | throw (IO.userError "mint history encoding failed")
  let some after := encode next | throw (IO.userError "mint successor encoding failed")
  let some ops := instantiateTranscript testContext plan capArguments tape groups
    | throw (IO.userError "mint branch transcript reconstruction failed")
  unless ops.length == activeCount memos epochs &&
      execute before ops == some ⟨after, historyReads memos epochs⟩ do
    throw (IO.userError "mint branch statement disagrees with the source transition")
  let some released := recover (observe groups)
    | throw (IO.userError "mint branch membership release did not decode")
  unless env.lookup "recipient" == some (.bytes 32 released.address) &&
      released.hasMemos == memos && released.hasEpoch == epochs do
    throw (IO.userError "mint branch membership release disagrees with the source call")
  -- Change only the low recipient chunk in the header. The alternative
  -- header must bind and project before comparison with the original statement.
  let changedArgs := capArguments.set 1 (scalar 10)
  let some changedEnv := ConfidentialTokenMintNativeReads.bind plan changedArgs tape.publicValues outputs
    | throw (IO.userError "mint crossed recipient header did not bind")
  let some (_, changedGroups) := project testContext changedEnv plan
    | throw (IO.userError "mint crossed recipient header did not project")
  let some changed := recover (observe changedGroups)
    | throw (IO.userError "mint crossed recipient projection did not decode")
  unless changed.address == 10 :: List.replicate 31 0 && changed.address != released.address &&
      changed.hasMemos == memos && changed.hasEpoch == epochs do
    throw (IO.userError "mint crossed recipient projection changed the wrong fields")
  if (instantiateTranscript testContext plan changedArgs tape groups).isSome then
    throw (IO.userError "mint accepted the original statement under a different recipient")
  -- Keep the statement fixed. Neither another history's ledger nor its public
  -- tape may pass, even when the branch has the same expected epoch.
  for (otherMemos, otherEpochs) in [(!memos, epochs), (memos, !epochs), (!memos, !epochs)] do
    let some other := encode (historyState otherMemos otherEpochs)
      | throw (IO.userError "mint alternate history encoding failed")
    if (execute other ops).isSome then
      throw (IO.userError "mint accepted a statement against another history")
    let wrong := streams otherMemos otherEpochs
    if (instantiateTranscript testContext plan capArguments wrong groups).isSome then
      throw (IO.userError "mint accepted another history's public tape")

def run (zkirPath impactPath : System.FilePath) : IO Unit := do
  let zkir := (← IO.FS.readBinFile zkirPath).data.toList
  let impact := (← IO.FS.readBinFile impactPath).data.toList
  unless ConfidentialTokenMintNativeReads.check zkir impact do
    throw (IO.userError "mint history replay requires checked artifacts")
  let p ← IO.ofExcept ((ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode)
  let plan ← IO.ofExcept ((ArtifactBytes.parse impact).bind ConfidentialTokenMintImpactPlan.decode)
  for memos in [Bool.true, Bool.false] do
    for epochs in [Bool.true, Bool.false] do
      exercise p plan memos epochs
  IO.println "Mint replay matched four histories and rejected 24 mismatched tapes or ledgers"
  IO.println "Mint replay recovered four membership releases and rejected four crossed recipient headers"

end OpenZeppelinPort.ConfidentialTokenMintBranches
