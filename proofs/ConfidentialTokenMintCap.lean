import proofs.ConfidentialTokenMintTranscript
import proofs.ConfidentialTokenMintAssignment
import proofs.ConfidentialTokenMintCandidate
import proofs.ConfidentialTokenMintNativeReads
import proofs.ConfidentialTokenMintImpactGroups

namespace OpenZeppelinPort.ConfidentialTokenMintCap
open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintCandidate ConfidentialTokenMintAssignment
open ConfidentialTokenMintRunExamples ConfidentialTokenMintSupply

/-- Instantiate Impact from the source example's seven outputs, independently
of the synthesized candidate's intermediate wires. -/
def schedule (plan : ConfidentialTokenMintImpactPlan.Plan) := do
  let env ← ConfidentialTokenMintNativeReads.bind plan capArguments capStreams.publicValues expectedOutputs
  ConfidentialTokenMintImpactGroups.project testContext env plan

def verify (p : MintProgram) (plan : ConfidentialTokenMintImpactPlan.Plan) : _root_.Bool :=
  match schedule plan with
  | none => Bool.false
  | some (_, groups) =>
    validAssignment testContext (fun _ => zero) p (candidate p) capArguments capStreams groups

theorem verified_example (p : MintProgram) (plan : ConfidentialTokenMintImpactPlan.Plan)
    (checked : verify p plan = Bool.true) :
    mintEntry.run testContext (inputs 6 1) (initial (uint128Max - 1)) =
      .ok (expectedOutputs, expectedState) ∧
    ∃ ops groups w, schedule plan = some (ops, groups) ∧
      Satisfies testContext (fun _ => zero) p w capArguments capStreams groups := by
  unfold verify at checked
  cases h : schedule plan with
  | none => rw [h] at checked; contradiction
  | some pair =>
    obtain ⟨ops, groups⟩ := pair
    rw [h] at checked
    exact ⟨mint_run_at_cap, ops, groups, candidate p, rfl,
      (validAssignment_iff ..).mp checked⟩

def run (zkirPath impactPath : System.FilePath) : IO Unit := do
  let zkir ← IO.ofExcept (ArtifactBytes.parse (← IO.FS.readBinFile zkirPath).data.toList)
  let impact ← IO.ofExcept (ArtifactBytes.parse (← IO.FS.readBinFile impactPath).data.toList)
  let p ← IO.ofExcept (decode zkir)
  let plan ← IO.ofExcept (ConfidentialTokenMintImpactPlan.decode impact)
  let some (ops, groups) := schedule plan | throw (IO.userError "cap schedule rejected")
  unless verify p plan && groups.length == 75 && ops.length == 55 do
    throw (IO.userError s!"cap projection failed: {ops.length} active operations, {groups.length} groups")
  let some env := ConfidentialTokenMintNativeReads.bind plan capArguments capStreams.publicValues
    expectedOutputs | throw (IO.userError "cap input binding rejected")
  ConfidentialTokenMintImpactGroups.exercise testContext env plan groups
  unless ConfidentialTokenMintTranscript.instantiateTranscript testContext plan capArguments
      capStreams groups == some ops do throw (IO.userError "cap output binding rejected")
  let w := candidate p
  let valid := validAssignment testContext (fun _ => zero) p
  for name in ["%v110", "%v116", "%v137", "%v134", "%v129", "%v73", "%input_actualEpoch"] do
    let altered := { w with native := fun k =>
      if k == name then scalar ((w.native k).val + 1) else w.native k }
    if valid altered capArguments capStreams groups then throw (IO.userError s!"accepted altered {name}")
  if valid w capArguments.reverse capStreams groups ||
     valid w capArguments {capStreams with publicValues := capStreams.publicValues.reverse} groups ||
     valid w capArguments {capStreams with privateValues := capStreams.privateValues.reverse} groups ||
     valid w capArguments capStreams groups.reverse ||
     valid w capArguments capStreams [groups.flatten] then
    throw (IO.userError "accepted changed call, input tape or public transcript")
  IO.println "Mint cap example matched 317 rows and 75 independent Impact groups, 12 changes rejected"

end OpenZeppelinPort.ConfidentialTokenMintCap
