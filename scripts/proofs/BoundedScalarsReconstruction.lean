import proofs.BoundedScalarsObservedSoundness

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.BoundedScalarsReconstruction
open BoundedScalarsRelation (streams)

run_cmd do
  let env ← getEnv
  for root in [``source_layout, ``unpack_iff, ``unique, ``recover, ``reconstruct, ``checkInputs_iff,
      ``BoundedScalarsObservedSoundness.soundness, ``BoundedScalarsObservedSoundness.stale] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing BoundedScalars reconstruction theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Addition is commutative. Reversing the private tape must recover a different
-- invocation even though both tapes satisfy the same public statement.
example : unpack (streams 3 1 2 0) = some (⟨3, 1, 2⟩, 0) ∧
    unpack (streams 3 2 1 0) = some (⟨3, 2, 1⟩, 0) := by decide

-- Check the inclusive field bounds before applying the sum and zero-read rules.
example : unpack (streams 510 0 0 510) = some (⟨510, 0, 0⟩, 510) ∧
    unpack (streams 511 0 0 0) = none ∧ unpack (streams 512 0 0 0) = none ∧
    unpack (streams 0 0 0 511) = none ∧ unpack (streams 0 0 0 512) = none := by decide

private def valid : List InputStreams :=
  [streams 0 0 0 0, streams 3 1 2 0, streams 3 2 1 0, streams 510 255 255 0]

private def invalid : List InputStreams :=
  [streams 256 256 0 0, streams 256 0 256 0,
   streams 0 (Field.modulus - 1) 1 0, streams 511 255 255 0, streams 512 0 0 0,
   streams 509 255 255 0, streams 3 1 2 1, streams 3 1 2 511, streams 3 1 2 512,
   ⟨[zero, scalar 3], [one, scalar 2]⟩,
   ⟨[scalar 3], [one, scalar 2]⟩, ⟨[scalar 3, zero, zero], [one, scalar 2]⟩,
   ⟨[scalar 3, zero], [one]⟩, ⟨[scalar 3, zero], [one, scalar 2, zero]⟩]

example : valid.all checkInputs = Bool.true ∧ invalid.any checkInputs = Bool.false := by decide

-- In particular, field addition alone admits this sum with a non-byte operand.
-- The decoded constraints rule out every assignment for these streams.
example {plan call : ArtifactBytes.Bytes} (checked : BoundedScalarsOperation.certifiedBytes plan call)
    (hash : Hash) :
    ¬ ∃ target assignment transcript,
      BoundedScalarsOperation.decode call = .ok target ∧
      CircuitSatisfies hash target.body (streams 256 256 0 0) assignment transcript := by
  rw [← checkInputs_iff checked hash]
  decide

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected BoundedScalars artifact directory")
  let root := System.FilePath.mk dir
  let plan ← IO.FS.readBinFile (root / "BoundedScalars.apply.impact.json")
  let call ← IO.FS.readBinFile (root / "BoundedScalars.apply.zkir")
  unless BoundedScalarsIdentity.check BoundedScalarsRelation.program
      BoundedScalarsImpact.referencePlan plan.data.toList call.data.toList do
    throw (IO.userError "BoundedScalars.apply artifact certificate failed")
  unless valid.all checkInputs && !(invalid.any checkInputs) do
    throw (IO.userError "BoundedScalars.apply field stream reconstruction failed")
  let frame := BoundedScalarsABI.encode ⟨3, 1, 2⟩
  let some projected := BoundedScalarsABI.project frame 0 |
    throw (IO.userError "BoundedScalars.apply observed-state fixture cannot project")
  let expected := streams 3 1 2 0
  unless projected.publicValues == expected.publicValues &&
      projected.privateValues == expected.privateValues && checkInputs projected do
    throw (IO.userError "BoundedScalars.apply observed-state fixture streams differ")
  let applying := BoundedScalarsObservedSoundness.applyPlan plan.data.toList frame 0
  unless applying 0 == some (BoundedScalarsImpact.successor 3 0) do
    throw (IO.userError "BoundedScalars.apply observed-state successor differs")
  if (applying 1).isSome then
    throw (IO.userError "BoundedScalars.apply accepted a stale predecessor")
  IO.println s!"BoundedScalars.apply checked 6 theorems, {valid.length} valid streams and {invalid.length} refusals."
  IO.println "BoundedScalars.apply checked two observed-state theorems, exact successor and stale-read refusal."
