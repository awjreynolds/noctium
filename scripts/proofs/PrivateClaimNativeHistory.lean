import proofs.PrivateClaimNativeHistory

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.Verification.NativeState Noctium.Verification.NativeStateJson
open Noctium.PrivateClaimLowering Noctium.PrivateClaimNativeState
open Noctium.PrivateClaimNativeHistory

run_cmd do
  let env ← getEnv
  for root in [``stack_injective, ``source_step, ``source_history, ``source_retry, ``native_retry,
      ``crossed_successor, ``crossed_witness, ``linked_complete, ``nonempty_history] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PrivateClaim native history theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Exercise VM execution and public and private stream agreement on the
-- decoded artifacts. The kernel proof supplies circuit satisfaction for
-- the positive examples under the abstract hash and decode hypotheses.
private def execute (plan : List SymbolicOp) (program : Program)
    (input : Inputs) (w : Assignment) (before next : Frame) : Except String Unit := do
  let ops := plan.map (SymbolicOp.instantiate w)
  unless program.inputValues .«private» w == input.streams.privateValues do
    throw "crossed private stream"
  let streams := callStreams input input.root input.campaign zero
  unless program.inputValues .«public» w == streams.publicValues &&
      program.groups w == groups ops do throw "crossed public transcript"
  let some after := NativeState.run ops {stack := before.stack} | throw "VM refusal"
  unless after.reads.map Cell.value == streams.publicValues do throw "crossed reads"
  unless after.stack == next.stack do throw "crossed successor"

private def refusal (outcome : Except String Unit) (reason : String) : Except String Unit := do
  match outcome with
  | .error message => unless message == reason do throw s!"expected {reason}, got {message}"
  | .ok _ => throw s!"unexpected success in {reason} control"

private def check (planJson callJson : Json) : Except String Unit := do
  let plan ← NativeStateJson.decode planJson
  let program ← NativeRelationJson.decode callJson
  unless plan == symbolicPlan && program == callProgram do throw "unexpected decoded programs"
  let step := execute plan program
  let start : Frame := ⟨zero, zero, []⟩
  let middle : Frame := ⟨zero, zero, [(one, Bool.true)]⟩
  let last : Frame := ⟨zero, zero, [(scalar 2, Bool.true), (one, Bool.true)]⟩
  let first := sample 1
  let second := sample 2
  let changed := {first with sibling0 := one}
  let assignment := callWitness sampleHash
  step first (assignment first) start middle
  step second (assignment second) middle last
  refusal (step first (assignment first) start last) "crossed successor"
  refusal (step first (assignment changed) start middle) "crossed private stream"
  refusal (step second (assignment second) start last) "crossed successor"
  refusal (step changed (assignment changed) last last) "VM refusal"

def main (args : List String) : IO Unit := do
  let [directory] := args | throw <| IO.userError "expected a ledger-only PrivateClaim directory"
  let dir := System.FilePath.mk directory
  let plan ← IO.FS.readFile (dir / "PrivateClaim.claim.impact.json")
  let call ← IO.FS.readFile (dir / "PrivateClaim.claim.zkir")
  IO.ofExcept (check (← IO.ofExcept (Json.parse plan)) (← IO.ofExcept (Json.parse call)))
  IO.println "PrivateClaim native history checked 9 theorems, 2 decoded VM steps and 4 refusals."
