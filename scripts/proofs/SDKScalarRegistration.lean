import proofs.SDKScalarRegistration

open Lean Noctium Noctium.SDKScalarRegistration
open Noctium.SDKScalarVerification (Request ledger subject)

run_cmd do
  let root := ``preservation
  let .thmInfo proof ← getConstInfo root | throwError "expected a theorem {root}"
  unless proof.levelParams.isEmpty && proof.type == mkConst ``Preservation do
    throwError "unexpected registration proposition for {root}"
  for ax in ← collectAxioms root do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved axiom {ax} in {root}"

private def compileBody (body : SDKScalarBody.Body) : IO Witness.Compiled := do
  let .ok result := Witness.compile (SDKScalarBody.program body)
      "scalar" "TypedWitness.scalarRelation" "" |
    throw (IO.userError "registration failed for a well-typed witness program")
  return result

/-- A different, well-typed seed or private write changes the host plan.
The public circuit and unguarded call metadata alone miss both changes. -/
private def checkHostMutation (old changed : SDKScalarBody.Step) : IO Unit := do
  let body := SDKScalarBody.reviewed
  let (name, publicArg, privateArg, steps) := body.claim
  unless old ∈ steps do throw (IO.userError "missing mutation site")
  let mutant ← compileBody {body with
    claim := (name, publicArg, privateArg, steps.replace old changed)}
  unless matchesRegistration mutant do
    throw (IO.userError "host mutation no longer isolates the host plan")
  let .ok linked := bindClaim mutant | throw (IO.userError "changed plan failed to bind")
  if SDKScalarControl.checked linked.plan || boundOK mutant then
    throw (IO.userError "accepted changed helper argument or private stage")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  unless checked do throw (IO.userError "registration or replay disagreed with the selected claim")
  let c ← compileBody SDKScalarBody.reviewed
  let .ok linked := bindClaim c | throw (IO.userError "failed to bind the claim")
  let file := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.witness.control.json"
  let emitted ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  unless linked.plan == emitted && SDKScalarControl.checked emitted do
    throw (IO.userError "registration differs from emitted claim control")
  for altered in [
      {c with circuit := {c.circuit with name := "TypedWitness.other"}},
      {c with circuit := {c.circuit with inputs := c.circuit.inputs.reverse}},
      {c with calls := c.calls.reverse}] do
    if matchesRegistration altered then throw (IO.userError "admitted crossed name, inputs or call order")
  checkHostMutation (.call "second" "fetch" "seed") (.call "second" "fetch" "expected")
  checkHostMutation (.stage "private" "cache/last" (.ref "second"))
    (.stage "private" "cache/last" (.ref "first"))
  let op := {subject.entry with circuit := c.circuit}
  let r : Request := ⟨14, 7, 1, 1, 14, 1, 14⟩
  let .ok (out, after) := op.run SDKScalarRecording.ctx r.env (ledger 19) |
    throw (IO.userError "registration refused the valid frame")
  unless out == [("result", .uint 255 14)] && after.cells == (ledger 14).cells do
    throw (IO.userError "registration changed the selected result or total")
  for bad in [{r with staged := 2}, {r with firstRead := 2}, {r with secondRead := 2},
      {r with firstLookup := 15}, {r with secondLookup := 15}] do
    if (op.run SDKScalarRecording.ctx bad.env (ledger 19)).isOk then
      throw (IO.userError "registered claim accepted a bad reply")
  IO.println "Scalar registration checked the selected claim, compiled control, five changes and five refusals."
