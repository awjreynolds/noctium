import proofs.SDKPairArgumentsImpact
import proofs.SDKPairArgumentsVerification

open Lean Noctium Noctium.Verification Noctium.SDKPairArgumentsVerification

run_cmd do
  let env ← getEnv
  for root in [``source_layout, ``argument_values, ``claim_result, ``accepted, ``functional, ``privacy] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairCallArguments theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

-- Equal successful source observations do not imply equal call arguments.
example :
    let left : Request := ⟨14, ⟨7, Bool.true⟩, ⟨14, Bool.true⟩⟩
    let right : Request := ⟨14, ⟨255, Bool.false⟩, ⟨14, Bool.true⟩⟩
    selectedArguments left.env ≠ selectedArguments right.env ∧
      subject.publicInputs left.env = subject.publicInputs right.env ∧
      subject.entry.run context left.env (ledger 0) = subject.entry.run context right.env (ledger 0) := by
  intro left right
  refine ⟨?_, rfl, ?_⟩
  · rw [argument_values, argument_values]
    intro same
    simp [arguments, left, right] at same
  · rw [claim_result context rfl left, claim_result context rfl right]

private def sourceChecks : Except String Unit := do
  for (expected, amount, flag) in [(0, 255, Bool.true), (14, 7, Bool.true),
      (14, 255, Bool.false), (255, 0, Bool.false)] do
    let request : Pair := ⟨amount, flag⟩
    let r : Request := ⟨expected, request, ⟨expected, Bool.true⟩⟩
    let (out, after) ← subject.entry.run context r.env (ledger 17)
    unless selectedArguments r.env == some (arguments r) &&
        out == [("result.amount", .native expected.val), ("result.okay", .native 1),
          ("amount", .uint 255 expected.val)] && after.cells == [("total", .uint 255 expected.val)] do
      throw "wrong source call arguments, return or write"
    let (sibling, _) ← SDKPairWitnessVerification.subject.entry.run context r.env (ledger 17)
    if sibling == out then throw "missing distinguishing return"
  for answer in ([⟨13, Bool.true⟩, ⟨14, Bool.false⟩] : List Pair) do
    let r : Request := ⟨14, ⟨7, Bool.true⟩, answer⟩
    let .error "circuit constraint failed" := subject.entry.run context r.env (ledger 17) |
      throw "accepted wrong provider response"

/-- These checks bind the generated interfaces. The decoded execution proof
and native communication commitment require separate evidence. -/
private def layout (plan binding control call : Json) : Except String Unit := do
  let target := json% {"contractName":"TypedWitness.PairCallArguments","entrypoint":"claim",
    "kind":"entrypoint","nativeCircuitFile":"TypedWitness.PairCallArguments.claim.zkir",
    "targetProfile":"midnight-ledger-10-zkir-4.0.0-rc.2"}
  let names := json% ["request.amount","request.okay"]
  for key in ["contractName", "entrypoint", "nativeCircuitFile"] do
    unless (← plan.getObjVal? key) == (← target.getObjVal? key) do throw "crossed declaration"
  unless (← plan.getObjVal? "target") == (← target.getObjVal? "targetProfile") &&
      (← plan.getObjVal? "callInputs") == names &&
      (← plan.getObjVal? "returns") == (json% [{"name":"amount","type":"UIntRange<256>",
        "visibility":"public","expression":{"tag":"cast","type":"UIntRange<256>",
        "value":{"tag":"reference","name":"result.amount"}}}]) do
    throw "wrong PairCallArguments plan arguments or return"
  unless (← binding.getObjVal? "target") == target &&
      (← binding.getObjVal? "callInputs") == names &&
      (← binding.getObjVal? "inputBindings") == (json% [
        {"name":"expected","type":"UIntRange<256>","inputs":["expected"]},
        {"name":"request","type":"Aggregate:t0","inputs":["request.amount","request.okay"]}]) &&
      (← binding.getObjVal? "calls") == (json% [{"name":"pair","ordinal":"0","path":["s0d1","s0d0"],
        "inputs":["$helper7","$helper8"],"resultType":"Aggregate:t0","site":"fetch-pair"}]) &&
      (← binding.getObjVal? "nativeRelation") == call &&
      (← Json.parse (← control.getObjValAs? String "binding")) == binding do
    throw "wrong PairCallArguments binding"
  unless (← call.getObjVal? "inputs") == (json% [
      {"type":"Scalar<BLS12-381>","name":"%input_request.amount"},
      {"type":"Scalar<BLS12-381>","name":"%input_request.okay"}]) &&
      (← call.getObjVal? "outputs") == (json% ["Scalar<BLS12-381>"]) &&
      (← call.getObjValAs? _root_.Bool "do_communications_commitment") do
    throw "wrong PairCallArguments call header"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let readArtifact := fun (suffix : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness.PairCallArguments.claim." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let plan ← readArtifact "impact.json"
  unless Noctium.SDKPairArgumentsImpact.matchesPlan plan do
    throw (IO.userError "unexpected PairArguments plan")
  let binding ← readArtifact "witness.json"
  let control ← readArtifact "witness.control.json"
  let call ← readArtifact "zkir"
  IO.ofExcept sourceChecks
  IO.ofExcept (layout plan binding control call)
  let sibling := plan.setObjVal! "contractName" (json% "TypedWitness.PairWitness")
  let .error "crossed declaration" := layout sibling binding control call |
    throw (IO.userError "wrong refusal for a sibling plan")
  for wrong in [
      plan.setObjVal! "callInputs" (json% ["request.okay","request.amount"]),
      plan.setObjVal! "callInputs" (json% ["$helper7","$helper8"]),
      plan.setObjVal! "returns" (json% []),
      plan.setObjVal! "returns" (json% [{"name":"amount","type":"Native","visibility":"public"}])] do
    let .error "wrong PairCallArguments plan arguments or return" := layout wrong binding control call |
       throw (IO.userError "accepted changed plan")
  let header ← IO.ofExcept (call.getObjValAs? (Array Json) "inputs")
  for wrong in [call.setObjVal! "inputs" (.arr (header.swapIfInBounds 0 1)),
      call.setObjVal! "outputs" (json% []), call.setObjVal! "do_communications_commitment" (json% false)] do
    let bound := binding.setObjVal! "nativeRelation" wrong
    let linked := control.setObjVal! "binding" (.str bound.compress)
    let .error "wrong PairCallArguments call header" := layout plan bound linked wrong |
       throw (IO.userError "accepted changed call header")
  IO.println "PairCallArguments.claim checked 6 source theorems, 4 successes, 2 failed replies and 8 interface mutations."
