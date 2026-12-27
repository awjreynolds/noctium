import proofs.SDKPairWitnessImpact
import proofs.SDKPairWitnessVerification

open Lean Noctium Noctium.Verification Noctium.SDKPairWitnessVerification

run_cmd do
  let env ← getEnv
  for root in [``source_layout, ``claim_result, ``accepted, ``functional, ``privacy] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairWitness source theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def runClaim (env : EvalEnv) :=
  subject.entry.run context env (ledger 17)

private def fields (expected amount okay reply flag : Nat) : EvalEnv :=
  [("expected", .uint 255 expected), ("request.amount", .native amount),
   ("request.okay", .native okay), ("$helper7", .native reply), ("$helper8", .native flag)]

-- The same public statement has both successful and failing private replies.
-- The successful-only policy excludes this observable difference.
example :
    let good : Invocation := ⟨context, fields 7 0 0 7 1, ledger 17⟩
    let bad : Invocation := ⟨context, fields 7 0 0 7 0, ledger 17⟩
    subject.admissible good ∧ subject.admissible bad ∧ subject.publicEquivalent good bad ∧
      subject.execute good = .ok (result 7, ledger 7) ∧
      subject.execute bad = .error "circuit constraint failed" ∧
      ¬ policy.privacy.scope.covers (subject.execute good) (subject.execute bad) := by
  intro good bad
  let a : Request := ⟨7, ⟨0, Bool.false⟩, ⟨7, Bool.true⟩⟩
  let b : Request := ⟨7, ⟨0, Bool.false⟩, ⟨7, Bool.false⟩⟩
  have rejected : subject.execute bad = .error "circuit constraint failed" :=
    claim_result context rfl b 17
  refine ⟨⟨⟨17, rfl⟩, rfl, a, rfl⟩, ⟨⟨17, rfl⟩, rfl, b, rfl⟩, ⟨rfl, rfl, rfl⟩,
    claim_result context rfl a 17, rejected, ?_⟩
  rw [rejected]
  simp [policy, ObservationScope.covers]

private def checkSource : Except String Unit := do
  for (expected, amount, okay) in [(0, 255, 1), (7, 0, 0), (7, 255, 1), (255, 0, 0)] do
    let (out, after) ← runClaim (fields expected amount okay expected 1)
    unless out == [("result.amount", .native expected), ("result.okay", .native 1)] &&
        after.cells == [("total", .uint 255 expected)] do
      throw "wrong PairWitness disclosed result or final total"
  for env in [fields 7 0 0 6 1, fields 7 0 0 7 0] do
    let .error "circuit constraint failed" := runClaim env |
      throw "wrong PairWitness rejection for a typed reply"
  let good := fields 7 0 0 7 1
  for (env, reason) in [
      (fields 256 0 0 7 1, "noncanonical input 'expected'"),
      (fields 7 256 0 7 1, "scalar conversion exceeds unsigned bound"),
      (fields 7 0 2 7 1, "scalar conversion exceeds unsigned bound"),
      (fields 7 0 0 256 1, "scalar conversion exceeds unsigned bound"),
      (fields 7 0 0 7 2, "scalar conversion exceeds unsigned bound"),
      (good.drop 1, "missing input 'expected'"), (good.take 4, "missing input '$helper8'"),
      (("$helper7", .native 7) :: good, "duplicate input value"),
      (("unknown", .native 7) :: good, "undeclared input value 'unknown'"),
      (("expected", .native 7) :: good.drop 1, "input type mismatch for 'expected'")] do
    match runClaim env with
    | .ok _ => throw "accepted malformed PairWitness source inputs"
    | .error message => unless message == reason do throw message

/-- Compare the named operation and its flattened argument and reply slots
across generated files. This check does not establish native semantics. -/
private def checkLayout (plan binding control call : Json) : Except String Unit := do
  let target := json% {"contractName":"TypedWitness.PairWitness","entrypoint":"claim",
    "kind":"entrypoint","nativeCircuitFile":"TypedWitness.PairWitness.claim.zkir",
    "targetProfile":"midnight-ledger-10-zkir-4.0.0-rc.2"}
  let inputs := json% [
    {"name":"expected","type":"UIntRange<256>","visibility":"public"},
    {"name":"request.amount","type":"Native","visibility":"private"},
    {"name":"request.okay","type":"Native","visibility":"private"},
    {"name":"$helper7","type":"Native","visibility":"private"},
    {"name":"$helper8","type":"Native","visibility":"private"}]
  let circuit ← plan.getObjVal? "circuit"
  for key in ["contractName", "entrypoint", "nativeCircuitFile"] do
    unless (← plan.getObjVal? key) == (← target.getObjVal? key) do
      throw "unexpected PairWitness operation identity"
  unless (← plan.getObjVal? "target") == (← target.getObjVal? "targetProfile") &&
      (← binding.getObjVal? "target") == target &&
      (← circuit.getObjValAs? String "name") == "TypedWitness.pairRelation" &&
      (← circuit.getObjVal? "inputs") == inputs && (← binding.getObjVal? "circuitInputs") == inputs &&
      (← binding.getObjVal? "calls") == (json% [{"name":"pair","ordinal":"0","path":["s0d1","s0d0"],
        "inputs":["$helper7","$helper8"],"resultType":"Aggregate:t0","site":"fetch-pair"}]) &&
      (← binding.getObjVal? "nativeRelation") == call &&
      (← Json.parse (← control.getObjValAs? String "binding")) == binding do
    throw "PairWitness generated witness layout mismatch"
  unless (plan.getObjVal? "callInputs").isOk == Bool.false &&
      (plan.getObjVal? "returns").isOk == Bool.false &&
      (binding.getObjVal? "callInputs").isOk == Bool.false &&
      (← call.getObjVal? "inputs") == Json.arr #[] && (← call.getObjVal? "outputs") == Json.arr #[] do
    throw "unexpected committed PairWitness arguments or returns"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let loadArtifact := fun (suffix : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness.PairWitness.claim." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let plan ← loadArtifact "impact.json"
  unless Noctium.SDKPairWitnessImpact.identified plan &&
      Noctium.Verification.ImpactScheduleComparison.«matches» 4 plan Noctium.SDKPairWitnessImpact.referencePlan do
    throw (IO.userError "unexpected PairWitness plan")
  let binding ← loadArtifact "witness.json"
  let control ← loadArtifact "witness.control.json"
  let call ← loadArtifact "zkir"
  IO.ofExcept checkSource
  IO.ofExcept (checkLayout plan binding control call)
  let sibling := plan.setObjVal! "contractName" (toJson "TypedWitness.PairCallArguments")
  let argsPlan := plan.setObjVal! "callInputs" (json% ["request.amount","request.okay"])
  let committed := plan.setObjVal! "returns" (json% [{"name":"amount"}])
  for (changed, reason) in [(sibling, "unexpected PairWitness operation identity"),
      (argsPlan, "unexpected committed PairWitness arguments or returns"),
      (committed, "unexpected committed PairWitness arguments or returns")] do
    match checkLayout changed binding control call with
    | .error message => unless message == reason do throw (IO.userError message)
    | .ok _ =>
      throw (IO.userError "accepted crossed PairWitness operation or call ABI")
  IO.println "PairWitness.claim checked 5 source theorems, 4 successes, 12 source refusals and 3 layout refusals."
