import proofs.SDKPairCallerImpact
import proofs.SDKPairCallerVerification

open Lean Noctium Noctium.SDKPairComposition Noctium.SDKPairCallerVerification

run_cmd do
  let env ← getEnv
  for root in [``caller_layout, ``evaluation, ``accepted, ``dispatch_rejected, ``functional, ``privacy] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing caller theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context (oracle : List Nat → Except String Nat) : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unexpected oracle",
   transientHash := oracle}

/-- Synthetic oracles distinguish scope and error handling. They do not model
the cryptographic properties of the runtime hash. -/
private def sourceChecks : Except String Unit := do
  let route := List.range 32
  let left : Forward := ⟨⟨0, by decide⟩, ⟨255, Bool.false⟩, 0⟩
  let right : Forward := ⟨⟨Field.modulus - 1, by decide⟩, ⟨0, Bool.true⟩, 255⟩
  let selector := EntryPointHash.hash SDKPairArgumentsVerification.subject.entry.name
  let shared := context (fun _ => .ok 42)
  let visible := context (fun fields => .ok (fields.headD 0))
  for (f, fields) in [(left, [0, 255, 0, 0]), (right, [Field.modulus - 1, 0, 1, 255])] do
    let exactInput := context (fun observed =>
      if observed == fields then .ok 17 else .error "wrong transient hash input")
    unless (← evaluate exactInput f route) == (route, selector, 17) do
      throw "unexpected caller observation"
    let .error "reference evaluator does not execute cross-contract claims" :=
      caller.run exactInput f.env (routeState route) | throw "unexpected reference dispatch result"
  unless left.fields != right.fields && release shared left == release shared right &&
      (← evaluate shared left route) == (← evaluate shared right route) do
    throw "equal successful releases gave different observations"
  unless release visible left != release visible right &&
      (← evaluate visible left route) != (← evaluate visible right route) do
    throw "unequal digest releases did not distinguish observations"
  for badRoute in [route.tail, 0 :: route, 256 :: route.tail] do
    let .error "state cell type mismatch 'route'" := evaluate shared left badRoute |
      throw "wrong malformed route refusal"
  let .error "oracle failed" := evaluate (context fun _ => .error "oracle failed") left route |
    throw "lost hash oracle error"
  let .error "transient_hash oracle returned noncanonical value" :=
    evaluate (context fun _ => .ok Field.modulus) right route | throw "accepted noncanonical digest"
  let partialOracle := context fun fields =>
    if fields == left.fields then .ok 42 else .error "excluded failure"
  discard (evaluate partialOracle left route)
  let .error "excluded failure" := evaluate partialOracle right route |
    throw "missing successful versus failed inspection boundary"

private def layout (plan : Json) : Except String Unit := do
  unless (← plan.getObjValAs? String "contractName") == "TypedWitness.PairCaller" &&
      (← plan.getObjValAs? String "entrypoint") == "forward" &&
      (← plan.getObjValAs? String "nativeCircuitFile") == "TypedWitness.PairCaller.forward.zkir" &&
      (← plan.getObjValAs? String "target") == "midnight-ledger-10-zkir-4.0.0-rc.2" &&
      (← plan.getObjVal? "guards") == (json% []) &&
      (← plan.getObjVal? "state") == (json% [{"kind":{"cell":"Bytes<32>"},"name":"route"}]) &&
      (← plan.getObjVal? "constructor") == (json% {
        "parameters":[{"name":"route","type":"Bytes<32>"}],
        "initializers":[{"state":"route","type":"Bytes<32>","value":{
          "kind":"scalarExpression","expression":{"name":"route","tag":"reference"}}}]}) &&
      (← plan.getObjVal? "circuit") == (json% {
        "sharedBindings":[], "name":"TypedWitness.pairClaimInputs", "constraints":[], "outputs":[],
        "inputs":[{"name":"opening","type":"Native","visibility":"private"},
          {"name":"requestAmount","type":"UIntRange<256>","visibility":"private"},
          {"name":"requestOkay","type":"Bool","visibility":"private"},
          {"name":"expected","type":"UIntRange<256>","visibility":"private"}]}) do
    throw "wrong caller source boundary"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let file := System.FilePath.mk dir / "TypedWitness.PairCaller.forward.impact.json"
  let plan ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  unless Noctium.SDKPairCallerImpact.matchesPlan plan do
    throw (IO.userError "unexpected PairCaller plan")
  IO.ofExcept sourceChecks
  IO.ofExcept (layout plan)
  let circuit ← IO.ofExcept (plan.getObjVal? "circuit")
  let inputs ← IO.ofExcept (circuit.getObjValAs? (Array Json) "inputs")
  let changed := fun xs => plan.setObjVal! "circuit" (circuit.setObjVal! "inputs" (.arr xs))
  for wrong in [plan.setObjVal! "contractName" (json% "TypedWitness.PairCallArguments"),
      plan.setObjVal! "entrypoint" (json% "claim"), plan.setObjVal! "state" (json% []),
      plan.setObjVal! "guards" (json% [true]),
      plan.setObjVal! "constructor" (json% {"parameters":[],"initializers":[]}), changed (inputs.swapIfInBounds 1 3),
      changed (inputs.set! 0 (inputs[0]!.setObjVal! "visibility" (.str "public")))] do
    let .error "wrong caller source boundary" := layout wrong |
      throw (IO.userError "wrong refusal for changed caller boundary")
  IO.println "PairCaller.forward checked six source theorems, route and oracle failures, explicit digest release, rejected reference dispatch and seven plan mutations."
