import proofs.SDKPairRegistration

open Lean Noctium Noctium.Helpers Noctium.SDKPairRegistration

run_cmd do
  for root in [``preservation, ``witness_preservation, ``arguments_preservation] do
    let .thmInfo proof ← getConstInfo root | throwError "expected a theorem {root}"
    unless proof.levelParams.isEmpty do throwError "unexpected universe parameters for {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def compilePair (program : Program) : IO Witness.Compiled :=
  IO.ofExcept ((Witness.compile program "pair" "TypedWitness.pairRelation" "").mapError (·.message))

private def bound (withArguments : _root_.Bool) (compiled : Witness.Compiled) : IO Witness.Compiled :=
  IO.ofExcept ((bindClaim withArguments compiled).mapError (·.message))

private def checkArtifacts (dir : System.FilePath) (name : String)
    (linked : Witness.Compiled) : IO Unit := do
  let readArtifact := fun suffix => IO.FS.readFile (dir / ("TypedWitness." ++ name ++ ".claim." ++ suffix))
  let control ← IO.ofExcept (Json.parse (← readArtifact "witness.control.json"))
  let relation ← IO.ofExcept (Json.parse (← readArtifact "zkir"))
  let binding ← readArtifact "witness.json"
  let actualRelation ← IO.ofExcept (linked.binding.getObjVal? "nativeRelation")
  unless linked.plan == control && linked.binding.compress ++ "\n" == binding &&
      actualRelation == relation do
    throw (IO.userError s!"registration differs from emitted {name} claim")

/-- A stage key is erased from the native circuit but survives in the host plan. -/
private def stageMutant (p : Program) : IO Program := do
  let [fetch, claim] := p.declarations | throw (IO.userError "missing pair helper declarations")
  let [call, checkAmount, checkFlag, .stage capability key ty value, ret] := claim.body
    | throw (IO.userError "missing pair private stage")
  unless key == "cache/last" do throw (IO.userError "wrong original stage key")
  return {p with declarations := [fetch, {claim with
    body := [call, checkAmount, checkFlag, .stage capability "cache/other" ty value, ret]}]}

private def routeMutant (p : Program) : IO Program := do
  let [signature] := p.witnesses | throw (IO.userError "missing pair provider signature")
  unless signature.operation == "noctium.pair.v1" do throw (IO.userError "wrong original provider route")
  return {p with witnesses := [{signature with operation := "noctium.other.v1"}]}

private def checkHostMutants (withArguments : _root_.Bool) (original modifiedStage route : Witness.Compiled) :
    IO Unit := do
  let staged ← bound withArguments modifiedStage
  unless staged.binding == original.binding && staged.plan != original.plan do
    throw (IO.userError "changed stage did not stay confined to the host plan")
  let routed ← bound withArguments route
  unless routed.binding != original.binding && routed.plan != original.plan do
    throw (IO.userError "changed route did not affect both the binding and host plan")

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def checkInvocation (entrypoint : Entrypoint) (expectedOut : EvalEnv) : IO Unit := do
  let ledger := SDKPairWitnessVerification.ledger
  let request : SDKPairWitnessVerification.Request := ⟨14, ⟨7, Bool.false⟩, ⟨14, Bool.true⟩⟩
  let .ok (out, after) := entrypoint.run context request.env (ledger 19)
    | throw (IO.userError "registered claim refused a valid reply")
  unless out == expectedOut && after == ledger 14 do
    throw (IO.userError "registered claim changed the output or total")
  for reply in [⟨15, Bool.true⟩, ⟨14, Bool.false⟩] do
    if (entrypoint.run context {request with answer := reply}.env (ledger 19)).isOk then
      throw (IO.userError "registered claim accepted a bad reply")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  unless checked do throw (IO.userError "registration or replay disagreed with the pair claims")
  let p := TypedWitness.pairProgram
  let compiled ← compilePair p
  let witnessClaim ← bound Bool.false compiled
  let argumentClaim ← bound Bool.true compiled
  checkArtifacts (.mk dir) "PairWitness" witnessClaim
  checkArtifacts (.mk dir) "PairCallArguments" argumentClaim
  unless witnessClaim.plan != argumentClaim.plan do
    throw (IO.userError "bound plans failed to distinguish the two claim wrappers")
  for altered in [
      {compiled with circuit := {compiled.circuit with name := "TypedWitness.other"}},
      {compiled with circuit := {compiled.circuit with inputs := compiled.circuit.inputs.reverse}},
      {compiled with calls := []}] do
    if matchesRegistration altered then throw (IO.userError "registration admitted crossed name, inputs or calls")
  let modifiedStage ← compilePair (← stageMutant p)
  let route ← compilePair (← routeMutant p)
  unless matchesRegistration modifiedStage do throw (IO.userError "stage change altered registration before binding")
  checkHostMutants Bool.false witnessClaim modifiedStage route
  checkHostMutants Bool.true argumentClaim modifiedStage route
  checkInvocation {SDKPairWitnessVerification.subject.entry with circuit := compiled.circuit}
    (SDKPairWitnessVerification.result 14)
  checkInvocation {SDKPairArgumentsVerification.subject.entry with circuit := compiled.circuit}
    (SDKPairArgumentsVerification.result 14)
  IO.println "Pair registration checked both claims, compiled controls, five changes and four refusals."
