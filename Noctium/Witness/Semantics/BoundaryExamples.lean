import Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

private def boundaryExampleContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

private def boundaryReadSignature : WitnessSignature := {
  name := "cache", operation := "private_state.read.v1", capability := "private",
  privateKey := some "cache", result := .scalar .native
}

private def boundaryExampleDeclaration : Declaration := {
  id := ⟨0, 0⟩, name := "example", result := .scalar .native,
  body := [
    .stage "private" "cache" (.scalar .native) (.native 1),
    .return (some (.witnessCall "read-cache" "cache" []))
  ]
}

private def boundaryExampleProgram : Program := {
  witnesses := [boundaryReadSignature], declarations := [boundaryExampleDeclaration]
}

#guard match Helpers.syntacticPreflight {} boundaryExampleProgram with
  | .ok _ => true
  | .error _ => false

#guard match Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram boundaryExampleProgram) with
  | .ok _ => true
  | .error _ => false

private def boundaryExampleGrants : HostGrants := {
  providers := [{name := "cache", operation := "private_state.read.v1", capability := "private", privateKey := some "cache"}],
  stateWrites := [("private", "cache")]
}

private def boundaryExampleRun (grants : HostGrants) (reply : WitnessReply) :=
  evalBody 12 boundaryExampleProgram boundaryExampleContext grants (fun _ => reply)
    boundaryExampleDeclaration [] boundaryExampleDeclaration.body
    {mode := .record, path := [boundaryExampleDeclaration.id]}

-- An admitted source run stages a value and receives the same value through READ.
#guard match (boundaryExampleRun boundaryExampleGrants (.value (.scalar (.native 1)))).1 with
  | .ok (.scalar (.native 1)) => true
  | _ => false

#guard (boundaryExampleRun boundaryExampleGrants (.value (.scalar (.native 1)))).2.boundaryRejections == []

#guard (boundaryExampleRun boundaryExampleGrants (.value (.scalar (.native 1)))).2.cursor == 1

#guard (boundaryExampleRun boundaryExampleGrants (.value (.scalar (.native 1)))).2.journal ==
  [("cache", .scalar (.native 1))]

-- Terminal provider failure consumes a record and stays inside failure admission.
#guard match (boundaryExampleRun boundaryExampleGrants (.failure "terminal")).1 with
  | .error message => message == "terminal"
  | .ok _ => false

#guard (boundaryExampleRun boundaryExampleGrants (.failure "terminal")).2.boundaryRejections == []

#guard (boundaryExampleRun boundaryExampleGrants (.failure "terminal")).2.cursor == 1

-- A rejected staged READ records no provider event and excludes the one-shot run.
#guard (boundaryExampleRun boundaryExampleGrants (.value (.scalar (.native 2)))).2.boundaryRejections ==
  [.providerCallback]

#guard (boundaryExampleRun boundaryExampleGrants (.value (.scalar (.native 2)))).2.cursor == 0

#guard (boundaryExampleRun boundaryExampleGrants (.value (.scalar (.native 2)))).2.tape.length == 0

-- Denied writes and stage-only casts have explicit nonempty rejection traces.
#guard (boundaryExampleRun {boundaryExampleGrants with stateWrites := []}
  (.value (.scalar (.native 1)))).2.boundaryRejections == [.stageWrite]

#guard (stageCast boundaryExampleProgram boundaryExampleContext (.scalar .native) .unit {}).2.boundaryRejections == [.stageCast]

#guard (stageCast boundaryExampleProgram boundaryExampleContext .unit .unit {}).2.boundaryRejections == [.stageCast]

#guard
  let before : MachineState := {}
  let after := (stageContinue boundaryExampleGrants "private" "cache" (.scalar (.native 1)) before (pure .unit) before).2
  before.journal == [] && after.tape == [] && after.cursor == 0 &&
    after.journal == [("cache", .scalar (.native 1))] &&
    after.stagedState == [("cache", .scalar (.native 1))]

-- Malformed typed callbacks are distinct from accepted terminal provider failures.
private def boundaryMalformedReplyRun :=
  sourceProviderReply {} boundaryExampleContext (fun _ => .value .unit)
    {name := "malformed", operation := "example.lookup.v1", capability := "lookup",
      result := .scalar .native}
    {name := "malformed", operation := "example.lookup.v1", capability := "lookup",
      privateKey := none, stagedState := [], arguments := []} {}

#guard match boundaryMalformedReplyRun.1 with | .ok (.value .unit) => true | _ => false

#guard boundaryMalformedReplyRun.2.boundaryRejections == [.providerCallback]

#guard boundaryMalformedReplyRun.2.cursor == 0

#guard boundaryMalformedReplyRun.2.tape.length == 0

private def boundaryNestedAssertionRun := Id.run do
  let child : Declaration := {
    id := ⟨0, 0⟩, name := "child", body := [.assert (.bool false)]}
  let parent : Declaration := {
    id := ⟨0, 1⟩, name := "parent", body := [.evaluate (.call "child" [])]}
  let program : Program := {declarations := [child, parent]}
  return evalBody 12 program boundaryExampleContext {} (fun _ => .failure "unused")
    parent [] parent.body {mode := .record, path := [parent.id]}

#guard match boundaryNestedAssertionRun.1 with | .error _ => true | .ok _ => false

#guard boundaryNestedAssertionRun.2.boundaryRejections == []

#guard boundaryNestedAssertionRun.2.cursor == 0

private def comparedExecution (reply : WitnessReply) : ExecutionObservation := {
  result := .success .unit, cursor := 2, journal := [], stagedState := []
  tape := [WitnessReply.value .unit, reply].mapIdx fun ordinal reply => {
    ordinal, site := "read", name := "cache", path := [], operation := "private_state.read.v1"
    capability := "private", privateKey := some "cache", resultType := .scalar .native, arguments := [], reply}}

#guard sameExecution (comparedExecution (.value .unit)) (comparedExecution (.value .unit))
#guard !sameExecution (comparedExecution (.value .unit)) (comparedExecution (.value (.scalar (.native 1))))
#guard !sameExecution (comparedExecution (.value .unit)) {comparedExecution (.value .unit) with cursor := 1}
#guard !sameExecution (comparedExecution (.value .unit)) {comparedExecution (.value .unit) with result := .failure "other"}

end Noctium.Witness.Semantics.Internal
