import Noctium.Frontend
import Noctium.Helpers

open scoped Noctium
open Noctium
open Noctium.Types

private def boundedFabHashEnvironment : CompositeEnv := {
  structures := [{id := "BoundedFabHashCommit.Payload", fields := [
    {name := "count", type := .scalar (.uint 6)}
  ]}]
}

private def boundedFabHashPayloadType : CompositeType :=
  .structure "BoundedFabHashCommit.Payload"

noctium_circuit boundedFabHashInputs where
  private count : UIntRange 7
  private persistentOpening : Bytes32
  private transientOpening : Native
  output persistentDigest : Bytes32 := disclose(persistentHashFab(
    boundedFabHashEnvironment, boundedFabHashPayloadType, [count]))
  output persistentCommitDigest : Bytes32 := assumeFreshOpening(persistentCommitFab(
    boundedFabHashEnvironment, boundedFabHashPayloadType, persistentOpening, [count]))
  output transientDigest : Native := disclose(transientHashFab(
    boundedFabHashEnvironment, boundedFabHashPayloadType, [count]))
  output transientCommitDigest : Native := assumeFreshOpening(transientCommitFab(
    boundedFabHashEnvironment, boundedFabHashPayloadType, transientOpening, [count]))
end

private def scalarFabCommitEnvironment : CompositeEnv := {}
private def scalarFabCommitType : CompositeType := .scalar .native
private def scalarFabCommitPayload : Sigma Expr := ⟨.native, .native 41⟩
private def emptyFabCommitType : CompositeType := .vector 0 (.scalar .native)

#guard (validateFabCommitLayout scalarFabCommitEnvironment (.scalar .bool)
  [⟨.bool, .bool Bool.true⟩]).isOk
#guard match (validateFabCommitLayout scalarFabCommitEnvironment (.scalar .bool)
  [scalarFabCommitPayload]) with
  | .error e => e == "unsupported or mismatched mixed FAB field 'payload'"
  | .ok _ => _root_.Bool.false
#guard match (validateFabCommitLayout scalarFabCommitEnvironment scalarFabCommitType
  [scalarFabCommitPayload, scalarFabCommitPayload]) with
  | .error e => e == "mixed FAB field count is outside the source limit or differs from its layout"
  | .ok _ => _root_.Bool.false
#guard match (validateFabHashLayout scalarFabCommitEnvironment scalarFabCommitType
  [scalarFabCommitPayload]) with
  | .error e => e == "mixed FAB hashing requires a structure, tuple or root vector"
  | .ok _ => _root_.Bool.false
#guard match (validateFabCommitLayout scalarFabCommitEnvironment
  (.vector 1 (.scalar .native)) []) with
  | .error e => e == "mixed FAB field count is outside the source limit or differs from its layout"
  | .ok _ => _root_.Bool.false

noctium_circuit scalarFabCommitInputs where
  private payload : Native
  private persistentOpening : Bytes32
  private transientOpening : Native
  output persistentCommitDigest : Bytes32 := assumeFreshOpening(persistentCommitFab(
    scalarFabCommitEnvironment, scalarFabCommitType, persistentOpening, [payload]))
  output transientCommitDigest : Native := assumeFreshOpening(transientCommitFab(
    scalarFabCommitEnvironment, scalarFabCommitType, transientOpening, [payload]))
end

private def countType : CompositeType := .scalar (.uint 6)
private def flagType : CompositeType := .scalar .bool

noctium_circuit leafCommitInputs where
  private count : UIntRange 7
  private flag : Bool
  private persistentOpening : Bytes32
  private transientOpening : Native
  private flagOpening : Bytes32
  output persistentCommitDigest : Bytes32 := assumeFreshOpening(persistentCommitFab(
    scalarFabCommitEnvironment, countType, persistentOpening, [count]))
  output transientCommitDigest : Native := assumeFreshOpening(transientCommitFab(
    scalarFabCommitEnvironment, countType, transientOpening, [count]))
  output flagDigest : Bytes32 := assumeFreshOpening(persistentCommitFab(
    scalarFabCommitEnvironment, flagType, flagOpening, [flag]))
end

noctium_circuit emptyFabCommitInputs where
  private persistentOpening : Bytes32
  private transientOpening : Native
  output persistentCommitDigest : Bytes32 := assumeFreshOpening(persistentCommitFab(
    scalarFabCommitEnvironment, emptyFabCommitType, persistentOpening, []))
  output transientCommitDigest : Native := assumeFreshOpening(transientCommitFab(
    scalarFabCommitEnvironment, emptyFabCommitType, transientOpening, []))
end

/-- undisclosed private parameter 'payload' -/
#guard_msgs (substring := true) in
noctium_circuit rejectsScalarCommitDisclosure where
  private payload : Native
  public opening : Native
  output digest : Native := transientCommitFab(
    scalarFabCommitEnvironment, scalarFabCommitType, opening, [payload])
end

namespace BoundedFabHashCommit

private def payloadWire : Helpers.Wire.Codec := {
  payload := .structure "BoundedFabHashCommit.Payload"
  frameBytes := 1
  composites := boundedFabHashEnvironment
}

noctium_witness_circuit hashPayload using payloadWire where
  private payload : Payload payloadWire
  output digest : Native := disclose(transientHashValue(payload))
end

end BoundedFabHashCommit

noctium_contract BoundedFabHashCommit where
  entry commit uses boundedFabHashInputs where
    return persistentResult : Bytes32 := persistentDigest
    return persistentCommitResult : Bytes32 := persistentCommitDigest
    return transientResult : Native := transientDigest
    return transientCommitResult : Native := transientCommitDigest
  end
  entry scalarCommit uses scalarFabCommitInputs where
    return persistentCommitResult : Bytes32 := persistentCommitDigest
    return transientCommitResult : Native := transientCommitDigest
  end
  entry leafCommit uses leafCommitInputs where
    return persistentCommitResult : Bytes32 := persistentCommitDigest
    return transientCommitResult : Native := transientCommitDigest
    return flagResult : Bytes32 := flagDigest
  end
  entry emptyCommit uses emptyFabCommitInputs where
    return persistentCommitResult : Bytes32 := persistentCommitDigest
    return transientCommitResult : Native := transientCommitDigest
  end
  entry readable uses BoundedFabHashCommit.hashPayload where
    return readableDigest : Native := digest
  end
end
