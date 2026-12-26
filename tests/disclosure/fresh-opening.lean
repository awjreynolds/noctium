import Noctium.Frontend

open scoped Noctium
open Noctium

private def schema : Types.CompositeEnv := {}
private def scalarType : Types.CompositeType := .scalar .native

/-- undisclosed private parameter 'opening' -/
#guard_msgs (substring := true) in
noctium_circuit missingPremise where
  private secret : Native
  private opening : Native
  output digest : Native := transientCommitFab(schema, scalarType, opening, [secret])
end

/-- undisclosed private parameter 'opening' -/
#guard_msgs (substring := true) in
noctium_circuit missingPersistentPremise where
  private secret : Native
  private opening : Bytes32
  output digest : Bytes32 := persistentCommitFab(schema, scalarType, opening, [secret])
end

/-- error: fresh opening requires a direct private input -/
#guard_msgs (substring := true) in
noctium_circuit publicOpening where
  private secret : Native
  public opening : Native
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [secret]))
end

/-- error: fresh opening requires a direct private input -/
#guard_msgs (substring := true) in
noctium_circuit constantOpening where
  private secret : Native
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, 9, [secret]))
end

/-- error: fresh opening requires a direct private input -/
#guard_msgs (substring := true) in
noctium_circuit aliasedOpening where
  private secret : Native
  let opening : Native := add(secret, 1)
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [secret]))
end

/-- error: fresh opening requires the exact opening type without coercion -/
#guard_msgs (substring := true) in
noctium_circuit narrowedOpening where
  private secret : Native
  private opening : UInt 8
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [secret]))
end

/-- error: fresh opening requires the exact opening type without coercion -/
#guard_msgs (substring := true) in
noctium_circuit shortOpening where
  private secret : Native
  private opening : Bytes 31
  output digest : Bytes32 := assumeFreshOpening(persistentCommitFab(schema, scalarType, opening, [secret]))
end

/-- error: fresh opening must have a single use -/
#guard_msgs (substring := true) in
noctium_circuit reusedOpening where
  private secret : Native
  private opening : Native
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [secret]))
  output leak : Native := disclose(opening)
end

/-- error: fresh opening must have a single use -/
#guard_msgs (substring := true) in
noctium_circuit dependentPayload where
  private opening : Native
  let alias : Native := opening
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [alias]))
end

/-- error: fresh commitment payload requires direct circuit inputs -/
#guard_msgs (substring := true) in
noctium_circuit privateBranch where
  private enabled : Bool
  private opening : Native
  output digest : Native := assumeFreshOpening(transientCommitFab(
    schema, scalarType, opening, [select(enabled, 0, 1)]))
end

/-- error: fresh commitment payload requires direct circuit inputs -/
#guard_msgs (substring := true) in
noctium_circuit aliasedPayload where
  private secret : Native
  private opening : Native
  let computed : Native := add(secret, 1)
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [computed]))
end

/-- error: assumeFreshOpening requires a persistent or transient FAB commitment -/
#guard_msgs (substring := true) in
noctium_circuit ordinaryHash where
  private secret : Bytes32
  output digest : Bytes32 := assumeFreshOpening(persistentHash32(secret))
end

/-- undisclosed private parameter 'secret' -/
#guard_msgs (substring := true) in
noctium_circuit unrelatedDisclosure where
  private secret : Native
  private opening : Native
  output digest : Native := assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [secret]))
  output leak : Native := secret
end

noctium_circuit guardedCommitment where
  private enabled : Bool
  private secret : Native
  private opening : Bytes32
  output digest : Bytes32 := assumeFreshOpening(persistentCommitFab(schema, scalarType, opening, [secret]))
end

/-- undisclosed private control from parameter 'enabled' -/
#guard_msgs (substring := true) in
noctium_contract GuardedCommitment where
  entry apply uses guardedCommitment where
    when enabled emitEvent(ShieldedSpend, nullifier := digest)
  end
end
