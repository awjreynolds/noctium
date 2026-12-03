import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit distinctCallerSelfCallee where
end

noctium_contract DistinctCallerB where
  entry inspect uses distinctCallerSelfCallee arguments [] where
    readSelf as own
    readCaller as (present, isContract, callerContract, callerUser)
    return selfAddress : Bytes32 := own
    return callerAddress : Bytes32 := callerContract
  end
end

noctium_circuit distinctCallerSelfParent where
  private target : Bytes32
  private opening : Native
  private expectedSelf : Bytes32
  private expectedCaller : Bytes32
end

noctium_contract DistinctCallerA where
  entry run uses distinctCallerSelfParent arguments
      [target, opening, expectedSelf, expectedCaller] where
    claimContractCall(disclose(target),
      disclose(callCommitment(DistinctCallerB, "inspect", opening,
        [], [expectedSelf, expectedCaller])))
    return observedSelf : Bytes32 := disclose(expectedSelf)
    return observedCaller : Bytes32 := disclose(expectedCaller)
  end
end

private def bytes (value : Nat) : Value :=
  .bytes 32 (List.replicate 32 value)

#guard
  let a := List.replicate 32 17
  let b := List.replicate 32 34
  let context : EvalContext := {
    modulus := Field.modulus,
    poseidon2 := fun _ _ _ => .error "unused",
    ownContractAddress := some b,
    caller := some (.contract a)
  }
  match DistinctCallerB.entrypoints with
  | [ep] =>
    match ep.run context [] {} with
    | .ok (result, _) => result == [
        ("selfAddress", bytes 34), ("callerAddress", bytes 17)]
    | .error _ => Bool.false
  | _ => Bool.false
