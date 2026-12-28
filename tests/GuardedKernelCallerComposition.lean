import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit guardedKernelInputs where
  private enabled : Bool
  private color : Bytes32
  private isUnshielded : Bool
end

noctium_contract GuardedKernelChild where
  entry inspect uses guardedKernelInputs arguments [enabled, color, isUnshielded] where
    when disclose(enabled) readSelf as own
    when disclose(enabled) readCaller as (present, isContract, contractId, userId)
    when disclose(enabled) tokenBalance(disclose(color), disclose(isUnshielded)) as amount
    return selfAddress : Bytes32 := own
    return hasCaller : Bool := present
    return contractCaller : Bool := isContract
    return callerContract : Bytes32 := contractId
    return callerUser : Bytes32 := userId
    return tokenBalance : UInt 128 := amount
  end
end

noctium_circuit guardedKernelForwardInputs where
  public target : Bytes32
  public color : Bytes32
  private opening : Native
  private expectedSelf : Bytes32
  private expectedParent : Bytes32
  private expectedBalance : UInt 128
end

noctium_contract GuardedKernelParent where
  cell observedCaller : Bytes32
  entry forward uses guardedKernelForwardInputs where
    claimContractCall(target, disclose(callCommitment(GuardedKernelChild,
      "inspect", opening, [true, color, true],
      [expectedSelf, true, true, expectedParent, bytes32(""), expectedBalance])))
    write observedCaller := disclose(expectedParent)
  end
end

#guard match GuardedKernelChild.entrypoints with
  | [entrypoint] =>
      (Backend.Native.expectedEntrypoint GuardedKernelChild.state entrypoint).isOk &&
        (Backend.Zkir.lowerEntrypoint GuardedKernelChild.state entrypoint).isOk
  | _ => Bool.false

#guard match GuardedKernelParent.entrypoints with
  | [entrypoint] =>
      (Backend.Native.expectedEntrypoint GuardedKernelParent.state entrypoint).isOk &&
        (Backend.Zkir.lowerEntrypoint GuardedKernelParent.state entrypoint).isOk
  | _ => Bool.false
