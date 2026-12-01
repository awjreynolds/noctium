import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit forestLeafInput where
  private enabled : Bool
end

noctium_contract ForestLeaf where
  cell seen : Bytes32
  entry inspect uses forestLeafInput arguments [enabled] where
    when disclose(enabled) readCaller as (present, isContract, callerContract, callerUser)
    when disclose(enabled) write seen := callerContract
    return observed : Bytes32 := callerContract
    return observedContract : Bool := isContract
  end
end

noctium_circuit forestMiddleInput where
  private enabled : Bool
  private targetC : Bytes32
  private openingBC : Native
  private expectedC : Bytes32
end

noctium_contract ForestMiddle where
  cell seen : Bytes32
  entry forward uses forestMiddleInput arguments [enabled, targetC, openingBC, expectedC] where
    when disclose(enabled) readCaller as (present, isContract, callerContract, callerUser)
    when disclose(enabled) write seen := callerContract
    when disclose(enabled) claimContractCall(disclose(targetC),
      disclose(callCommitment(ForestLeaf, "inspect", openingBC,
        [enabled], [expectedC, true])))
    return observed : Bytes32 := callerContract
    return observedContract : Bool := isContract
  end
end

noctium_circuit forestRootInput where
  private enabled : Bool
  private targetB : Bytes32
  private targetC : Bytes32
  private openingAB : Native
  private openingBC : Native
  private expectedB : Bytes32
  private expectedC : Bytes32
end

noctium_contract ForestRoot where
  entry start uses forestRootInput arguments [enabled, targetB, targetC,
      openingAB, openingBC, expectedB, expectedC] where
    when disclose(enabled) claimContractCall(disclose(targetB),
      disclose(callCommitment(ForestMiddle, "forward", openingAB,
        [enabled, targetC, openingBC, expectedC], [expectedB, true])))
  end
end
