import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit strictTimeInput where
  private cutoff : UInt 64
  private enabled : Bool
end

noctium_contract StrictTimeCallee where
  entry observe uses strictTimeInput arguments [cutoff, enabled] where
    when disclose(enabled) blockTimeBefore(disclose(cutoff)) as before
    when disclose(enabled) blockTimeAfter(disclose(cutoff)) as after
    return beforeCutoff : Bool := before
    return afterCutoff : Bool := after
  end
end

noctium_circuit strictTimeCallInput where
  private cutoff : UInt 64
  private enabled : Bool
  private target : Bytes32
  private opening : Native
  private expectedBefore : Bool
  private expectedAfter : Bool
end

noctium_contract StrictTimeCaller where
  entry claim uses strictTimeCallInput arguments
      [cutoff, enabled, target, opening, expectedBefore, expectedAfter] where
    when disclose(enabled) claimContractCall(disclose(target),
      disclose(callCommitment(StrictTimeCallee, "observe", opening,
        [cutoff, enabled], [expectedBefore, expectedAfter])))
  end
end
