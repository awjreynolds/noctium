import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit nestedHistoryPath where
  private owner : Bytes32
  private bucket : Native
end

noctium_circuit nestedHistoryAppend where
  private owner : Bytes32
  private bucket : Native
  private leaf : Native
end

noctium_circuit nestedHistoryGuard where
  private owner : Bytes32
  private bucket : Native
  public enabled : Bool
end

noctium_circuit nestedHistoryProbe where
  private owner : Bytes32
  private bucket : Native
  private digest : Native
  public enabled : Bool
end

noctium_contract GuardedNestedHistory where
  tree archives : Bytes32 => Native => HistoricMerkleTree 2

  entry setup uses nestedHistoryPath where
    member archives[disclose(owner)] as ownerExists
    if eq(ownerExists, false) then {
      insert archives[disclose(owner)] := emptyMap
    } else {
    }
    reset archives[disclose(owner)][disclose(bucket)]
  end

  entry append uses nestedHistoryAppend where
    insertField archives[disclose(owner)][disclose(bucket)] := disclose(leaf)
  end

  entry guardedClear uses nestedHistoryGuard where
    when enabled resetHistory archives[disclose(owner)][disclose(bucket)]
  end

  entry inspect uses nestedHistoryProbe where
    when enabled checkRoot archives[disclose(owner)][disclose(bucket)] against disclose(digest) as known
    return knownRoot : Bool := known
  end
end

#guard GuardedNestedHistory.entrypoints.length == 4
#guard GuardedNestedHistory.entrypoints.all fun entrypoint =>
  (Backend.Native.expectedEntrypoint GuardedNestedHistory.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint GuardedNestedHistory.state entrypoint).isOk
