import Noctium.Backend.Impact
import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit nestedRecordMapReadGuardsSeedInputs where
  public emptyOwner : Bytes32
  public populatedOwner : Bytes32
end

noctium_circuit nestedRecordMapReadGuardsInputs where
  public owner : Bytes32
  public enabled : Bool
end

noctium_contract NestedRecordMapReadGuards where
  tree memos : Bytes32 => struct Memo {
    active : Bool
    amount : UInt 16
  } => UInt 16

  entry seed uses nestedRecordMapReadGuardsSeedInputs where
    insert memos[emptyOwner] := emptyMap
    insert memos[populatedOwner] := emptyMap
    insert memos[populatedOwner][fields(true, 513)] := 17
    insert memos[populatedOwner][fields(false, 513)] := 23
  end

  entry inspect uses nestedRecordMapReadGuardsInputs where
    when enabled isEmpty memos[owner] as selectedEmpty
    when enabled size memos[owner] as selectedCount
    return empty : Bool := selectedEmpty
    return count : UInt 64 := selectedCount
  end
end

#guard (NestedRecordMapReadGuards.validate Capabilities.source).isOk

#guard NestedRecordMapReadGuards.entrypoints.all fun entrypoint =>
  (Backend.Impact.lower NestedRecordMapReadGuards.state entrypoint).isOk &&
    (Backend.Zkir.lowerPrunedEntrypoint NestedRecordMapReadGuards.state entrypoint).isOk
