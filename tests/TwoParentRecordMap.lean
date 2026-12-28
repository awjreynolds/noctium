import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit twoParentRecordMapPath where
  public owner : Bytes32
  public group : Bytes32
end

noctium_circuit twoParentRecordMapDefault where
  public owner : Bytes32
  public group : Bytes32
  private active : Bool
  private amount : UInt 16
  public enabled : Bool
end

noctium_circuit twoParentRecordMapWrite where
  public owner : Bytes32
  public group : Bytes32
  private active : Bool
  private amount : UInt 16
  private accepted : Bool
  private code : UInt 16
  public enabled : Bool
end

noctium_circuit twoParentRecordMapInspect where
  public owner : Bytes32
  public group : Bytes32
  private active : Bool
  private amount : UInt 16
end

noctium_contract TwoParentRecordMap where
  tree memos : Bytes32 => Bytes32 => struct MemoKey {
    active : Bool
    amount : UInt 16
  } => struct Receipt {
    accepted : Bool
    code : UInt 16
  }

  entry setup uses twoParentRecordMapPath where
    member memos[owner] as ownerPresent
    when eq(ownerPresent, false) insertDefault memos[owner]
    insertDefault memos[owner][group]
  end

  entry defaultMemo uses twoParentRecordMapDefault where
    member memos[owner][group][fields(disclose(active), disclose(amount))] as before
    when enabled insertDefault memos[owner][group][fields(disclose(active), disclose(amount))]
    member memos[owner][group][fields(disclose(active), disclose(amount))] as after
    return presentBefore : Bool := before
    return presentAfter : Bool := after
  end

  entry upsert uses twoParentRecordMapWrite where
    member memos[owner][group][fields(disclose(active), disclose(amount))] as before
    when enabled insert memos[owner][group][fields(disclose(active), disclose(amount))] :=
      fields(disclose(accepted), disclose(code))
    member memos[owner][group][fields(disclose(active), disclose(amount))] as after
    return presentBefore : Bool := before
    return presentAfter : Bool := after
  end

  entry inspect uses twoParentRecordMapInspect where
    member memos[owner][group][fields(disclose(active), disclose(amount))] as known
    read memos[owner][group][fields(disclose(active), disclose(amount))] as selected
    return present : Bool := known
    return storedAccepted : Bool := selected_accepted
    return storedCode : UInt 16 := selected_code
  end
end

#guard TwoParentRecordMap.entrypoints.length == 4
#guard TwoParentRecordMap.entrypoints.all fun entrypoint =>
  (entrypoint.validate Capabilities.source TwoParentRecordMap.state).isOk &&
    (Backend.Native.expectedEntrypoint TwoParentRecordMap.state entrypoint).isOk &&
    (Backend.Zkir.lowerEntrypoint TwoParentRecordMap.state entrypoint).isOk
