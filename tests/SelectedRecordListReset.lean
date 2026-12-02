import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit selectedRecordListKeys where
  public owner : Bytes32
  public sibling : Bytes32
  public missing : Bytes32
  public enabled : Bool
end

noctium_contract SelectedRecordListReset where
  tree records : Bytes32 => List struct Envelope {
    memo : struct Inner {
      first : UInt 16
      active : Bool
    }
    tag : Native
  }

  entry seed uses selectedRecordListKeys where
    reset records[owner]
    reset records[sibling]
    pushFront records[owner] := fields(513, true, 17)
    pushFront records[owner] := fields(65535, false, 23)
    pushFront records[sibling] := fields(1025, true, 31)
  end

  entry inspect uses selectedRecordListKeys where
    isEmpty records[owner] as selectedEmpty
    length records[owner] as selectedCount
    headOrDefault records[owner] as (selectedPresent, selectedHead)
    isEmpty records[sibling] as siblingEmpty
    length records[sibling] as siblingCount
    headOrDefault records[sibling] as (siblingPresent, siblingHead)
    return selectedIsEmpty : Bool := selectedEmpty
    return selectedLength : UInt 64 := selectedCount
    return selectedHasHead : Bool := selectedPresent
    return selectedFirst : UInt 16 := selectedHead_memo_first
    return selectedActive : Bool := selectedHead_memo_active
    return selectedTag : Native := selectedHead_tag
    return siblingIsEmpty : Bool := siblingEmpty
    return siblingLength : UInt 64 := siblingCount
    return siblingHasHead : Bool := siblingPresent
    return siblingFirst : UInt 16 := siblingHead_memo_first
    return siblingActive : Bool := siblingHead_memo_active
    return siblingTag : Native := siblingHead_tag
  end

  entry resetSelected uses selectedRecordListKeys where
    reset records[owner]
  end

  entry inactiveReset uses selectedRecordListKeys where
    when enabled reset records[missing]
  end

  entry queryMissing uses selectedRecordListKeys where
    isEmpty records[missing] as missingEmpty
    return result : Bool := missingEmpty
  end
end

#guard (SelectedRecordListReset.validate Capabilities.source).isOk
