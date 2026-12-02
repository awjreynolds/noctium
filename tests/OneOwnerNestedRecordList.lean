import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit oneOwnerNestedRecordInputs where
  private owner : Bytes32
  private sibling : Bytes32
  private first : UInt 16
  private active : Bool
  private tag : Native
end

noctium_contract OneOwnerNestedRecordList where
  tree records : Bytes32 => List struct Envelope {
    memo : struct Inner {
      first : UInt 16
      active : Bool
    }
    tag : Native
  }

  entry seed uses oneOwnerNestedRecordInputs where
    reset records[disclose(owner)]
    reset records[disclose(sibling)]
    pushFront records[disclose(owner)] :=
      fields(disclose(first), disclose(active), disclose(tag))
    pushFront records[disclose(sibling)] := fields(19, false, 29)
  end

  entry inspect uses oneOwnerNestedRecordInputs where
    headOrDefault records[disclose(owner)] as (present, head)
    length records[disclose(owner)] as count
    return hasHead : Bool := present
    return readFirst : UInt 16 := head_memo_first
    return readActive : Bool := head_memo_active
    return readTag : Native := head_tag
    return readCount : UInt 64 := count
  end

  entry resetSelected uses oneOwnerNestedRecordInputs where
    headOrDefault records[disclose(owner)] as (present, head)
    length records[disclose(owner)] as beforeCount
    reset records[disclose(owner)]
    length records[disclose(owner)] as afterCount
    return hadHead : Bool := present
    return priorFirst : UInt 16 := head_memo_first
    return priorActive : Bool := head_memo_active
    return priorTag : Native := head_tag
    return beforeLength : UInt 64 := beforeCount
    return afterLength : UInt 64 := afterCount
  end
end

#guard (OneOwnerNestedRecordList.validate Capabilities.source).isOk

#guard match OneOwnerNestedRecordList.state with
  | [{kind := .tree (.map (.bytes 32) (.list environment recordType)), ..}] =>
      match LedgerValueType.listElementFieldPaths environment recordType with
      | .ok fields => fields == [
          (["memo", "first"], "memo_first", .uint 65535),
          (["memo", "active"], "memo_active", .bool),
          (["tag"], "tag", .native)]
      | .error _ => _root_.Bool.false
  | _ => _root_.Bool.false

private def oneOwnerNestedEntry (name : String) : Entrypoint :=
  (OneOwnerNestedRecordList.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (Backend.Impact.lower OneOwnerNestedRecordList.state (oneOwnerNestedEntry "seed")).isOk
#guard (Backend.Impact.lower OneOwnerNestedRecordList.state (oneOwnerNestedEntry "inspect")).isOk
#guard (Backend.Impact.lower OneOwnerNestedRecordList.state (oneOwnerNestedEntry "resetSelected")).isOk
#guard (Backend.Zkir.lowerEntrypoint OneOwnerNestedRecordList.state (oneOwnerNestedEntry "seed")).isOk
#guard (Backend.Zkir.lowerEntrypoint OneOwnerNestedRecordList.state (oneOwnerNestedEntry "inspect")).isOk
#guard (Backend.Zkir.lowerEntrypoint OneOwnerNestedRecordList.state (oneOwnerNestedEntry "resetSelected")).isOk

/-- error: nested List record fields produce duplicate physical names -/
#guard_msgs in
noctium_contract OneOwnerNestedRecordCollision where
  tree records : Bytes32 => List struct Envelope {
    memo : struct Inner { first : Native }
    memo_first : Native
  }
end

/-- error: nested List record fields must be Native, Bool, or bounded UInt -/
#guard_msgs in
noctium_contract OneOwnerNestedRecordWrongLeaf where
  tree records : Bytes32 => List struct Envelope {
    memo : struct Inner { first : OpaqueString }
    tag : Native
  }
end

/-- error: nested List records support one nested level -/
#guard_msgs in
noctium_contract OneOwnerNestedRecordTooDeep where
  tree records : Bytes32 => List struct Envelope {
    memo : struct Middle {
      inner : struct Inner { first : Native }
    }
    tag : Native
  }
end

/-- error: nested named records require a root List or one-owner Bytes32 List -/
#guard_msgs in
noctium_contract TwoOwnerNestedRecordList where
  tree records : Bytes32 => Bytes32 => List struct Envelope {
    memo : struct Inner { first : Native }
    tag : Native
  }
end

/-- error: nested record Lists below one owner require a Bytes32 key -/
#guard_msgs in
noctium_contract NativeOwnerNestedRecordList where
  tree records : Native => List struct Envelope {
    memo : struct Inner { first : Native }
    tag : Native
  }
end

/-- error: one-owner record Lists support one nested named field -/
#guard_msgs in
noctium_contract TwoNestedFieldsRecordList where
  tree records : Bytes32 => List struct Envelope {
    first : struct First { value : Native }
    second : struct Second { value : Native }
  }
end
