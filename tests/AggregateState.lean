import Noctium.Frontend
import Noctium.Backend.Impact

open scoped Noctium
open Noctium

noctium_circuit aggregateInputs where
  private a : UInt 8
  private b : UInt 8
end

noctium_contract AggregateState where
  cell slots : Vector(2, UInt 8)
  cell pair : [Bool, UInt 8]
  cell choice : Either(UInt 8, UInt 8)
  cell optional : Maybe(UInt 8)
  map pairs : [Bool, UInt 8] => Maybe(UInt 8)
  set members : Vector(2, UInt 8)
  merkleTree leaves : 3 of Either(UInt 8, UInt 8)
  historicMerkleTree history : 3 of Maybe(UInt 8)

  constructor() where
  end

  entry store uses aggregateInputs arguments [a, b] where
    write slots := fields(disclose(a), disclose(b))
    write pair := fields(true, disclose(a))
    write choice := fields(false, 0, disclose(b))
    write optional := fields(true, disclose(b))
    insert pairs[fields(true, disclose(a))] := fields(true, disclose(b))
    insert members[fields(disclose(a), disclose(b))]
    insertLeaf leaves := fields(false, 0, disclose(b))
    insertLeaf history := fields(true, disclose(b))
    read slots as items
    read pair as p
    read choice as c
    read optional as opt
    read pairs[fields(true, disclose(a))] as found
    member members[fields(disclose(a), disclose(b))] as present
    return first : UInt 8 := items_item0
    return second : UInt 8 := items_item1
    return flag : Bool := p_item0
    return number : UInt 8 := p_item1
    return leftTag : Bool := c_is_left
    return other : UInt 8 := c_right
    return someTag : Bool := opt_is_some
    return payload : UInt 8 := opt_value
    return mapped : UInt 8 := found_value
    return included : Bool := present
  end
end

#guard (AggregateState.validate Capabilities.source).isOk
#guard AggregateState.entrypoints.all fun ep => (Backend.Impact.lower AggregateState.state ep).isOk

/-- ledger vector length must be between 1 and 4096 -/
#guard_msgs (substring := true) in
noctium_contract TooManySlots where
  cell slots : Vector(4097, UInt 8)
end

/-- ledger tuples require at least one element -/
#guard_msgs (substring := true) in
noctium_contract EmptyPair where
  set keys : []
end

/-- ledger record field count does not match its checked layout -/
#guard_msgs (substring := true) in
noctium_contract MissingTag where
  cell optional : Maybe(UInt 8)
  entry store uses aggregateInputs where
    write optional := fields(disclose(a))
  end
end

private def cellLayout (name : String) : Option (List (String × Ty)) := do
  let decl ← AggregateState.state.find? (·.name == name)
  let .tree (.composite env ty) := decl.kind | none
  (LedgerValueType.cellRecordFields env ty).toOption

#guard cellLayout "slots" == some [("item0", .uint 255), ("item1", .uint 255)]
#guard cellLayout "pair" == some [("item0", .bool), ("item1", .uint 255)]
#guard cellLayout "choice" == some [("is_left", .bool), ("left", .uint 255), ("right", .uint 255)]
#guard cellLayout "optional" == some [("is_some", .bool), ("value", .uint 255)]

/-- error: root Set vector length must be between 1 and 16777216 -/
#guard_msgs in
noctium_contract EmptyNativeSetKey where
  set keys : Vector(0, Native)
end

/-- error: root Map vector key length must be between 1 and 16777216 -/
#guard_msgs in
noctium_contract OversizedNativeMapKey where
  map records : Vector(16777217, Native) => Native
end
