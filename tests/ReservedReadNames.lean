import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit reservedReadInputs where
  public active : Bool
  public amount : UInt 16
  public deadline : UInt 64
end

noctium_contract ReservedTimeName where
  entry reserved uses reservedReadInputs where
    blockTimeBefore(deadline) as _noctium_found
    return result : Bool := _noctium_found
  end

  entry ordinary uses reservedReadInputs where
    blockTimeBefore(deadline) as found
    return result : Bool := found
  end
end

noctium_contract ReservedRecordValueName where
  tree memos : struct Memo {
    active : Bool
    amount : UInt 16
  } => UInt 16

  entry reserved uses reservedReadInputs where
    read memos[fields(active, amount)] as _noctium_found
    return result : UInt 16 := _noctium_found
  end

  entry ordinary uses reservedReadInputs where
    read memos[fields(active, amount)] as found
    return result : UInt 16 := found
  end
end

noctium_contract ReservedRecordKeyName where
  tree memos : struct Memo {
    active : Bool
    amount : UInt 16
  } => UInt 16

  entry reserved uses reservedReadInputs where
    member memos[fields(active, amount)] as _noctium_found
    return result : Bool := _noctium_found
  end

  entry ordinary uses reservedReadInputs where
    member memos[fields(active, amount)] as found
    return result : Bool := found
  end
end

noctium_contract ReservedRecordElementName where
  set memos : struct Memo {
    active : Bool
    amount : UInt 16
  }

  entry reserved uses reservedReadInputs where
    member memos[fields(active, amount)] as _noctium_found
    return result : Bool := _noctium_found
  end

  entry ordinary uses reservedReadInputs where
    member memos[fields(active, amount)] as found
    return result : Bool := found
  end
end

private def outcome (contract : Contract) (name : String) : Option String :=
  (contract.entrypoints.find? (·.name == name)).map fun operation =>
    match Backend.Zkir.lowerEntrypoint contract.state operation with
    | .ok _ => "accepted"
    | .error diagnostic => diagnostic.message

private def refusesReservedName (contract : Contract) : _root_.Bool :=
  outcome contract "ordinary" == some "accepted" &&
    outcome contract "reserved" == some
      "source names beginning '_noctium_' are reserved by the native transcript producer"

private def binds (contract : Contract) (selected : Effect → _root_.Bool) : _root_.Bool :=
  contract.entrypoints.all fun operation => operation.effects.any selected

#guard binds ReservedTimeName (· matches .blockTimeCompare ..)
#guard binds ReservedRecordValueName (· matches .readRecordMap ..)
#guard binds ReservedRecordKeyName (· matches .memberRecordMap ..)
#guard binds ReservedRecordElementName (· matches .memberRecordSet ..)

#guard refusesReservedName ReservedTimeName
#guard refusesReservedName ReservedRecordValueName
#guard refusesReservedName ReservedRecordKeyName
#guard refusesReservedName ReservedRecordElementName
