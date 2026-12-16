import Noctium.Frontend

open scoped Noctium

noctium_circuit pagedBridgeSuffix where
  public session : Native
end

noctium_circuit pagedBridgeRaw where
  public session : Native
  public rawPage : Bytes 31
end

noctium_circuit pagedBridgeFinalize where
  public session : Native
  public rawPage : Bytes 31
  public rootField : Native
end

noctium_circuit pagedBridgeView where
end

noctium_contract PagedOpaqueBridge where
  cell payload : OpaqueBytes
  cell published : Bool
  cell uploadOwner : Bytes32
  cell uploadSession : Native
  cell nextIndex : Native
  map pages : Native => Bytes 31
  pagedOpaque(payload, pages, published)

  entry suffix uses pagedBridgeSuffix where
    readCaller as (present, isContract, contractAddress, userAddress)
    require eq(present, true)
    require eq(isContract, false)
    require eq(eq(session, 0), false)
    read uploadSession as active
    require eq(active, 0)
    read nextIndex as cursor
    require eq(cursor, 0)
    insert pages[0] := bytes(31, "\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00")
    write uploadOwner := disclose(userAddress)
    write uploadSession := disclose(session)
    write nextIndex := 1
  end

  entry raw uses pagedBridgeRaw where
    readCaller as (present, isContract, contractAddress, userAddress)
    require eq(present, true)
    require eq(isContract, false)
    read uploadOwner as owner
    require eq(userAddress, owner)
    read uploadSession as active
    require eq(session, active)
    require eq(eq(active, 0), false)
    read nextIndex as cursor
    require eq(cursor, 1)
    insert pages[1] := disclose(rawPage)
    write nextIndex := 2
  end

  entry finalize uses pagedBridgeFinalize where
    readCaller as (present, isContract, contractAddress, userAddress)
    require eq(present, true)
    require eq(isContract, false)
    read uploadOwner as owner
    require eq(userAddress, owner)
    read uploadSession as active
    require eq(session, active)
    require eq(eq(active, 0), false)
    read nextIndex as cursor
    require eq(cursor, 2)
    publishOpaque(payload, pages, rawPage, rootField)
    write nextIndex := 3
  end

  entry view uses pagedBridgeView where
    readPublished payload from pages as observed
    return observedBytes : OpaqueBytes := disclose(observed)
  end
end
