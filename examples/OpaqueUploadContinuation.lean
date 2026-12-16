import Noctium.Frontend

open scoped Noctium

/- A source-driven two-stage suffix-01 OpaqueBytes upload for one 31-byte
   payload. The host transcript has three fields: the encoded length (32), the
   suffix byte (1), then the little-endian field of all 31 payload bytes. -/
noctium_circuit opaqueUploadBeginInputs where
  public session : Native
end

noctium_circuit opaqueUploadStageTailInputs where
  public session : Native
  public index : Native
  public rawPage : Bytes 31
  public beforeLane0 : Native
  public beforeLane1 : Native
  public beforeLane2 : Native
  assert eq(index, 0)
  output lane0 : Native := poseidonPermutationV1(0,
    add(beforeLane0, 32), add(beforeLane1, 1), beforeLane2)
  output lane1 : Native := poseidonPermutationV1(1,
    add(beforeLane0, 32), add(beforeLane1, 1), beforeLane2)
  output lane2 : Native := poseidonPermutationV1(2,
    add(beforeLane0, 32), add(beforeLane1, 1), beforeLane2)
end

noctium_circuit opaqueUploadStageHeadInputs where
  public session : Native
  public index : Native
  public rawPage : Bytes 31
  public beforeLane0 : Native
  public beforeLane1 : Native
  public beforeLane2 : Native
  assert eq(index, 1)
  let fieldEncoding : Bytes 32 := concatBytes(rawPage, bytes(1, ""))
  let payloadField : Native := deserialize(Native, fieldEncoding)
  output lane0 : Native := poseidonPermutationV1(0,
    add(beforeLane0, payloadField), beforeLane1, beforeLane2)
  output lane1 : Native := poseidonPermutationV1(1,
    add(beforeLane0, payloadField), beforeLane1, beforeLane2)
  output lane2 : Native := poseidonPermutationV1(2,
    add(beforeLane0, payloadField), beforeLane1, beforeLane2)
end

noctium_contract OpaqueUploadContinuationDemo where
  cell payload : OpaqueBytes
  cell savedPayload : OpaqueBytes
  cell uploadOwner : Bytes32
  cell uploadSession : Native
  cell nextIndex : Native
  cell lane0 : Native
  cell lane1 : Native
  cell lane2 : Native
  map pages : Native => Bytes 31

  entry begin uses opaqueUploadBeginInputs where
    readCaller as (present, isContract, contractAddress, userAddress)
    require eq(present, true)
    require eq(isContract, false)
    require eq(eq(session, 0), false)
    read uploadSession as activeSession
    require eq(activeSession, 0)
    read nextIndex as activeIndex
    require eq(activeIndex, 0)
    member pages[0] as pagePresent
    require eq(pagePresent, false)
    read payload as priorPayload
    write savedPayload := priorPayload
    write uploadOwner := disclose(userAddress)
    write uploadSession := disclose(session)
    write lane0 := 0
    write lane1 := 0
    write lane2 := 3
  end

  entry stageTail uses opaqueUploadStageTailInputs where
    read uploadSession as activeSession
    require eq(session, activeSession)
    require eq(eq(activeSession, 0), false)
    read nextIndex as activeIndex
    require eq(index, activeIndex)
    read uploadOwner as owner
    readCaller as (present, isContract, contractAddress, userAddress)
    require eq(present, true)
    require eq(isContract, false)
    require eq(userAddress, owner)
    read payload as currentPayload
    read savedPayload as previousPayload
    require eq(currentPayload, previousPayload)
    read lane0 as savedLane0
    read lane1 as savedLane1
    read lane2 as savedLane2
    require eq(beforeLane0, savedLane0)
    require eq(beforeLane1, savedLane1)
    require eq(beforeLane2, savedLane2)
    member pages[0] as pagePresent
    require eq(pagePresent, false)
    insert pages[0] := disclose(rawPage)
    write lane0 := lane0
    write lane1 := lane1
    write lane2 := lane2
    write nextIndex := 1
  end

  entry stageHead uses opaqueUploadStageHeadInputs where
    read uploadSession as activeSession
    require eq(session, activeSession)
    require eq(eq(activeSession, 0), false)
    read nextIndex as activeIndex
    require eq(index, activeIndex)
    read uploadOwner as owner
    readCaller as (present, isContract, contractAddress, userAddress)
    require eq(present, true)
    require eq(isContract, false)
    require eq(userAddress, owner)
    read payload as currentPayload
    read savedPayload as previousPayload
    require eq(currentPayload, previousPayload)
    read lane0 as savedLane0
    read lane1 as savedLane1
    read lane2 as savedLane2
    require eq(beforeLane0, savedLane0)
    require eq(beforeLane1, savedLane1)
    require eq(beforeLane2, savedLane2)
    member pages[0] as pagePresent
    require eq(pagePresent, true)
    read pages[0] as storedPage
    require eq(rawPage, storedPage)
    write lane0 := lane0
    write lane1 := lane1
    write lane2 := lane2
    write nextIndex := 2
  end
end
