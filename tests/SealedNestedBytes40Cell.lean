import Noctium.Frontend

open scoped Noctium

noctium_circuit sealedNestedBytes40NoInputs where
end

noctium_contract SealedNestedBytes40Cell where
  sealed cell record : struct NestedRecord {
    nested : struct FixedBytesRecord {
      payload : Bytes 40
      marker : Native
    }
    count : UInt 64
  }
  cell neighbor : Native

  constructor(payload : Bytes 40, marker : Native, count : UInt 64) where
    initialize record := fields(disclose(payload), disclose(marker), disclose(count))
  end

  entry inspect uses sealedNestedBytes40NoInputs where
    read record as observed
    return payloadResult : Bytes 40 := observed_nested_payload
    return markerResult : Native := observed_nested_marker
    return countResult : UInt 64 := observed_count
  end

  entry touch uses sealedNestedBytes40NoInputs where
    write neighbor := 37
  end
end

/- error: sealed state 'record' cannot be written by an entrypoint -/
#guard_msgs (substring := true) in
noctium_contract RejectSealedNestedBytes40Write where
  sealed cell record : struct NestedRecord {
    nested : struct FixedBytesRecord {
      payload : Bytes 40
      marker : Native
    }
    count : UInt 64
  }
  constructor() where
  end
  entry overwrite uses sealedNestedBytes40NoInputs where
    write record := fields(bytes(40, "bad"), 1, 2)
  end
end
