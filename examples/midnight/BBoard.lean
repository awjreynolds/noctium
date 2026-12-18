-- Adapted from midnightntwrk/example-bboard, contract/src/bboard.compact
-- Copyright (C) Midnight Foundation
-- SPDX-License-Identifier: Apache-2.0
import Noctium.Frontend

open scoped Noctium

namespace MidnightExamples

noctium_circuit publicKey where
  private sk : Bytes32
  public sequence : Bytes32
  output result : Bytes32 := disclose(persistentHashVector32([bytes32("bboard:pk:"), sequence, sk]))
end

noctium_circuit post where
  public newMessage : OpaqueString
  private localSecretKey : Bytes32
end

noctium_circuit takeDown where
  private localSecretKey : Bytes32
end

-- The occupied bit is also the presence tag of the public Maybe message.
-- An occupied board may contain the empty string. Removal retains the owner.
noctium_contract BBoard where
  cell state : Bool
  cell message : OpaqueString
  counter sequence
  cell owner : Bytes32

  constructor() where
    increment sequence by 1
  end

  entry post uses post where
    read state as occupied
    require eq(occupied, false)
    read sequence as round
    write owner := disclose(persistentHashVector32([bytes32("bboard:pk:"),
      toBytes32(cast(Native, round)), localSecretKey]))
    write message := disclose(newMessage)
    write state := true
  end

  entry takeDown uses takeDown where
    read state as occupied
    require eq(occupied, true)
    read owner as currentOwner
    read sequence as round
    require eq(currentOwner, persistentHashVector32([bytes32("bboard:pk:"),
      toBytes32(cast(Native, round)), localSecretKey]))
    read message as formerMsg
    write state := false
    increment sequence by 1
    reset message
    return result : OpaqueString := disclose(formerMsg)
  end
end

end MidnightExamples
