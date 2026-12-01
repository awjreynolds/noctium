import Noctium.Frontend

open scoped Noctium

noctium_circuit privateBytes33Input where
  private payload : Bytes 33
end

noctium_contract PrivateBytes33Projection where
  entry project uses privateBytes33Input where
    return byte30 : UInt 8 := disclose(byteAt(payload, 30))
    return byte31 : UInt 8 := disclose(byteAt(payload, 31))
    return byte32 : UInt 8 := disclose(byteAt(payload, 32))
  end
end

/- error: undisclosed private parameter 'payload' -/
#guard_msgs (substring := true) in
noctium_contract UndisclosedBytes33Projection where
  entry project uses privateBytes33Input where
    return byte30 : UInt 8 := disclose(byteAt(payload, 30))
    return byte31 : UInt 8 := disclose(byteAt(payload, 31))
    return byte32 : UInt 8 := byteAt(payload, 32)
  end
end
