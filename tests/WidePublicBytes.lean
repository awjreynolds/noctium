import Noctium.Frontend

open scoped Noctium

noctium_circuit widePublicInput where
  public payload : Bytes 1025
end

noctium_circuit widePublicInput1055 where
  public payload : Bytes 1055
end

noctium_circuit widePublicInput4096 where
  public payload : Bytes 4096
end

noctium_circuit widePublicInput4097 where
  public payload : Bytes 4097
end

noctium_circuit widePrivateInput1055 where
  private payload : Bytes 1055
end

noctium_circuit widePrivateInput4097 where
  private payload : Bytes 4097
end

noctium_contract WidePublicBytes where
  entry roundTrip uses widePublicInput where
    return result : Bytes 1025 := payload
  end

  entry roundTrip1055 uses widePublicInput1055 where
    return result : Bytes 1055 := payload
  end

  entry roundTrip4096 uses widePublicInput4096 where
    return result : Bytes 4096 := payload
  end

  entry roundTrip4097 uses widePublicInput4097 where
    return result : Bytes 4097 := payload
  end

  entry private1055 uses widePrivateInput1055 where
    return result : Bytes 1055 := disclose(payload)
  end

  entry private4097 uses widePrivateInput4097 where
    return result : Bytes 4097 := disclose(payload)
  end

  entry split4097 uses widePublicInput4097 where
    return result : Bytes 4097 := concatBytes(sliceBytes(payload, 0, 1055),
      sliceBytes(payload, 1055, 4097))
    return lastByte : UInt 8 := byteAt(payload, 4096)
    return empty : Bytes 0 := sliceBytes(payload, 4097, 4097)
  end
end

/-- byte string length exceeds the maximum of 16777216 -/
#guard_msgs (substring := true) in
noctium_circuit oversizedPublicInput where
  public payload : Bytes 16777217
end

#guard (Noctium.Ty.bytes 16777216).validate Noctium.Capabilities.source |>.isOk
#guard !((Noctium.Ty.bytes 16777217).validate Noctium.Capabilities.source).isOk
#guard match Noctium.Circuit.validate Noctium.Capabilities.source {
  name := "overBudget"
  inputs := [{name := "payload", ty := .bytes 16777216, visibility := .private}]
} with
  | .error diagnostic => diagnostic.message.contains "native field budget"
  | .ok _ => Bool.false

/-- error: byte literal exceeds the materialization budget -/
#guard_msgs in
noctium_circuit oversizedPadding where
  output huge : Bytes 16777216 := bytes(16777216, "x")
end

namespace PackedWidth
open Noctium

private def inputFits (visibility : Visibility) (length : Nat) : _root_.Bool :=
  (Circuit.validate Capabilities.source {
    name := "packed"
    inputs := [{name := "payload", ty := .bytes length, visibility}]
  }).isOk

private def returnFits (length : Nat) : _root_.Bool :=
  (Entrypoint.validateEffectSuffix Capabilities.source {
    name := "packed", circuit := {name := "source"}
    returns := [{name := "result", ty := .bytes length, value := .ref "payload"}]
  } [("payload", .bytes length)]).isOk

private def reverseFits (length : Nat) : _root_.Bool :=
  ((Expr.reverseBytes (length := length) (.ref "payload")).validate
    Capabilities.source [("payload", .bytes length)]).isOk

-- Check the last complete FAB chunk and the first byte needing another field.
#guard inputFits .public 63488
#guard inputFits .private 63488
#guard !inputFits .public 63489
#guard !inputFits .private 63489
#guard returnFits 7936
#guard !returnFits 7937
#guard reverseFits 126976
#guard !reverseFits 126977

end PackedWidth
