import Noctium.Frontend

open scoped Noctium
open Noctium

namespace AggregateSerialization

private def paymentWire : Helpers.Wire.Codec := {
  payload := .structure "Payment"
  frameBytes := 10
  composites := {
    structures := [{id := "Payment", fields := [
      {name := "info", type := .tuple [.scalar (.uint 300), .scalar .bool]},
      {name := "flags", type := .vector 2 (.scalar .bool)},
      {name := "side", type := .enumeration "Side"},
      {name := "memo", type := .bytes 2}]}]
    enumerations := [{id := "Side", variants := [{name := "Pay"}, {name := "Cancel"}]}]
  }
}

noctium_witness_circuit transcode using paymentWire where
  private frame : Bytes 10
  output encoded : Bytes 10 :=
    let payment := decode(paymentWire, frame) in
    disclose(encode(paymentWire, payment))
end

noctium_witness_circuit readPayment using paymentWire where
  private frame : Bytes 10
  output payment := disclose(decode(paymentWire, frame))
end

noctium_witness_circuit inspectPayment using paymentWire where
  private frame : Bytes 10
  let decoded := decode(paymentWire, frame)
  output accepted : Bool := disclose(elementAt(field(decoded, info), 1))
  output payment := disclose(decoded)
  output memoBytes : Bytes 2 := disclose(sliceBytes(frame, 6, 8))
  output flags := disclose(field(decoded, flags))
end

noctium_witness_circuit authorize using paymentWire where
  private frame : Bytes 10
  let payment := decode(paymentWire, frame)
  assert elementAt(field(payment, info), 1), "payment is inactive"
  assert elementAt(field(payment, flags), 1), "payment flag is unset"
  assert eq(enumTag(field(payment, side)), 0), "unexpected payment side"
  output code : UInt 8 := disclose(elementAt(field(payment, memo), 1))
end

noctium_witness_circuit reviewPayment using paymentWire where
  private payment : Payload paymentWire
  public expected : Payload paymentWire
  let info := field(payment, info)
  assert eq(elementAt(info, 0), elementAt(field(expected, info), 0)), "payment information mismatch"
  output approved : Bool := disclose(elementAt(info, 1))
  output memoCode : UInt 8 := disclose(elementAt(field(payment, memo), 1))
end

private def optionsWire : Helpers.Wire.Codec := {
  payload := .vector 3 (.tuple [.scalar .bool, .bytes 1])
  frameBytes := 6
}

noctium_witness_circuit choose using optionsWire where
  public frame : Bytes 6
  private position : UInt 8
  let option := elementAt(decode(optionsWire, frame), disclose(position))
  assert elementAt(option, 0), "expected a value"
  output code : UInt 8 := disclose(elementAt(elementAt(option, 1), 0))
end

noctium_contract Codec where
  entry transcode uses transcode where
    return encoding : Bytes 10 := encoded
  end
  entry readPayment uses readPayment where
    return payment
  end
  entry inspectPayment uses inspectPayment where
    return flags
    return authorized : Bool := accepted
    return payment
    return memo : Bytes 2 := memoBytes
  end
  entry authorize uses authorize where
    return approval : UInt 8 := code
  end
  entry reviewPayment uses reviewPayment arguments [payment] where
    return approval : Bool := approved
    return memo : UInt 8 := memoCode
  end
  entry choose uses choose where
    return choice : UInt 8 := code
  end
end

noctium_interface PaymentInspection where
  entry inspectPayment accepts [] yields [
    checks := fields(primary : Bool, secondary : Bool),
    approval : Bool,
    receipt := fields(value : UIntRange 301, confirmed : Bool, left : Bool, right : Bool,
      kind : UInt 1, firstByte : UInt 8, secondByte : UInt 8),
    tag : Bytes 2
  ]
  entry reviewPayment accepts [
    proposal := fields(value : UIntRange 301, confirmed : Bool, left : Bool, right : Bool,
      kind : UInt 1, firstByte : UInt 8, secondByte : UInt 8)
  ] yields [confirmed : Bool, trailingByte : UInt 8]
end

noctium_implements Codec implements PaymentInspection

noctium_circuit paymentClaim where
  private opening : Native
  private amount : UIntRange 301
  private approved : Bool
  private expectedMemo : Bytes 2
end

noctium_contract PaymentCaller where
  cell route : Bytes32
  constructor(route : Bytes32) where initialize route := route end
  entry claim uses paymentClaim where
    read route as target
    claimContractCall(target,
      disclose(callCommitment(Codec, PaymentInspection, "inspectPayment", opening, [],
        [receipt := fields(amount, approved, false, true, 1,
          byteAt(expectedMemo, 0), byteAt(expectedMemo, 1)),
         approved, expectedMemo, checks := fields(false, true)])))
  end
end

noctium_witness_circuit hosted where
  private frame : Bytes 36
  output encoded : Bytes 36 := disclose(serialize(deserialize(Native, frame), 36))
end

noctium_contract HostedCodec where
  entry decode uses hosted where
    return encoding : Bytes 36 := encoded
  end
end

end AggregateSerialization
