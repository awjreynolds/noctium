import Noctium.Frontend

open scoped Noctium

noctium_private_state Wallet where
  cell nonce : UInt 8
end

noctium_witness_circuit mintInputs where
  public recipient : UInt 8
  public amount : UInt 16
  public sequence : UInt 8
  read private Wallet.nonce as previous
  assert eq(sequence, cast(UInt 8, add(previous, uint(1)))), "token sequence must advance"
  stage Wallet.nonce := sequence
end

noctium_witness_circuit transferInputs where
  public sender : UInt 8
  public recipient : UInt 8
  public amount : UInt 16
  public sequence : UInt 8
  read private Wallet.nonce as previous
  assert eq(sequence, cast(UInt 8, add(previous, uint(1)))), "token sequence must advance"
  stage Wallet.nonce := sequence
end

noctium_contract Token where
  cell cap : UInt 16
  cell supply : UInt 16
  map balances : UInt 8 => UInt 16
  constructor(cap_ : UInt 16) where
    initialize cap := cap_
  end
  entry mint uses mintInputs where
    read cap as maximum
    read supply as current
    assert add(current, amount) <= maximum, "mint exceeds cap"
    member balances[recipient] as known
    when known read balances[recipient] as previous
    when add(current, amount) <= maximum insert balances[recipient] := cast(UInt 16, add(previous, amount))
    when add(current, amount) <= maximum write supply := cast(UInt 16, add(current, amount))
  end
  entry transfer uses transferInputs where
    assert boolNot(eq(sender, recipient)), "self transfer"
    member balances[sender] as senderKnown
    when senderKnown read balances[sender] as available
    assert senderKnown, "sender has no balance"
    assert available >= amount, "insufficient balance"
    member balances[recipient] as recipientKnown
    when recipientKnown read balances[recipient] as recipientPrevious
    when boolAnd(senderKnown, boolAnd(amount <= available, boolNot(eq(sender, recipient)))) insert balances[sender] := sub(available, amount)
    when boolAnd(senderKnown, boolAnd(amount <= available, boolNot(eq(sender, recipient)))) insert balances[recipient] := cast(UInt 16, add(recipientPrevious, amount))
  end
end
