import Noctium.Frontend

section
open scoped Noctium

noctium_circuit mintInputs where
  private receiver : Bytes32
  private amount : UInt 32
  private nonce : UInt 32
end

noctium_contract Shares where
  sealed cell minter : Bytes32
  map used : UInt 32 => Bool
  map shares : Bytes32 => UInt 32
  constructor(vault : Bytes32) where
    initialize minter := vault
  end
  entry mint uses mintInputs arguments [receiver, amount, nonce] where
    read minter as vault
    requireContractCaller(vault)
    assert missing(used[disclose(nonce)]), "nonce used"
    insert used[disclose(nonce)] := true
    insert shares[disclose(receiver)] := disclose(amount)
    return minted : UInt 32 := disclose(amount)
  end
end

noctium_private_state Desk where
  cell sold : UInt 32
end

noctium_witness newTotal(previous : UInt 32) : UInt 32

noctium_witness_circuit order where
  public buyer : Bytes32
  public amount : UInt 32
  public nonce : UInt 32
  public promised : UInt 32
  private opening : Native
  read private Desk.sold as previous
  let total : UInt 32 := witness newTotal(previous)
  assert eq(total, cast(UInt 32, add(previous, amount))), "wrong total"
  stage Desk.sold := total
end

noctium_circuit giftInputs where
  public buyer : Bytes32
  public amount : UInt 32
  public nonce : UInt 32
  private opening : Native
end

noctium_contract Shop where
  sealed cell sharesAddress : Bytes32
  cell orders : UInt 32
  constructor(target : Bytes32) where
    initialize sharesAddress := target
    initialize orders := 0
  end
  entry buy uses order where
    read sharesAddress as target
    claimContractCall(target, disclose(callCommitment(Shares, "mint", opening, [buyer, amount, nonce], [promised])))
    write orders := nonce
  end
  entry gift uses giftInputs where
    read sharesAddress as target
    claimContractCall(target, disclose(callCommitment(Shares, "mint", opening, [buyer, amount, nonce], [amount])))
    write orders := nonce
  end
end

end
