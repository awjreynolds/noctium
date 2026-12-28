import Noctium.Frontend
open scoped Noctium

noctium_circuit independentCallerInputs where
  public target : Bytes32
  public entryHash : Bytes32
  public commitment : Native
  public credential : Native
  private secret : Native
  assert eq(transientHashNativeVector([secret]), credential), "check failed: eq(transientHashNativeVector([secret]), credential)"
end

noctium_contract IndependentCaller where
  cell acceptedCredential : Native
  constructor(acceptedCredential : Native) where initialize acceptedCredential := acceptedCredential end
  entry claim uses independentCallerInputs where
    read acceptedCredential as expected
    assert eq(expected, credential), "expected does not match credential"
    claimContractCall(target, entryHash, commitment)
  end
end

noctium_circuit independentCalleeInputs where
  public credential : Native
  private secret : Native
  private amount : Native
  assert eq(transientHashNativeVector([secret]), credential), "check failed: eq(transientHashNativeVector([secret]), credential)"
end

noctium_contract IndependentCallee where
  cell acceptedCredential : Native
  cell balance : Native
  counter count
  constructor(acceptedCredential : Native, balance : Native) where
    initialize acceptedCredential := acceptedCredential
    initialize balance := balance
  end
  entry advance uses independentCalleeInputs arguments [amount] where
    read acceptedCredential as expected
    assert eq(expected, credential), "expected does not match credential"
    read balance as beforeBalance
    write balance := disclose(add(beforeBalance, amount))
    increment count by 1
  end
end

#guard (IndependentCallee.constructor.getD {}).initializers.map (·.state) ==
  ["acceptedCredential", "balance"]
