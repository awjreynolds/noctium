import Noctium.Frontend

open scoped Noctium

noctium_circuit listPath where
  public owner : Native
  public bucket : Native
  public enabled : Bool
  public value : UInt 8
end

noctium_contract ListOutcomes where
  tree queues : Native => Native => List UInt 8

  entry seed uses listPath where
    insert queues[owner] := emptyMap
    reset queues[owner][bucket]
  end

  entry clear uses listPath where
    when enabled reset queues[owner][bucket]
  end

  entry push uses listPath where
    when enabled pushFront queues[owner][bucket] := value
  end

  entry pop uses listPath where
    when enabled popFront queues[owner][bucket]
  end

  entry count uses listPath where
    when enabled length queues[owner][bucket] as size
    return result : UInt 64 := size
  end

  entry empty uses listPath where
    when enabled isEmpty queues[owner][bucket] as missing
    return result : Bool := missing
  end
end

#guard (ListOutcomes.validate Noctium.Capabilities.source).isOk
