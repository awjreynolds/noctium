import Noctium.Frontend

open scoped Noctium

noctium_circuit shaInput111 where
  public payload : Bytes 111
end

noctium_circuit shaInput112 where
  public payload : Bytes 112
end

noctium_circuit keccakInput135 where
  public payload : Bytes 135
end

noctium_circuit keccakInput136 where
  public payload : Bytes 136
end

noctium_contract HashPaddingBoundaries where
  entry sha111 uses shaInput111 where
    return digest : Bytes 64 := sha512(payload)
  end

  entry sha112 uses shaInput112 where
    return digest : Bytes 64 := sha512(payload)
  end

  entry keccak135 uses keccakInput135 where
    return digest : Bytes32 := keccak256(payload)
  end

  entry keccak136 uses keccakInput136 where
    return digest : Bytes32 := keccak256(payload)
  end
end
