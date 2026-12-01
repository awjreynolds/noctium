import Noctium.Frontend

open scoped Noctium

noctium_circuit addressFromPoint where
  public point : Secp256k1Point
end

noctium_contract EthereumAddressZeroPrefix where
  entry derive uses addressFromPoint where
    return address : Bytes 20 := disclose(secp256k1EthereumAddress(point))
  end
end
