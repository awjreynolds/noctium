import Noctium.Frontend

open scoped Noctium

-- The lowering folds a literal suffix of zero bytes. The output deliberately releases the input.
noctium_circuit bytePackZeroPaddingInputs where
  private value : Bytes 1
  output decoded : Native := disclose(fromBytes(Native, concatBytes(value, bytes(31, ""))))
end

noctium_contract BytePackZeroPadding where
  entry decode uses bytePackZeroPaddingInputs where
    return decodedResult : Native := decoded
  end
end
