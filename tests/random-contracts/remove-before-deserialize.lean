import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs where
end

noctium_contract Subject where
  tree nested : UInt 8 => UInt 8 => UInt 8
  entry erase uses Inputs where
    remove nested[0][0]
    member nested[deserialize(UInt 8, bytes(3, "abc"))] as known
  end
end
