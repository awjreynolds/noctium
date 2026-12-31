import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs where
  public key : UInt 8
end

noctium_contract Subject where
  tree nested : UInt 8 => UInt 8 => UInt 8
  entry measure uses Inputs where
    size nested[key] as count
  end
  entry erase uses Inputs where
    remove nested[key][0]
  end
end
