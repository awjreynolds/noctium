import Noctium.Frontend
open scoped Noctium

noctium_circuit Inputs where
  public amount : UInt 8
end

noctium_contract Subject where
  counter balance
  entry increase uses Inputs where
    increment balance by amount
  end
end
