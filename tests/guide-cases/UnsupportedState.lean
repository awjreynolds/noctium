import Noctium.Frontend

open scoped Noctium

noctium_circuit markInputs where
  public owner : UInt 8
end

noctium_contract UnsupportedState where
  tree history : UInt 8 => UInt 8 => Bool
  entry mark uses markInputs where
    insert history[owner][owner] := true
  end
end
