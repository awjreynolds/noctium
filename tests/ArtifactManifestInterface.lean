import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit manifestAmountInputs where
  public request : UInt 8
end

noctium_circuit manifestFlagInputs where
  public flag : Bool
end

noctium_contract ArtifactManifestInterface where
  entry readAmount uses manifestAmountInputs where
    return value : UInt 8 := request
  end
  entry readFlag uses manifestFlagInputs where
    return value : Bool := flag
  end
end
