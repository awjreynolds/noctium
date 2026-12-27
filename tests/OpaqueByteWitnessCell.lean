import Noctium.Frontend

open scoped Noctium

namespace OpaqueByteWitnessCell

noctium_witness readPrivateBytes(caseId : UInt 8) : OpaqueBytes

noctium_witness_circuit discloseBytes expose checkedCircuit where
  public caseId : UInt 8
  let payload := witness readPrivateBytes(caseId)
  output disclosedBytes : OpaqueBytes := disclose(payload)
end

noctium_circuit readCell where
end

noctium_contract OpaqueByteWitnessCell where
  cell bytes : OpaqueBytes
  constructor(initial : OpaqueBytes) where initialize bytes := initial end
  entry publish uses OpaqueByteWitnessCell.discloseBytes where
    write bytes := disclosedBytes
  end
  entry readBytes uses readCell where
    read bytes as stored
    return payload : OpaqueBytes := disclose(stored)
  end
end

end OpaqueByteWitnessCell
