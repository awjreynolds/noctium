import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit skippedOpaqueReadInputs where
  public enabled : Bool
end

noctium_contract SkippedOpaqueReads where
  tree payloads : Bytes32 => OpaqueBytes
  tree texts : Bytes32 => OpaqueString
  cell title : OpaqueString
  entry inspect uses skippedOpaqueReadInputs where
    when enabled read payloads[bytes32("key")] as payloadRead
    when enabled read texts[bytes32("key")] as textRead
    when enabled read title as titleRead
    return payloadResult : OpaqueBytes := disclose(payloadRead)
    return textResult : OpaqueString := disclose(textRead)
    return titleResult : OpaqueString := disclose(titleRead)
  end
end

#guard SkippedOpaqueReads.entrypoints.all fun operation =>
  (Backend.Zkir.lowerEntrypoint SkippedOpaqueReads.state operation).isOk
