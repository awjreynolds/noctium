import Noctium.Backend.Impact
import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit deepOpaqueBytesPath where
  public owner : Bytes32
  public group : Bytes32
end

noctium_circuit deepOpaqueBytesWrite where
  public owner : Bytes32
  public group : Bytes32
  public bytes : OpaqueBytes
end

noctium_contract DeepOpaqueBytesList where
  tree payloads : Bytes32 => Bytes32 => List OpaqueBytes

  entry clear uses deepOpaqueBytesPath where
    member payloads[disclose(owner)] as ownerPresent
    if eq(ownerPresent, false) then {
      insert payloads[disclose(owner)] := emptyMap
    } else {
    }
    reset payloads[disclose(owner)][disclose(group)]
  end

  entry push uses deepOpaqueBytesWrite where
    pushFront payloads[disclose(owner)][disclose(group)] := disclose(bytes)
  end

  entry inspect uses deepOpaqueBytesPath where
    headOrDefault payloads[disclose(owner)][disclose(group)] as (present, currentBytes)
    returnMaybe bytesHead as (present, currentBytes)
  end

  entry pop uses deepOpaqueBytesPath where
    popFront payloads[disclose(owner)][disclose(group)]
  end
end

#guard match DeepOpaqueBytesList.state with
  | [{name := "payloads", kind := .tree (.map (.bytes 32)
      (.map (.bytes 32) (.list _ (.scalar .opaqueBytes)))), ..}] => Bool.true
  | _ => Bool.false

#guard match DeepOpaqueBytesList.entrypoints.find? (·.name == "inspect") with
  | some {returns := [tag, value], returnViews := [head], ..} =>
      tag.ty == .native && value.ty == .opaqueBytes &&
      head.fields == ["bytesHead_is_some", "bytesHead_value"]
  | _ => Bool.false

#guard match DeepOpaqueBytesList.validate Capabilities.source with
  | .ok _ => Bool.true
  | .error _ => Bool.false

#guard DeepOpaqueBytesList.entrypoints.all fun ep =>
  (Backend.Impact.lower DeepOpaqueBytesList.state ep).isOk &&
  (Backend.Zkir.lowerPrunedEntrypoint DeepOpaqueBytesList.state ep).isOk
