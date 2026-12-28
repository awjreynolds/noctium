import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit recordKeyByteMapStoreInputs where
  public owner : Bytes 32
  public tag : Bytes 1
  public id : Bytes 33
  public label : Bytes 1
  public digest : Bytes 33
end

noctium_circuit recordKeyByteMapSelectInputs where
  public owner : Bytes 32
  public active : Bool
end

noctium_circuit recordKeyByteMapLookupInputs where
  public owner : Bytes 32
  public tag : Bytes 1
  public id : Bytes 33
end

noctium_contract RecordKeyByteMapReset where
  tree profiles : Bytes 32 => struct ProfileKey {
    tag : Bytes 1
    id : Bytes 33
  } => struct Profile {
    label : Bytes 1
    digest : Bytes 33
  }

  entry store uses recordKeyByteMapStoreInputs where
    member profiles[owner] as ownerPresent
    when eq(ownerPresent, false) insertDefault profiles[owner]
    insert profiles[owner][fields(tag, id)] := fields(label, digest)
  end

  entry clearSelected uses recordKeyByteMapSelectInputs where
    when active reset profiles[owner]
  end

  entry lookup uses recordKeyByteMapLookupInputs where
    read profiles[owner][fields(tag, id)] as profile
    return label : Bytes 1 := profile_label
    return digest : Bytes 33 := profile_digest
  end
end

#guard (RecordKeyByteMapReset.validate Capabilities.source).isOk
#guard RecordKeyByteMapReset.entrypoints.all fun operation =>
  (Backend.Zkir.lowerEntrypoint RecordKeyByteMapReset.state operation).isOk
