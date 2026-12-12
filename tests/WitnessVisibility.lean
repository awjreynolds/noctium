import Noctium.Frontend

open scoped Noctium
open Noctium

namespace WitnessVisibility

noctium_witness selectBytes(amount : UInt 8, secret : Bytes 4) : Bytes 4

noctium_witness_circuit revealSelected where
  public amount : UInt 8
  private secret : Bytes 4
  let returned := witness selectBytes(amount, secret)
  output released : UInt 8 := disclose(byteAt(returned, 2))
end

noctium_witness_circuit revealFromPrivateInputs where
  private amount : UInt 8
  private secret : Bytes 4
  let returned := witness selectBytes(amount, secret)
  output released : UInt 8 := disclose(byteAt(returned, 2))
end

/- error: undisclosed private parameter 'secret' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsImplicitRelease where
  public amount : UInt 8
  private secret : Bytes 4
  output leaked : UInt 8 := byteAt(secret, 2)
end

/- error: undisclosed private provider result 'WitnessVisibility.selectBytes' -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsProviderRelease where
  public amount : UInt 8
  private secret : Bytes 4
  let returned := witness selectBytes(amount, secret)
  output leaked : UInt 8 := byteAt(returned, 2)
end

end WitnessVisibility

noctium_contract WitnessVisibility where
  entry selectedByte uses WitnessVisibility.revealSelected where
    return releasedResult : UInt 8 := released
  end
  entry privateSelectedByte uses WitnessVisibility.revealFromPrivateInputs where
    return releasedResult : UInt 8 := released
  end
end
