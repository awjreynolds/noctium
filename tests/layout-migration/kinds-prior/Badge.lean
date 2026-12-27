import Noctium.Frontend

open scoped Noctium

noctium_circuit storeInputs where
  public newCount : UInt 8
  public newActive : Bool
  public newLevel : UInt 16
  public newOwner : Native
  public newLabel : Bytes 32
end

noctium_contract Badge where
  cell count : UInt 8
  cell active : Bool
  cell level : UInt 16
  cell owner : Native
  cell label : Bytes 32
  cell note : OpaqueBytes
  cell title : OpaqueString
  constructor(memo : OpaqueBytes) where
    initialize note := memo
    initialize title := "title"
  end

  entry store uses storeInputs where
    write count := newCount
    write active := newActive
    write level := newLevel
    write owner := newOwner
    write label := newLabel
  end
end
