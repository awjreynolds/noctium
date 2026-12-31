import Noctium.Frontend

open scoped Noctium

noctium_circuit writeText where
  public slot : Bytes32
  public text : OpaqueString
end

noctium_circuit findText where
  public slot : Bytes32
end

noctium_contract CallerText where
  sealed cell title : OpaqueString
  cell note : OpaqueString
  tree notes : Bytes32 => OpaqueString
  map amounts : OpaqueString => UInt 64

  constructor(name : OpaqueString) where
    initialize title := name
  end

  entry store uses writeText where
    write note := disclose(text)
    insert notes[disclose(slot)] := disclose(text)
    insert amounts[disclose(text)] := 7
  end

  entry fetch uses findText where
    read notes[disclose(slot)] as saved
    return text : OpaqueString := saved
  end
end
