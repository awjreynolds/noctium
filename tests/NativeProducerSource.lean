import Noctium.Frontend
open scoped Noctium

noctium_circuit publicBoolRoundTrip where
  public flag : Bool
  output result : Bool := flag
end

noctium_contract PublicBoolCell where
  cell enabled : Bool
  entry apply uses publicBoolRoundTrip where
    read enabled as old
    assert eq(old, flag), "old does not match flag"
    write enabled := flag
  end
end
