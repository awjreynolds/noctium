import Noctium.Frontend
open scoped Noctium

noctium_circuit bookingInputs where
  public confirm : Bool
  private ticket : Native
  assert eq(ticket, 73), "invalid ticket"
end

noctium_contract DoubleBooking where
  cell alice : Bool
  cell bob : Bool
  constructor() where
    initialize alice := false
    initialize bob := false
  end
  entry bookAlice uses bookingInputs where
    read bob as taken
    assert eq(taken, false), "already booked"
    write alice := true
    assert eq(confirm, true), "cancelled"
  end
  entry bookBob uses bookingInputs where
    write bob := true
    assert eq(confirm, true), "cancelled"
  end
end
