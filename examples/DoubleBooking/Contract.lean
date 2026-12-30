import Noctium
open scoped Noctium

/-- Each booking requires the same ticket number. -/
noctium_circuit bookingInputs where
  public confirm : Bool
  /-- The expected ticket number is visible in this source. -/
  private ticket : Native
  assert eq(ticket, 73), "invalid ticket"
end

/-- Two public flags record bookings for one reservation. -/
noctium_contract DoubleBooking where
  cell alice : Bool
  cell bob : Bool
  constructor() where
    initialize alice := false
    initialize bob := false
  end
  /-- With a valid ticket and confirmation, anyone may book Alice unless Bob has booked. -/
  entry bookAlice uses bookingInputs where
    read bob as taken
    assert eq(taken, false), "already booked"
    write alice := true
    assert eq(confirm, true), "cancelled"
  end
  /-- With a valid ticket and confirmation, anyone may book Bob even after Alice has booked. -/
  entry bookBob uses bookingInputs where
    write bob := true
    assert eq(confirm, true), "cancelled"
  end
end
