import Contract
import Noctium.Testing

open Noctium.Testing
test_interface DoubleBooking

private def alice (confirm : Bool) := DoubleBooking.bookAlice (confirm := confirm) (ticket := 73)
private def bob (confirm : Bool) := DoubleBooking.bookBob (confirm := confirm) (ticket := 73)

private def exclusive (state : Snapshot DoubleBooking) : Bool :=
  !(DoubleBooking.alice state == some true && DoubleBooking.bob state == some true)

def tests : List Test := [
  property "each booking alone" [alice, bob] fun book => do
    unless exclusive (← call (← DoubleBooking.deploy) (book true)) do throw "double booking",
  unit "invalid ticket for either booking" do
    discard (refuse (← DoubleBooking.deploy) "invalid ticket" (DoubleBooking.bookAlice (confirm := true) (ticket := 74)))
    discard (refuse (← DoubleBooking.deploy) "invalid ticket" (DoubleBooking.bookBob (confirm := true) (ticket := 74))),
  sequences "bookings" DoubleBooking.deploy {
    seed := 42
    runs := 12
    depth := 8
    calls := [alice, bob].map fun book => fun g => book (randBool g).1
    invariants := [("one reservation", exclusive)]
  }
]
