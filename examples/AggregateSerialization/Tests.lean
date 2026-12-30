import Contract
import Noctium.Testing

open Noctium.Testing AggregateSerialization
test_interface Codec

private def approval (frame : List Nat) := unit "an active payment returns the trailing memo byte" do
  let s ← call (← Codec.deploy) (Codec.authorize frame)
  unless Codec.authorize.approval s == some 42 do throw "wrong approval code"

#guard match (approval [44, 1, 1, 0, 1, 0, 12, 42, 0]).result with
  | .error reason => reason.startsWith "call input 1 'frame': supply exactly 10 bytes."
  | .ok _ => false

def tests := [approval [44, 1, 1, 0, 1, 0, 12, 42, 0, 0]]
