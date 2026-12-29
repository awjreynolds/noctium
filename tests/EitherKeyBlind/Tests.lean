import Contract
import Noctium.Testing

open Noctium.Testing
test_interface EmergencyStop

private def key (n : Nat) := List.range 32 |>.map (· + n)

private def digest (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def start (b : Nat) := EmergencyStop.deploy (hashA := digest 0) (hashB := digest b)

private def attempt (n : Nat) := EmergencyStop.stop (code := key n)

private def inspectState (s : Snapshot EmergencyStop) (b : Nat) (halted : Bool) : Check Unit := do
  unless EmergencyStop.A s == some (digest 0) && EmergencyStop.B s == some (digest b) &&
      EmergencyStop.stopped s == some halted do throw "unexpected switch state"

private def exercise (b n : Nat) : Check Unit := do
  let initial ← start b
  inspectState initial b false
  let retry ← refuse initial "unknown code" (attempt 42)
  inspectState retry b false
  let done ← call retry (attempt n)
  unless EmergencyStop.stop.success done == some true do throw "wrong result"
  inspectState done b true
  inspectState (← refuse done "already stopped" (attempt (b - n))) b true

def tests : List Test := [
  unit "first code" (exercise 224 0),
  unit "second code" (exercise 224 224),
  unit "equal fingerprints" (exercise 0 0)
]
