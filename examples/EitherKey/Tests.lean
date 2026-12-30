import Contract
import Noctium.Testing

open Noctium.Testing
test_interface EitherKey

private def code (byte : Nat) := List.replicate 32 byte

private def fingerprint (byte : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((code byte).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def start := EitherKey.deploy (hashA := fingerprint 1) (hashB := fingerprint 2)

private def stopWith (byte : Nat) := EitherKey.stop (code := code byte)

private def checkState (s : Snapshot EitherKey) (stopped : Bool) : Check Unit := do
  unless EitherKey.stopped s == some stopped do throw "unexpected stop state"
  unless EitherKey.A s == some (fingerprint 1) && EitherKey.B s == some (fingerprint 2) do
    throw "fingerprints changed"

private def stop (byte : Nat) : Check (Snapshot EitherKey) := do
  let s ← call (← start) (stopWith byte)
  unless EitherKey.stop.done s == some true do throw "missing stop confirmation"
  checkState s true
  return s

def tests : List Test := [
  unit "A stops" do
    discard (stop 1),
  unit "B stops" do
    discard (stop 2),
  unit "wrong code leaves the contract running" do
    let running ← refuse (← start) "wrong code" (stopWith 3)
    checkState running false
    checkState (← call running (stopWith 1)) true,
  unit "B cannot stop again after A" do
    let kept ← refuse (← stop 1) "already stopped" (stopWith 2)
    checkState kept true,
  unit "deployment does not check that fingerprints differ" do
    let same ← EitherKey.deploy (hashA := fingerprint 1) (hashB := fingerprint 1)
    unless EitherKey.A same == some (fingerprint 1) && EitherKey.B same == some (fingerprint 1) &&
        EitherKey.stopped same == some false do
      throw "unexpected initial state"
    let stopped ← call same (stopWith 1)
    unless EitherKey.stopped stopped == some true do throw "matching code did not stop"
]
