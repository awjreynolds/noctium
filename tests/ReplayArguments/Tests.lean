import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Notes

private def bytes (size : Nat) := (List.range size).map (· + 1)

private def owner :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((bytes 32).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def send (sender : List Nat) :=
  Notes.send (secret := bytes 32) (sender := sender) (tag := bytes 3) (memo := bytes 64)
    (hidden := bytes 33) (memo_call_chunk_0 := bytes 3) (empty := []) (only := 0)
    (memo_call_chunk_3 := 4) (amount := 513) (urgent := true) (point := 12345) («pair.0» := 7) («pair.1» := true)

def tests : List Test := [
  unit "one note" do
    let start ← Notes.deploy
    discard (refuse start "wrong sender" (send (bytes 32)))
    let sent ← call start (send owner)
    unless Notes.memos sent owner == some (bytes 64) do throw "memo"
    unless Notes.total sent == some 513 do throw "amount"
]
