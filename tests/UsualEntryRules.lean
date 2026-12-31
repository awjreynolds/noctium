import examples.Ballot.Contract
import examples.Escrow.Contract
import tests.compact.usual.Pausable.Contract
import Noctium.Testing.Failure
import Noctium.Verification.FirstState

namespace UsualEntryRules
open Noctium (LedgerState Entrypoint Value)
open Noctium.Verification (deploy)
open Noctium.Testing (context)

private def key (n : Nat) := List.replicate 32 n

private def hash (bytes : List Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨(bytes.map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def account (n : Nat) := hash (key n)

private def deadline := 1893456000

private def atSecond (time : Nat) := {context with blockTimeSeconds := some time}

private def escrowAt (b s a time : Nat) :=
  (deploy Escrow context (account b, account s, account a, time)).toOption

#guard (escrowAt 1 1 3 deadline).isNone
#guard (escrowAt 1 2 1 deadline).isNone
#guard (escrowAt 1 2 2 deadline).isNone
#guard (escrowAt 1 2 3 1700000000).isNone
#guard (escrowAt 1 2 3 100000000000).isNone
#guard (escrowAt 1 2 3 1700000001).isSome
#guard (escrowAt 1 2 3 99999999999).isSome

private def settlement (time caller : Nat) (release refund : Bool) : Bool := Id.run do
  let some start := escrowAt 1 2 3 deadline | return false
  let args := [("secret", Value.bytes 32 (key caller))]
  let ran (entrypoint : Entrypoint) := (entrypoint.run (atSecond time) args start).toOption.isSome
  return start.cells.lookup "buyer" == some (.bytes 32 (account 1)) &&
    start.cells.lookup "seller" == some (.bytes 32 (account 2)) &&
    start.cells.lookup "arbiter" == some (.bytes 32 (account 3)) &&
    start.cells.lookup "deadline" == some (.uint (2^64 - 1) deadline) &&
    start.cells.lookup "locked" == some (.uint 255 100) && start.maps == [("credits", [])] &&
    ran (Escrow.entrypoints[0]'(by decide)) == release &&
    ran (Escrow.entrypoints[1]'(by decide)) == refund

#guard settlement (deadline - 1) 1 true false
#guard settlement (deadline - 1) 3 true false
#guard settlement deadline 1 false true
#guard settlement (deadline + 1) 1 false true

private def roster := hash (account 1 ++ account 2)

private def ballotAt (time : Nat) := (deploy Ballot context (roster, time)).toOption

#guard (ballotAt 1700000000).isNone
#guard (ballotAt 100000000000).isNone
#guard (ballotAt 1700000001).isSome
#guard (ballotAt 99999999999).isSome

private def vote (time who other salt choice : Nat) (state : LedgerState) :=
  let digest := hash (account who ++ key salt ++ (choice :: List.replicate 31 0))
  (Ballot.entrypoints[0]'(by decide) |>.run (atSecond time) [
    ("secret", .bytes 32 (key who)), ("salt", .bytes 32 (key salt)), ("choice", .uint 255 choice),
    ("voter", .bytes 32 (account who)), ("sibling", .bytes 32 (account other)),
    ("commitment", .bytes 32 digest)] state).toOption.map Prod.snd

private def ballotWindow : Bool := Id.run do
  let some start := ballotAt deadline | return false
  let some one := vote (deadline - 1) 1 2 5 1 start | return false
  let some both := vote (deadline - 1) 2 1 6 0 one | return false
  let tally := fun time => (Ballot.entrypoints[1]'(by decide) |>.run (atSecond time) [
    ("left", .bytes 32 (account 1)), ("right", .bytes 32 (account 2)),
    ("saltA", .bytes 32 (key 5)), ("saltB", .bytes 32 (key 6)),
    ("choiceA", .uint 255 1), ("choiceB", .uint 255 0), ("total", .uint 255 1)] both).toOption.isSome
  return start.cells.lookup "root" == some (.bytes 32 roster) &&
    start.cells.lookup "cutoff" == some (.uint (2^64 - 1) deadline) &&
    start.cells.lookup "counted" == some (.bool false) &&
    start.cells.lookup "yesCount" == some (.uint 255 0) && start.maps == [("votes", [])] &&
    (vote deadline 2 1 6 0 one).isNone && (vote (deadline + 1) 2 1 6 0 one).isNone &&
    !(tally (deadline - 1)) && tally deadline && tally (deadline + 1)

#guard ballotWindow

private def pauseAndRead : Bool := Id.run do
  let some start := (deploy Pausable context (account 1, (7 : Nat), (42 : Nat))).toOption | return false
  let some (result, same) := (Pausable.entrypoints[0]'(by decide) |>.run context
    [("account", .uint 255 7)] start).toOption | return false
  let some (_, paused) := (Pausable.entrypoints[1]'(by decide) |>.run context
    [("secret", .bytes 32 (key 1))] same).toOption | return false
  return start.cells.lookup "guardian" == some (.bytes 32 (account 1)) &&
    start.cells.lookup "paused" == some (.bool false) &&
    start.maps == [("balances", [(.uint 255 7, .uint 4294967295 42)])] &&
    result == [("balance", .uint 4294967295 42)] && paused.events == [(.paused, [])]

#guard pauseAndRead

end UsualEntryRules
