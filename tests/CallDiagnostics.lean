import Noctium.Testing

open Noctium.Testing
open scoped Noctium

noctium_circuit payment where
  public account : UInt 8
  public amount : UInt 8
  private pin : UInt 32
end

noctium_circuit receipt where
  public owner : Bytes32
  public serial : UInt 8
end

noctium_circuit verifyPin where
  private pin : UInt 32
  public expected : UInt 32
  assert pin == expected, "wrong pin"
end

noctium_contract Accounts where
  cell cap : UInt 8
  map balances : UInt 8 => UInt 8
  tree receipts : Bytes32 => UInt 8 => UInt 8
  constructor() where
    initialize cap := 20
  end
  entry withdraw uses payment where
    read balances[account] as held
    assert amount <= held, "no balance"
  end
  entry deposit uses payment where
    read cap as ceiling
    assert amount < ceiling, "over cap"
  end
  entry lookup uses receipt where
    read receipts[owner][serial] as found
  end
  entry unlock uses verifyPin where
  end
end

test_interface Accounts

private def failure (check : Check Unit) : String :=
  match (unit "test" check).result with
  | .error reason => reason
  | .ok _ => "unexpected pass"

private def missing := failure do
  discard (refuse (← Accounts.deploy) "no balance" (Accounts.withdraw 9 1 871532409))

private def limit := failure do
  discard (call (← Accounts.deploy) (Accounts.deposit 7 20 871532409))

private def wrongPin := failure do
  discard (call (← Accounts.deploy) (Accounts.unlock 871532409 25))

private def missingReceipt := failure do
  discard (call (← Accounts.deploy) (Accounts.lookup (List.range 32) 11))

private def source := Accounts.span.file

#guard missing ==
  s!"expected refusal: no balance, actual: missingKey\n  withdraw(account=9, amount=1) at {source}:53:12, read balances[9] at {source}:31:5\nhelp: Key absent. Use 'member ... as known' then 'assert known, \"unknown account\"' before a plain 'read'. To start at zero, use 'when known read'."

#guard limit ==
  s!"unexpected refusal: over cap (expected acceptance)\n  deposit(account=7, amount=20) at {source}:56:12\n  expected 20 < 20 at {source}:36:5"

#guard wrongPin ==
  s!"unexpected refusal: wrong pin (expected acceptance)\n  unlock(expected=25) at {source}:59:12\n  expected pin (private) == 25 at {source}:20:3"

#guard missingReceipt ==
  s!"missing or non-scalar nested map value 'receipts'\n  lookup(serial=11) at {source}:62:12, read receipts[0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f][11] at {source}:39:5\nhelp: Key absent. Use 'member ... as known' then 'assert known, \"unknown account\"' before a plain 'read'. To start at zero, use 'when known read'."

/--
error: Unknown circuit 'paymnt'.
help: Did you mean 'payment'?
-/
#guard_msgs in
noctium_contract Typo where
  entry update uses paymnt where
  end
end

noctium_circuit lookupInputs where
  public key : Bytes 128
  private pin : UInt 32
end

noctium_contract Directory where
  map archive : Bytes 128 => UInt 8
  map codes : UInt 32 => UInt 8
  entry search uses lookupInputs where
    read archive[key] as found
  end
  entry checkPin uses lookupInputs where
    read codes[disclose(pin)] as found
  end
end

test_interface Directory

private def longKey := failure do
  discard (call (← Directory.deploy) (Directory.search (List.range 128) 871532409))

private def hiddenKey := failure do
  discard (call (← Directory.deploy) (Directory.checkPin (List.range 128) 871532409))

#guard longKey.contains "archive[0x0001020304050607…78797a7b7c7d7e7f (128 bytes)]"
#guard hiddenKey.contains "codes[pin (private)]" && !hiddenKey.contains "871532409"

noctium_contract Tickets where
  tree tickets : struct Ticket { owner : Bytes32 serial : UInt 8 } => UInt 8
  entry inspect uses receipt where
    read tickets[fields(owner, serial)] as found
  end
end

private def missingTicket := failure do
  let op := Tickets.entrypoints[0]'(by decide)
  let request : Call := ⟨op, [("owner", .bytes 32 (List.range 32)), ("serial", .uint 255 7)]⟩
  let initial : Snapshot Tickets := {ledger := {trees := [("tickets", .map [])]}}
  discard (call initial {request, guards := [], constraints := [], reads := [], stages := []})

#guard missingTicket.contains
  "tickets[fields(0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f, 7)]"

private def exceeds := failure do
  let initial ← Accounts.deploy
  let funded := { initial with ledger := { initial.ledger with maps := [("balances", [(.uint 255 9, .uint 255 12)])] } }
  discard (call funded (Accounts.withdraw 9 13 871532409))

#guard exceeds.contains "expected 13 <= 12"
