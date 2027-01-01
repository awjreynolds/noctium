# Side by side with Compact

Five usual contracts and one small contract, each written in Compact and in Noctium from the same rules. A program makes the same calls to both and compares every answer. It also writes this page, so change the program and not the page.

**Do not copy `Token` and `Vault` as they are.** They keep accounts only: they do not check who holds an account and they move no coins, so anyone can take from any account with `Token.debit` and `Vault.withdraw`.

"Same results, checker" means that both sides gave the same answer to every call in the list, apart from the differences named below. Compact 0.38.0 ran as the JavaScript that its compiler writes. Noctium ran its source and then its compiled circuit in Midnight's checker. No Compact circuit ran, and this level has no proof and no ledger. The calls are a chosen sample: they do not show that no other call differs.

"Same results, ledger" means that the entry also has the level above, and that a local Midnight node with ledger 10.1.0.0-rc.0 finalized or refused each saved Noctium call of it with the same outcome as Compact's JavaScript gave to that call from the same stored state. [What was compared](#on-a-ledger) is below.

The run made 576 deployments and 2352 calls on each side. Compact answered all of them in the generated JavaScript. Of the calls, Noctium's checker accepted 1179 in the circuit and refused 883 in the circuit. The host refused 223 before a circuit ran, and 67 were refused by the source only. The program also planted 392 differences and noticed 380. 12 cannot change an answer.

## The entries

The first nine are the usual ones. `Pausable` joins them because it has an entry that returns a value and one that emits an event.

In each pair the first number is Compact's. The refusals are Noctium's:

- By circuit: the source refused, and then the compiled circuit refused in the checker.
- Before it: the host refused while it prepared the call, so no circuit ran. An example is a read of a missing entry.
- By source only: the source refused, and there was no call for the circuit. Examples are an argument outside its type, a sum that does not fit where no `assert` refused, and a second vote that an `assert` refused before the check for a present entry. These calls say nothing about the circuit.

"Key k" is the exponent Midnight’s default key generator selects for each circuit. The comparison calls the same selector on both compiled circuits without generating keys. A table has 2 to the power k rows. "Model k" is the smallest exponent the row model reports as fitting. "Rows" counts work rows and excludes custom gates and lookups.

| Entry | Level | Calls | Accepted | Refused by circuit | Refused before it | Refused by source only | Key k | Model k | Rows | Noctium form |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Token.debit` | same results, ledger | 249 | 131 | 116 | 0 | 2 | 9 / 9 | 9 / 9 | 67 / 68 | stated once |
| `Mine.mint` | same results, ledger | 295 | 237 | 53 | 0 | 5 | 13 / 13 | 13 / 13 | 2137 / 2283 | stated once |
| `Mine.transfer` | same results, ledger | 168 | 58 | 76 | 27 | 7 | 13 / 13 | 13 / 13 | 2226 / 2271 | stated once |
| `Vault.deposit` | same results, ledger | 214 | 175 | 35 | 0 | 4 | 9 / 9 | 9 / 9 | 96 / 136 | stated once |
| `Vault.withdraw` | same results, ledger | 157 | 48 | 31 | 76 | 2 | 9 / 9 | 9 / 9 | 75 / 72 | stated once |
| `Escrow.release` | same results, ledger | 132 | 35 | 50 | 45 | 2 | 13 / 13 | 13 / 13 | 2015 / 2270 | stated once |
| `Escrow.refund` | same results, ledger | 148 | 19 | 115 | 12 | 2 | 13 / 13 | 13 / 13 | 2008 / 2131 | stated once |
| `Ballot.vote` | same results, ledger | 489 | 307 | 134 | 19 | 29 | 14 / 14 | 14 / 14 | 13771 / 13732 | stated once |
| `Ballot.tally` | same results, ledger | 243 | 63 | 125 | 44 | 11 | 14 / 14 | 14 / 14 | 12000 / 11958 | stated once |
| `Pausable.balanceOf` | same results, ledger | 140 | 82 | 57 | 0 | 1 | 9 / 9 | 6 / 6 | 48 / 41 | stated once |
| `Pausable.pause` | same results, ledger | 117 | 24 | 91 | 0 | 2 | 13 / 13 | 13 / 13 | 1999 / 2102 | stated once |

"Condition repeated" means that the Noctium contract states the condition of an `assert` again with `when` on a line below it. "Stated once" means that it does not. Compact never needs the repetition.

`Ballot.compact` also exports `opening`. It is a helper for this test, which uses it to check that both sides hash a vote to the same bytes. It is a pure function: it reads and writes no state, so it is no entry and has no row here.

## On a ledger

The saved run is of commit `9fa59a212e8f2df0c1c7ce3911ea3d0e3172542e`.

| Entry | Finalized | Refused by ledger | Sent again |
| --- | --- | --- | --- |
| `Token.debit` | 1 | 0 | 0 |
| `Mine.mint` | 1 | 0 | 1 |
| `Mine.transfer` | 1 | 0 | 0 |
| `Vault.deposit` | 1 | 0 | 0 |
| `Vault.withdraw` | 1 | 0 | 0 |
| `Escrow.release` | 1 | 1 | 0 |
| `Escrow.refund` | 1 | 0 | 0 |
| `Ballot.vote` | 2 | 0 | 0 |
| `Ballot.tally` | 1 | 0 | 0 |
| `Pausable.balanceOf` | 1 | 0 | 0 |
| `Pausable.pause` | 1 | 0 | 0 |

The suite [`usual-network`](../development/long-checks.md#the-record-of-usual-network) proves the Noctium calls and sends them to a local node. Then a program gives Compact's JavaScript the state that the node had stored before each call, the same inputs and the time of the block. It compares these parts:

- Finalized or refused. The one refused call is a release that was proved before its deadline and sent after it. Compact must accept it at the first time and refuse it at the second.
- Each public read and write and each event in the finalized transaction, in order. The published arguments are the [listed difference](#differences-on-purpose) of the same name.
- Every stored field after the call, read from the bytes that the node stored. After a refusal they must not change.
- The event that the finalized transaction emits, with its version, type and data.
- The returned value and its type. The node does not show a returned value: it comes from the program that made the call, and the transaction commits to it.

No Compact transaction was sent, so the node judged Noctium's calls only. These are one or two calls for each entry. "Sent again" counts a finalized transaction whose same bytes were sent a second time. The node must refuse it. Compact's JavaScript has no transactions, so there is nothing to compare there.

The node has ledger 10.1.0.0-rc.0. Our target is ledger 10.1.0.0-rc.2, and no node with it took part. A node gives no text with a refusal, so the texts are compared by the checker level only.

## The contracts

| Contract | Sources | Seconds to compile | Lines | Deployments | Planted differences noticed |
| --- | --- | --- | --- | --- | --- |
| `Token` | [Compact](../../tests/compact/usual/Token.compact) / [Noctium](../../examples/Token/Contract.lean) | 0.2 / 1.1 | 14 / 19 | 56 | 32 of 32 |
| `Mine` | [Compact](../../tests/compact/usual/Owned.compact) / [Noctium](../../examples/Owned/Contract.lean) | 0.3 / 1.3 | 32 / 42 | 97 | 87 of 87 |
| `Vault` | [Compact](../../tests/compact/usual/Vault.compact) / [Noctium](../../examples/Vault/Contract.lean) | 0.3 / 1.2 | 29 / 36 | 79 | 79 of 81 |
| `Escrow` | [Compact](../../tests/compact/usual/Escrow.compact) / [Noctium](../../examples/Escrow/Contract.lean) | 0.3 / 1.2 | 43 / 51 | 92 | 55 of 59 |
| `Ballot` | [Compact](../../tests/compact/usual/Ballot.compact) / [Noctium](../../examples/Ballot/Contract.lean) | 0.3 / 1.1 | 52 / 65 | 195 | 100 of 106 |
| `Pausable` | [Compact](../../tests/compact/usual/Pausable.compact) / [Noctium](../../tests/compact/usual/Pausable/Contract.lean) | 0.7 / 1.6 | 22 / 32 | 57 | 27 of 27 |

Seconds are the middle of three runs on one Apple computer, without keys, and change from run to run. Lines are counted without blank lines and comments.

The Noctium source of `Pausable` exists only for this test. The other five are examples of this repository.

## What is compared

After each deployment and each call:

- Accepted or refused, and the text of the `assert` that refused.
- Every stored field with every entry of each map, also after a refusal.
- For a read of a missing entry, the map and the key that failed.
- For an accepted call, each public read and write in its order, with the key and the value.
- The returned value, its type in whole bytes, and the field elements that the call commitment hashes for it. The hash holds no type, so a wider type would not show there. Only `Pausable.balanceOf` returns one.
- Each event with its kind and content, in its order among the reads and writes, and beside it the event as Midnight's own code decodes it, with its version, its type and its data. Only `Pausable.pause` emits one.

"Same results, checker" leaves out what only a proof and a ledger can show: that the ledger accepts the call, which the other level adds for its saved calls, how it orders calls and drops events that are too large, what remains when a later part of a transaction fails, and the call commitment itself, which in Compact holds every argument and in Noctium only those that `arguments [...]` selects, here none.

The calls follow fixed rules: each limit, one below and one above it, a missing entry, a second call, each check broken alone, combinations of two such calls, one second around a deadline, each input changed by one and moved to the edge of its type, two inputs of one type swapped, and random calls from the seed 42. A combination takes the inputs of both calls. Where both change the same input the second wins, so it does not always break two checks.

Four more rules look for a wrong key, a number that is too narrow, an edge value that is refused and a repeat that is accepted:

- Another key filled: the call names one account while another account holds something else, once with its own account empty and once with it filled. `Token` and `Pausable` hold one account, so there the other account is the only one filled. `Escrow` credits one account once, so there the account itself is another one.
- Sum past a narrower width: two accounts, or one, bring a stored number past 8 bits, past 16 bits and past one bit less than its type, where the type is wide enough and the contract can reach it. `Escrow` and `Ballot` have no such sum: they store at most 100 and 2.
- Edge with room for it: each number of a call goes to 0 and to the largest value of its type, in a state that has room for it. The call then runs twice, so an account is also emptied and asked again.
- Repeat with other inputs: a member votes, and then votes again with another salt and another choice.

One thing is not compared: the order in which a constructor writes. Compact's constructor writes field by field, and Noctium's gives only the finished state. A constructor that writes a value and then replaces it looks the same here.

## Differences on purpose

Each other difference in what is compared makes the check fail. The compared answers are those of the listed calls, and the text of each source gives the names of its entries. The names of arguments and what the two compilers write into their files are not compared. A difference counts as listed only in the named entries and for the same argument or the same read or write on both sides. The arguments that Noctium publishes stand in [a reviewed list](../../tests/compact/usual/public.json), not in the program's reading of the source.

| Difference | Where | Calls and deployments | What is still compared | Reason |
| --- | --- | --- | --- | --- |
| published arguments | all | 1101 | Noctium publishes exactly the arguments that a reviewed list names for the entry, in their order and with their values, before all else. A missing or an extra one fails. All other reads and writes are the same. | The Noctium contract states `public` for the argument, and the call then shows its whole value. Compact shows only what an instruction uses. So a Noctium vote shows the hash of the other member, and the Compact vote does not. |
| argument outside its type | all | 66 | Both refuse before the contract runs, and both name the first argument that is outside its type. The texts differ. | The contract states only the type of the argument. The host of each language names the argument in its own words. |
| read of a missing entry | Mine.transfer, Vault.withdraw, Ballot.tally | 147 | Both refuse at the same map with the same missing key. The texts differ. | The contract reads the entry without a check of its own, so it states no text. Each language gives the name of its own failed read. |
| sum that does not fit | Vault.deposit | 2 | Both refuse at the write of the same field. The texts differ, and the Noctium circuit is not asked: its replay prepares no call for such a sum. | The contract narrows a sum without a check of its own, so it states no text. |

The secret of a caller is a private argument on both sides. A Compact contract often takes it from a witness instead.

A form of Compact that both sides leave out on purpose:

| Form | In Compact | Used here instead | Reason | Test |
| --- | --- | --- | --- | --- |
| owner by `ownPublicKey()` | An `assert` on `ownPublicKey()` compiles. | Both owner contracts store the hash of a secret. `Mine.mint` and `Pausable.pause` check the secret of the caller against it, and `Mine.transfer` checks it against the sender. Anyone may call `Pausable.balanceOf`. | The caller chooses the value that `ownPublicKey()` returns, so it does not show who calls. Source: [Midnight, smart contract security](https://docs.midnight.network/compact/smart-contract-security#ownpublickey-is-a-witness-function). | `Mine.mint` refuses a wrong secret on both sides with "not the owner". |

`Mine` and `Pausable` hash the secret alone, in both languages. Midnight's page hashes a label together with the secret, so that the same secret gives another hash in another application. The next step is to add a label on both sides.

## Planted differences

The program makes one change to the Compact contract at a time: it removes a check or an event, moves a limit by one, emits another event, changes a returned value, swaps two public actions, uses another key in a map, narrows a number, uses another name of the same kind, refuses the smallest or the largest number, accepts a repeat that carries another value, or widens the type of a result. A key is changed for every account and also for one account only. A number in an argument or a cast is narrowed to each of 8, 16 and 32 bits below its type, and by one bit. Each number is replaced by every other number that the compiler takes there, and each 32-byte value by the next one. A stored number is narrowed to 8, 16 and 32 bits together with every write to it, because the compiler refuses one without the other. The comparison must then fail. A removed check, a moved limit or a narrower number must change a verdict or the text of a refusal, a changed event must change the decoded events, and a wider result must change its types.

These changes make another contract with the same behaviour, so no call can notice them:

- `Vault` line 22, number in a cast narrowed to 31 bits in `total = (sum + added) as Uint<32>;`: The 256 accounts hold at most 65535 each, so the total never needs more than 24 bits.
- `Vault` line 22, zero refused in amount in `total = (sum + added) as Uint<32>;`: The contract refuses a deposit of 0 before.
- `Escrow` line 21, zero refused in d in `locked = 100;`: The two checks of the date refuse this value before.
- `Escrow` line 21, the largest value refused in d in `locked = 100;`: The two checks of the date refuse this value before.
- `Escrow` line 30, limit one higher in `assert(amount > 0, "closed");`: The contract locks 100 and then 0, so no call meets 1.
- `Escrow` line 42, limit one higher in `assert(amount > 0, "closed");`: The contract locks 100 and then 0, so no call meets 1.
- `Ballot` line 16, zero refused in second in `yesCount = 0;`: The two checks of the date refuse this value before.
- `Ballot` line 16, the largest value refused in second in `yesCount = 0;`: The two checks of the date refuse this value before.
- `Ballot` line 37, the largest value refused in choice in `votes.insert(who, disclose(commitment));`: The contract takes only 0 and 1.
- `Ballot` line 57, the largest value refused in choiceA in `counted = true;`: The contract takes only 0 and 1 for each choice, so the total is at most 2.
- `Ballot` line 57, the largest value refused in choiceB in `counted = true;`: The contract takes only 0 and 1 for each choice, so the total is at most 2.
- `Ballot` line 57, the largest value refused in total in `counted = true;`: The contract takes only 0 and 1 for each choice, so the total is at most 2.

## Run it

```sh
source scripts/noctium-dev-env.sh
lake build noctium Noctium.Testing
cargo build --manifest-path runtime/Cargo.toml --locked --bin noctium-replay
python3 -B scripts/compact_tools.py --install
python3 -B scripts/run-compact-comparisons.py usual-contracts.mjs
```

The run fails when its result differs from [the record](compact-side-by-side.json) in anything but the seconds. Then read the difference and write the new record and page with `node tests/compact/usual-contracts.mjs $(python3 -B scripts/compact_tools.py) --write`.

A run takes a few minutes and needs the built compiler, so GitHub does not start it. GitHub checks that this page follows from the record and that the record names the present files, but it cannot prove that a full run took place. The record covers the contracts, the programs of this comparison and the replay program, not the Noctium compiler or the runtime library below them. When one of these files changed after the run, `node tests/compact/usual/table.mjs` writes the page again and takes the level away from the entries that depend on it, until the next run.

The ledger level has [its own record](compact-ledger.json). The suite `usual-network` ends with the comparison and is red after any difference. To renew the record, download `usual-live.json` from a green run of the checked out commit and run `python3 -B scripts/proofs/compare-usual-ledger.py --write usual-live.json`, then `node tests/compact/usual/table.mjs`. The program refuses the record of another commit. When a file below the record changed after the run, the page gives the entries that depend on it the checker level again.
