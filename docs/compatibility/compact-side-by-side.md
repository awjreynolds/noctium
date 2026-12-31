# Side by side with Compact

Five usual contracts and one small contract, each written in Compact and in Noctium from the same rules. A program makes the same calls to both and compares every answer. It also writes this page, so change the program and not the page.

"Same results, checker" means that both sides gave the same answer to every call in the list, apart from the differences named below. Compact 0.38.0 ran as the JavaScript that its compiler writes. Noctium ran its source and then its compiled circuit in Midnight's checker. No Compact circuit ran, and there was no proof and no ledger. The calls are a chosen sample: they do not show that no other call differs.

## The entries

The first nine are the usual ones. `Pausable` joins them because it has an entry that returns a value and one that emits an event.

In each pair the first number is Compact's. The refusals are Noctium's:

- By circuit: the source refused, and then the compiled circuit refused in the checker.
- Before it: the host refused while it prepared the call, so no circuit ran. An example is a read of a missing entry.
- By source only: the source refused, but the replay could not prepare the call for the circuit. Examples are an argument outside its type, and a sum below the failed `assert` that does not fit. These calls say nothing about the circuit.

| Entry | Level | Calls | Accepted | Refused by circuit | Refused before it | Refused by source only | k | Rows | Noctium form |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Token.debit` | same results, checker | 234 | 122 | 110 | 0 | 2 | 9 / 9 | 67 / 149 | condition repeated |
| `Mine.mint` | same results, checker | 230 | 173 | 52 | 0 | 5 | 13 / 13 | 2137 / 2472 | condition repeated |
| `Mine.transfer` | same results, checker | 150 | 43 | 47 | 25 | 35 | 13 / 13 | 2226 / 2351 | condition repeated |
| `Vault.deposit` | same results, checker | 176 | 140 | 32 | 0 | 4 | 9 / 9 | 96 / 136 | stated once |
| `Vault.withdraw` | same results, checker | 144 | 38 | 30 | 74 | 2 | 9 / 9 | 75 / 183 | condition repeated |
| `Escrow.release` | same results, checker | 130 | 34 | 50 | 44 | 2 | 13 / 13 | 2015 / 2270 | stated once |
| `Escrow.refund` | same results, checker | 146 | 18 | 115 | 11 | 2 | 13 / 13 | 2008 / 2131 | stated once |
| `Ballot.vote` | same results, checker | 476 | 298 | 134 | 15 | 29 | 14 / 14 | 13771 / 13732 | stated once |
| `Ballot.tally` | same results, checker | 237 | 62 | 63 | 40 | 72 | 14 / 14 | 12000 / 11958 | stated once |
| `Pausable.balanceOf` | same results, checker | 129 | 73 | 55 | 0 | 1 | 6 / 9 | 48 / 57 | condition repeated |
| `Pausable.pause` | same results, checker | 117 | 24 | 91 | 0 | 2 | 13 / 13 | 1999 / 2102 | stated once |

"Condition repeated" means that the Noctium contract states the condition of an `assert` again with `when` on a line below it. "Stated once" means that it does not. Compact never needs the repetition.

## The contracts

| Contract | Sources | Seconds to compile | Lines | Deployments | Planted differences noticed |
| --- | --- | --- | --- | --- | --- |
| `Token` | [Compact](../../tests/compact/usual/Token.compact) / [Noctium](../../examples/Token/Contract.lean) | 0.2 / 1.8 | 14 / 19 | 47 | 4 of 4 |
| `Mine` | [Compact](../../tests/compact/usual/Owned.compact) / [Noctium](../../examples/Owned/Contract.lean) | 0.2 / 1.9 | 32 / 42 | 75 | 11 of 11 |
| `Vault` | [Compact](../../tests/compact/usual/Vault.compact) / [Noctium](../../tests/compact/usual/Vault/Contract.lean) | 0.3 / 2.3 | 29 / 36 | 62 | 10 of 10 |
| `Escrow` | [Compact](../../tests/compact/usual/Escrow.compact) / [Noctium](../../examples/Escrow/Contract.lean) | 0.3 / 2.4 | 43 / 51 | 90 | 19 of 21 |
| `Ballot` | [Compact](../../tests/compact/usual/Ballot.compact) / [Noctium](../../examples/Ballot/Contract.lean) | 0.2 / 1.8 | 52 / 65 | 189 | 28 of 28 |
| `Pausable` | [Compact](../../tests/compact/usual/Pausable.compact) / [Noctium](../../tests/compact/usual/Pausable/Contract.lean) | 0.2 / 1.9 | 22 / 32 | 50 | 7 of 7 |

Seconds are the middle of three runs on one Apple computer, without keys, and change from run to run. Lines are counted without blank lines and comments.

## What is compared

After each deployment and each call:

- Accepted or refused, and the text of the `assert` that refused.
- Every stored field with every entry of each map, also after a refusal.
- For an accepted call, each public read and write in its order, with the key and the value.
- The returned value. Only `Pausable.balanceOf` returns one.
- Each event with its kind and content, in its order among the reads and writes. Only `Pausable.pause` emits one.

The calls follow fixed rules: each limit, one below and one above it, a missing entry, a second call, each check broken alone and in pairs, one second around a deadline, each input changed by one and moved to the edge of its type, two inputs of one type swapped, and random calls from the seed 42.

## Differences on purpose

Each other difference makes the check fail.

| Difference | Calls | What is still compared | Reason |
| --- | --- | --- | --- |
| published arguments | 949 | Noctium publishes exactly the arguments that the contract marks `public`, in their order and with their values, before all else. All other reads and writes are the same. | The Noctium contract states `public` for the argument, and the call then shows its whole value. Compact shows only what an instruction uses. So a Noctium vote shows the hash of the other member, and the Compact vote does not. |
| argument outside its type | 66 | Both refuse before the contract runs. The texts differ. | The contract states only the type of the argument. The host of each language names the argument in its own words. |
| read of a missing entry | 139 | Both refuse. The texts differ. | The contract reads the entry without a check of its own, so it states no text. Each language gives the name of its own failed read. |
| sum that does not fit | 1 | Both refuse. The texts differ, and the Noctium circuit is not asked: its replay prepares no call for such a sum. | The contract narrows a sum without a check of its own, so it states no text. |

The secret of a caller is a private argument on both sides. A Compact contract often takes it from a witness instead.

A form of Compact that both sides leave out on purpose:

| Form | In Compact | Used here instead | Reason | Test |
| --- | --- | --- | --- | --- |
| owner by `ownPublicKey()` | An `assert` on `ownPublicKey()` compiles. | Both owner contracts store the hash of a secret, and each call proves that the caller knows the secret. | The caller chooses the value that `ownPublicKey()` returns, so it does not show who calls. Source: [Midnight, smart contract security](https://docs.midnight.network/compact/smart-contract-security#ownpublickey-is-a-witness-function). | `Mine.mint` refuses a wrong secret on both sides with "not the owner". |

`Mine` and `Pausable` hash the secret alone, in both languages. Midnight's page hashes a label together with the secret, so that the same secret gives another hash in another application. The next step is to add a label on both sides.

## Planted differences

The program changes one line of the Compact contract at a time: it removes a check or an event, moves a limit by one, emits another event, changes a returned value, or swaps two public actions. The comparison must then fail. A removed check or a moved limit must change a verdict or the text of a refusal.

These changes make another contract with the same behaviour, so no call can notice them:

- `Escrow` line 30, limit one higher in `assert(amount > 0, "closed");`: The contract locks 100 and then 0, so no call meets 1.
- `Escrow` line 42, limit one higher in `assert(amount > 0, "closed");`: The contract locks 100 and then 0, so no call meets 1.

## Run it

```sh
source scripts/noctium-dev-env.sh
lake build noctium Noctium.Testing
cargo build --manifest-path runtime/Cargo.toml --locked --bin noctium-replay
python3 -B scripts/compact_tools.py --install
python3 -B scripts/run-compact-comparisons.py usual-contracts.mjs
```

The run fails when its result differs from [the record](compact-side-by-side.json) in anything but the seconds. Then read the difference and write the new record and page with `node tests/compact/usual-contracts.mjs $(python3 -B scripts/compact_tools.py) --write`.

A run takes a few minutes and needs the built compiler, so GitHub does not start it. GitHub checks that this page follows from the record. When a contract changed after the run, `node tests/compact/usual/table.mjs` writes the page again and takes the level away from its entries, until the next run.
