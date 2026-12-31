# Side by side with Compact

Five usual contracts, each written in Compact and in Noctium from the same rules. A program makes the same calls to both and compares every answer. It also writes this page, so change the program and not the page.

"Same results, checker" means that both sides gave the same answer to every call in the list, apart from the differences named below. Compact 0.38.0 ran as the JavaScript that its compiler writes. Noctium ran its source and then its compiled circuit in Midnight's checker. There was no proof and no ledger. The calls are a chosen sample: they do not show that no other call differs.

## The nine entries

In each pair the first number is Compact's. The refusals are Noctium's:

- By circuit: the source refused, and then the compiled circuit refused in the checker.
- Before it: the host refused while it prepared the call, so no circuit ran. An example is a read of a missing entry.
- By source only: the source refused, but the replay could not prepare the call for the circuit. Examples are an argument outside its type, and a sum below the failed `assert` that does not fit. These calls say nothing about the circuit.

| Entry | Level | Calls | Accepted | Refused by circuit | Refused before it | Refused by source only | k | Rows | Noctium form |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Token.debit` | same results, checker | 234 | 122 | 110 | 0 | 2 | 9 / 9 | 67 / 149 | condition repeated |
| `Mine.mint` | same results, checker | 221 | 165 | 51 | 0 | 5 | 13 / 13 | 2137 / 2472 | condition repeated |
| `Mine.transfer` | same results, checker | 144 | 40 | 45 | 25 | 34 | 13 / 13 | 2226 / 2351 | condition repeated |
| `Vault.deposit` | same results, checker | 176 | 140 | 32 | 0 | 4 | 9 / 9 | 96 / 136 | stated once |
| `Vault.withdraw` | same results, checker | 144 | 38 | 30 | 74 | 2 | 9 / 9 | 75 / 183 | condition repeated |
| `Escrow.release` | same results, checker | 130 | 34 | 50 | 44 | 2 | 13 / 13 | 2015 / 2270 | stated once |
| `Escrow.refund` | same results, checker | 146 | 18 | 115 | 11 | 2 | 13 / 13 | 2008 / 2131 | stated once |
| `Ballot.vote` | same results, checker | 428 | 260 | 125 | 15 | 28 | 14 / 14 | 13771 / 13732 | stated once |
| `Ballot.tally` | same results, checker | 219 | 53 | 58 | 40 | 68 | 14 / 14 | 12000 / 11958 | stated once |

"Condition repeated" means that the Noctium contract states the condition of an `assert` again with `when` on a line below it. "Stated once" means that it does not. Compact never needs the repetition.

## The five contracts

| Contract | Sources | Seconds to compile | Lines | Deployments | Planted differences noticed |
| --- | --- | --- | --- | --- | --- |
| `Token` | [Compact](../../tests/compact/usual/Token.compact) / [Noctium](../../examples/Token/Contract.lean) | 0.2 / 1.9 | 14 / 19 | 47 | 4 of 4 |
| `Mine` | [Compact](../../tests/compact/usual/Owned.compact) / [Noctium](../../examples/Owned/Contract.lean) | 0.2 / 1.7 | 32 / 42 | 71 | 11 of 11 |
| `Vault` | [Compact](../../tests/compact/usual/Vault.compact) / [Noctium](../../tests/compact/usual/Vault/Contract.lean) | 0.2 / 1.7 | 29 / 36 | 62 | 10 of 10 |
| `Escrow` | [Compact](../../tests/compact/usual/Escrow.compact) / [Noctium](../../examples/Escrow/Contract.lean) | 0.2 / 2.0 | 43 / 51 | 90 | 19 of 21 |
| `Ballot` | [Compact](../../tests/compact/usual/Ballot.compact) / [Noctium](../../examples/Ballot/Contract.lean) | 0.3 / 2.1 | 52 / 65 | 170 | 28 of 28 |

Seconds are the middle of three runs on one Apple computer, without keys, and change from run to run. Lines are counted without blank lines and comments.

## What is compared

After each deployment and each call:

- Accepted or refused, and the text of the `assert` that refused.
- Every stored field with every entry of each map, also after a refusal.
- For an accepted call, each public read and write in its order, with the key and the value.

No entry returns a value and none emits an event, so there is nothing to compare for these two.

The calls follow fixed rules: each limit, one below and one above it, a missing entry, a second call, each check broken alone and in pairs, one second around a deadline, each input changed by one and moved to the edge of its type, and random calls from the seed 42.

## Differences on purpose

Each other difference makes the check fail.

| Difference | Calls | What is still compared | Reason |
| --- | --- | --- | --- |
| published arguments | 818 | Noctium publishes exactly the arguments that the contract marks `public`, in their order and with their values, before all else. All other reads and writes are the same. | The Noctium contract states `public` for the argument, and the call then shows its whole value. Compact shows only what an instruction uses. So a Noctium vote shows the hash of the other member, and the Compact vote does not. |
| argument outside its type | 59 | Both refuse before the contract runs. The texts differ. | The contract states only the type of the argument. The host of each language names the argument in its own words. |
| read of a missing entry | 139 | Both refuse. The texts differ. | The contract reads the entry without a check of its own, so it states no text. Each language gives the name of its own failed read. |
| sum that does not fit | 1 | Both refuse. The texts differ, and the Noctium circuit is not asked: its replay prepares no call for such a sum. | The contract narrows a sum without a check of its own, so it states no text. |

The secret of a caller is a private argument on both sides. A Compact contract often takes it from a witness instead.

## Planted differences

The program changes one line of the Compact contract at a time: it removes a check, moves a limit by one, or swaps two writes. The comparison must then fail. A removed check or a moved limit must change a verdict or the text of a refusal.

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
