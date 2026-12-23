# Moving stored state to a new layout

Ledger 9 maintenance changes a contract's verifiers and its authority. It never
changes contract data. The ledger also does not record which layout the data
follows. A contract that needs a new layout therefore needs two finalized
transactions after its last old call.

1. The owner signs one maintenance update. It removes every version 1 verifier
   and installs a one-time migration entrypoint with the version 2 verifiers.
   The ledger applies the whole update or none of it.
2. A call to the migration entrypoint reads the old cells and writes the new
   ones under a proof.

Between the two, version 1 has no verifiers and version 2 refuses to run.

## The example

[`ByteTotal`](../../tests/layout-migration) stores one total.

| Source | Slot 0 | Slot 1 | Entrypoints |
| --- | --- | --- | --- |
| [Version 1](../../tests/layout-migration/prior/ByteTotal.lean) | `low : UInt 8` | `high : UInt 8` | `store`, `total` |
| [Migration](../../tests/layout-migration/migration/ByteTotal.lean) | old low byte, then the sum | old high byte, then 512 | `migrate` |
| [Version 2](../../tests/layout-migration/next/ByteTotal.lean) | `sum : UInt 16` | `sealed layout : UInt 16`, fixed at 512 | `increase`, `total` |

Version 1 cannot hold 512 in slot 1, so no state fits both versions. The
migration casts both old values to `UInt 8`, so a second migration fails on
512. Each version 2 entrypoint first requires the layout number 512, so it fails
before the migration.

## What is proved in Lean

[`ByteTotalMigration`](../../proofs/ByteTotalMigration.lean) elaborates the three
compiled sources and runs their entrypoints in the source evaluator on two raw
slot values. It has no hypotheses beyond those written in each statement.

| Theorem | Statement |
| --- | --- |
| `migration_preserves_total` | If version 1's `total` returns a value, the migration succeeds and version 2's `total` returns the same value |
| `migration_requires_prior` | If the migration succeeds on any slots, version 1's `total` succeeds on them with the value that version 2 returns afterwards |
| `versions_disjoint` | On any slots, at least one version's `total` fails |
| `migration_runs_once` | If version 2's `total` succeeds on some slots, the migration fails on them |
| `migration_injective` | Two different version 1 states never migrate to the same slots |

These theorems cover the source evaluator. They do not cover the emitted circuits,
the Rust host, the proof system or the ledger.

## What the host refuses

[`LayoutMigration`](../../runtime/src/proof/layout_migration.rs) holds the three
authenticated bundle sets and one deployment. It derives a stage from the
finalized state: the operation map, the authority, the counter and every cell.
Each cell must decode under its declared type and each sealed cell must hold its
constructor value. Data that fits neither version gives `LayoutMismatch` and no
state token. A bundle for another layout is refused the same way, and the
caller keeps its token.

| Attempt | Host | In-memory ledger, bypassing the host |
| --- | --- | --- |
| Migration before the upgrade | `LayoutMismatch` | No such verifier |
| Version 1 call after the upgrade | `LayoutMismatch` | `InvalidProof` for `total`, no verifier for `store` |
| Version 2 call before the migration | `LayoutMismatch` | Call preparation fails, so there is no proof to send |
| Second migration | `LayoutMismatch` | Call preparation fails, so there is no proof to send |
| Second proof made before the first migration settled | Not applicable | Transcript mismatch |
| Two versions that one state could fit | `LayoutMismatch` at setup | Not applicable |

The [Rust tests](../../runtime/src/proof/layout_migration/tests.rs) cover these with
real proofs on an in-memory ledger. One test stops after the upgrade. A fresh
`LayoutMigration` with only the owner's public key then finishes the migration
from the journal.

## When someone else changes the contract

`store`, `migrate` and `increase` are open to any caller. Another caller's
transaction can land before the owner's next one, or while the owner's one is in
flight. Then no attempt of the owner's host predicts the finalized state, and
`admit` refuses it. `LayoutMigration::observe` reads the finalized state instead.

- The state comes only from the chain adapter's finalized snapshot. The caller
  cannot supply it. The local `Node` adapter replays the finalized blocks and
  compares the resulting ledger root with the one the chain reports.
- The host classifies the state as before: operation map, authority, counter,
  balance and every decoded cell at the address of the pinned deployment.
- The host passes the last attempt that it journaled for this contract and did not
  cancel. That attempt must be settled. `observe` returns the state together with
  an `AttemptOutcome` that says how it settled.
- `UnresolvedAttempt` means that the attempt can still land, or that it landed as
  predicted and needs its private commit. Finish it and use `admit`.
- `StaleState` means that this host already admitted a later block. `admit`
  applies the same rule.

| Outcome | What became of the attempt | May the host repeat its effect? |
| --- | --- | --- |
| `Accepted` | It finalized as predicted, and its private commit succeeded or lost to another writer | No, it is done |
| `Included` | It finalized, but the host cannot accept it | Only if the state shows that the effect is missing. A changed total alone does not show that |
| `Absent` | Its time to live passed and no finalized transaction contains it | Only if the stage and the cells show that nobody else caused it |

`Absent` says that this transaction had no effect and never will. It does not say
that the effect is missing. A copy of the owner's signed update may have applied it
while the owner's own transaction was never included. The host must read the stage
and the cells before it repeats anything.

`Included` covers four cases:

- Another transaction changed the contract before the attempt landed.
- The attempt landed exactly as predicted, and a later transaction in the same
  block changed the contract. The node reads the state at the end of the block, so
  it cannot tell this case from the first one.
- The attempt's update failed. The owner's signature covers the update and not the
  transaction around it, so anyone can send a copy. If the copy lands first, the
  owner's transaction still finalizes, but its counter is stale. The stage then
  shows that the update took effect through the copy.
- The attempt's intent landed inside another transaction. Anyone can merge two sealed
  transactions. The merged one has other bytes and another hash, but the owner's
  intent is unchanged in it.

The `Node` adapter finds the last case by looking for the attempt's contract intent
in every finalized transaction since the attempt was prepared. The result does not
depend on the time to live. The ledger itself forgets an intent after that time.

`observe` submits nothing and does not change the journal. An `Included` attempt
stays `Submitted` in the journal for good. The host cannot commit it, and the
ledger never applies the same intent twice.

**What the state means for the owner.** An observed state is the contract's
current data. It is not evidence that the owner wrote or approved that data. Any
value that a permitted call wrote counts as much as the owner's own. The owner's
signature covers the verifier change and the counter. It does not cover the data,
so an upgrade or retirement applies to whatever the cells hold when it lands. The
owner should read `cells` before signing and again after each observation. A
contract whose owner must approve data changes needs that check in its
entrypoints.

The Rust tests cover these cases with real proofs on the in-memory ledger:

| What happened | Result |
| --- | --- |
| Version 1 `store(10, 2)` lands while the upgrade is in flight | `Included`. The host observes the upgraded contract with 10, 2 and migrates it to 522 |
| A copy of the signed upgrade lands first, in an earlier block or in the same one | `Included`, before and after the time to live. The contract is upgraded |
| A copy of the signed upgrade lands and the owner's own never does | `Absent` after the time to live, although the contract is upgraded |
| The upgrade never lands | Refused until its time to live has passed, then `Absent`. The host can propose again |
| A stranger's `migrate` lands first | `Absent` after the time to live. The host observes 300, 512 and retires the contract |
| The owner's `increase(50)` lands inside a merged transaction | `Included` with 350, before and after the time to live |
| The owner's `increase(50)` and a stranger's `increase(7)` land in one block | `Included` with 357, before and after the time to live |
| A stranger's `increase` lands before or during retirement | The locked contract keeps the stranger's value |
| An older finalized state | `UnresolvedAttempt` or `StaleState` |
| Another contract, another chain or data that fits no version | `BindingMismatch` or `LayoutMismatch` |

## The finalized run

The [retained run](sdk-layout-migration.json) used a new local development ledger
on macOS on 23 December 2026. It has two contracts. The nine transactions of the
first one share one address.

| Block | Action | Slots | Counter |
| ---: | --- | --- | ---: |
| 5 | Deploy version 1 | 0, 0 | 0 |
| 8 | `store(44, 1)` | 44, 1 | 0 |
| 12 | Version 1 `total` returns 300 | 44, 1 | 0 |
| 16 | Signed upgrade | 44, 1 | 1 |
| 20 | `migrate` | 300, 512 | 1 |
| 24 | Version 2 `total` returns 300 | 300, 512 | 1 |
| 28 | `increase(50)` | 350, 512 | 1 |
| 32 | Remove `migrate` and lock | 350, 512 | 2 |
| 35 | `increase(5)` through the ordinary call path | 355, 512 | 2 |

The process that broadcast the upgrade exited before it handled the
acknowledgement. A second process read the journal, observed the finalized
upgrade without submitting it again and performed the migration. It never had the
owner's private key. Before its private commit, `observe` refused the upgrade
with `UnresolvedAttempt`.

After the migration the first host treated the second one as a stranger. Its last
attempt was the upgrade. It read the migrated contract with `observe` and made the
call in block 24 from that state.

### The competing wallet

On the second contract, which already held `store(44, 1)`, a second funded
development wallet raced the owner's upgrade, `migrate` and `increase`. Both wallets
ran in one test process. The code for the second wallet uses only the owner's sealed
transactions and the finalized state, not the owner's key.

| Block | What landed | Owner's attempt | Slots |
| ---: | --- | --- | --- |
| 47 | The stranger's copy of the signed upgrade, then the owner's own upgrade, which failed in part | `Included` | 44, 1 |
| 51 | The stranger's `migrate`. The node never included the owner's | `UnresolvedAttempt`, then `Absent` after two minutes | 300, 512 |
| 71 | The owner's `increase(50)` inside a transaction that the stranger merged and sent | `Included` at once and again after two minutes | 350, 512 |
| 93 | The owner's retirement | Accepted as predicted | 350, 512 |

The owner continued from each observed state and finished the migration. The test
gave the stranger the owner's transactions directly and sent the stranger's first.
It does not show how often a real competitor would win.

Part of this table rests on the test alone. The record does not hold the slot values
for blocks 47, 51 and 71. It lists the node's events and the owner's outcomes as the
test reported them. It does not keep the extrinsic of the stranger's `migrate`, only
its hashes and position. The contract state itself is kept only for the retirement in
block 93.

The run does not cover the following cases. They are shown only on the in-memory
ledger: a version 1 call that lands during the upgrade, and two calls of different
callers in one block.

The refused proofs in the record were checked against the finalized ledger state
on the host. No invalid transaction was sent to the node.

The [replay](../../scripts/proofs/replay-layout-migration.py) checks the receipts
against the chain before it removes its node. The
[WASM reader](../../scripts/zkir/check-layout-migration.mjs) decodes all nine states,
both maintenance updates and the migration call with Midnight's own package. For the
second contract it checks that both upgrades carry the same signed update in
different intents, and that the merged transaction contains the owner's intent.
The outcomes in the record come from the test and cannot be checked offline.

## Check the record

```sh
python3 -B scripts/proofs/replay-layout-migration.py --check
python3 -B tests/test_layout_migration.py
npm ci --prefix scripts/zkir --ignore-scripts
node scripts/zkir/check-layout-migration.mjs docs/development/sdk-layout-migration.json
lake env lean proofs/ByteTotalMigration.lean
```

## Reproduce

Use the prerequisites from the [verifier upgrade](staged-verifier-upgrade.md#reproduce-on-a-fresh-development-ledger),
with the K7 and K9 parameters instead of K6. The builder pins the five
bundles of the example and three with a checkpoint, which only the unit tests use.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/layout-migration.XXXXXX")
bash scripts/proofs/build-layout-migration-bundles.sh "$work/bundles"
python3 -B scripts/proofs/replay-layout-migration.py --unit "$work/bundles"
python3 -B scripts/proofs/replay-layout-migration.py --live "$work/bundles" > "$work/report.json"
node scripts/zkir/check-layout-migration.mjs "$work/report.json"
```

## Limits

- All root declarations must be scalar cells. Maps, sets, lists, counters and
  Merkle trees are refused.
- Both versions need the same number of cells, because an entrypoint writes
  existing slots and cannot add or remove one.
- A migration can read and rewrite a slot only if both types share a storage
  encoding. `UInt`, `Bool` and `Native` share one. `Bytes n` does not.
- Version 2 needs a sealed cell whose value version 1 cannot hold in that slot. Its
  constructor takes no arguments.
- No version may have an entrypoint with a checkpoint, also not a guarded one. The
  ledger can apply the part before a checkpoint and drop the rest. If another call
  has also changed the contract, the node adapter cannot match that partial result,
  and `observe` would never return a state. `LayoutMigration::new` refuses
  such a bundle with `UnsupportedActivity`.
- The ledger enforces none of these layout rules. Another host can ignore the
  stage check. Only the range and layout checks in the entrypoints stop it then.
- Anyone may call `migrate` once it is installed. It takes no inputs, so another
  caller cannot change the result. A migration with inputs would need its own
  access check.
- The contract is unusable between the upgrade and the migration. The owner cannot
  return to version 1 through this interface.
- An attempt that can no longer succeed but never landed blocks `observe` until its
  time to live passes. This happens when a stranger's `migrate` lands while the
  owner's own `migrate` is in flight. Most calls in the tests and the run use 30
  minutes. The two competing calls of the owner in the run use two minutes.
- `observe` trusts the host to pass its latest journaled attempt. The journal has no
  index by contract, so the host must keep that attempt's ID. With an older
  attempt, `observe` cannot see an unfinished later one.
- `observe` reads the state first and the attempt second. Both answers must come from
  one chain view. An adapter that spreads requests over several nodes could pair a
  new state with an old transaction history. The `ChainAdapter` contract forbids
  that, and nothing in the host detects it. The `Node` adapter has one endpoint, but
  it does not notice when that endpoint answers from an older finalized block than
  the one in its last snapshot. This can happen behind a load balancer.
- The `Node` adapter searches a limited number of blocks after the attempt was
  prepared. An older attempt without a private commit gives `Service` and no token.
- Only `observe` recognizes an attempt that landed inside a merged transaction. The
  ordinary single and paired calls see it as pending, also after it expires. They
  never commit its private state.
- `StaleState` compares with blocks that the same `LayoutMigration` value admitted.
  A new process starts without that height. It then relies on the latest attempt,
  which must be settled in the snapshot.
- A node that withholds newer finalized blocks can delay this host. A call built on
  the older state must then fail when the ledger checks it.
- `migrate` settles through `SubmissionAttempt` and `admit`. The ordinary
  `start_call_client` refuses it, because the call leaves version 2 data that its
  own target cannot describe. Version 1 and version 2 calls are not affected.
- The owner is one key and must stay the same until retirement. The interface is
  Rust only. Node, browser and mobile hosts do not have it.
- The run is development evidence on one local macOS host. It is not public
  network evidence, and nobody outside the project has reviewed it.
