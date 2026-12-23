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

## The finalized run

The [retained run](sdk-layout-migration.json) used a new local development ledger
on macOS on 23 December 2026. All nine transactions share one address.

| Block | Action | Slots | Counter |
| ---: | --- | --- | ---: |
| 5 | Deploy version 1 | 0, 0 | 0 |
| 8 | `store(44, 1)` | 44, 1 | 0 |
| 11 | Version 1 `total` returns 300 | 44, 1 | 0 |
| 14 | Signed upgrade | 44, 1 | 1 |
| 17 | `migrate` | 300, 512 | 1 |
| 20 | Version 2 `total` returns 300 | 300, 512 | 1 |
| 23 | `increase(50)` | 350, 512 | 1 |
| 26 | Remove `migrate` and lock | 350, 512 | 2 |
| 29 | `increase(5)` through the ordinary call path | 355, 512 | 2 |

The process that broadcast the upgrade exited before it handled the
acknowledgement. A second process read the journal, observed the finalized
upgrade without submitting it again and performed the migration. It never had the
owner's private key. The refused proofs in the record were checked against the
finalized ledger state on the host. No invalid transaction was sent to the node.

The [replay](../../scripts/proofs/replay-layout-migration.py) checks the receipts
against the chain before it removes its node. The
[WASM reader](../../scripts/zkir/check-layout-migration.mjs) decodes all nine states,
both maintenance updates and the migration call with Midnight's own package.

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
with the K7 and K9 parameters instead of K6. The builder pins all five bundles.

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
- The ledger enforces none of these layout rules. Another host can ignore the
  stage check. Only the range and layout checks in the entrypoints stop it then.
- Anyone may call `migrate` once it is installed. It takes no inputs, so another
  caller cannot change the result. A migration with inputs would need its own
  access check. But the owner's host has no attempt of its own to admit if someone
  else's `migrate` or a later version 2 call lands first. That host can then
  neither continue nor retire the contract, and the authority stays unlocked.
- The contract is unusable between the upgrade and the migration. The owner cannot
  return to version 1 through this interface.
- A call that lands after the upgrade transaction is prepared and before it
  finalizes changes the state that the host predicted. The ledger still applies the
  upgrade, but the host refuses the receipt. It also refuses to propose the upgrade
  again. No other route gives it a state token, so this host can never migrate or
  retire that contract. A call that lands after signing but before preparation is
  harmless.
- Admitting an older committed attempt again gives a token for that block's stage.
  A call built on it passes the host's stage check. State preparation or the
  ledger must refuse it.
- The owner is one key and must stay the same until retirement. The interface is
  Rust only. Node, browser and mobile hosts do not have it.
- The run is development evidence on one local macOS host. It is not public
  network evidence, and nobody outside the project has reviewed it.
