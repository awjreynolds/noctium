# Moving stored state to a new layout

Ledger maintenance changes a contract's verifiers and its authority. It never
changes contract data. The ledger also does not record which layout the data
follows. A contract that needs a new layout therefore needs two finalized
transactions after its last old call.

1. The owner signs one maintenance update. It removes every version 1 verifier
   and installs a one-time migration entrypoint with the version 2 verifiers.
   The ledger applies the whole update or none of it.
2. A call to the migration entrypoint reads the old cells and writes the new
   ones under a proof.

Between the two, version 1 has no verifiers and version 2 refuses to run.

## Declare a migration

`noctium_migration` is the only way to write the step between two versions.

```lean
noctium_migration ByteTotal where
  prior low : UInt 8
  prior high : UInt 8

  next sum : UInt 16 := cast(UInt 16, add(low, mul(high, uint(256))))
  next layout : UInt 16 := uint(512)
end
```

The `prior` lines name the cells that the contract stores now. The `next` lines
name the cells of the new version and the value that each one gets. The order of
the lines is the order of the slots. The step reads every prior cell with its own
type, computes every new value and then writes every slot. A value can therefore
use any prior cell, also one whose slot changes. A cell that stays as it is still
needs its line, for example `next label : Bytes 32 := label`.

The compiler makes one entrypoint from it, `migrate`, in a contract of the same
name. It takes no arguments and no witnesses. A value that does not fit its new
cell needs a `cast`, as in any other write.

The compiler refuses:

- a different number of `prior` and `next` lines, because an entrypoint cannot add
  or remove a slot of the contract's root;
- a cell that is not a single stored value, such as a Map or a Counter;
- the first or last `OpaqueBytes` cell of a contract, because the root then has
  another length;
- a migration that could run on its own result.

The last rule needs one slot that the prior types cannot read in the result. Either
its stored form changes, or it gets a number literal above the maximum of its prior
type. The ledger keeps a form beside each value and refuses a read with another one:
`UInt 8` and `Bool` take one byte, `UInt 9` to `UInt 16` take two, `Native` is a field
element and `Bytes 32` takes 32 bytes.

[`run_twice_fails`](../../Noctium/Verification/Migration.lean) proves for every
migration that the compiler accepts: if it succeeds on some slots, it fails on the
slots that it leaves behind. The statement is about the source meaning in
[`Migration.run`](../../Noctium/Migration.lean), not about the circuit or the
ledger. It says nothing about slots that version 2 has written since.

A changed form stays, because version 2 only writes its own form. A large number in an
unsealed cell does not: version 2 can write a small one, and then the migration can run
again. The compiler sees only the migration and cannot check this. The host does.
`LayoutMigration::new` requires a slot whose form changes, or one that version 2 seals
to a value that version 1 cannot hold.

## The examples

[`ByteTotal`](../../tests/layout-migration) stores one total.

| Source | Slot 0 | Slot 1 | Entrypoints |
| --- | --- | --- | --- |
| [Version 1](../../tests/layout-migration/prior/ByteTotal.lean) | `low : UInt 8` | `high : UInt 8` | `store`, `total` |
| [Migration](../../tests/layout-migration/migration/ByteTotal.lean) | reads `low`, writes `sum` | reads `high`, writes 512 | `migrate` |
| [Version 2](../../tests/layout-migration/next/ByteTotal.lean) | `sum : UInt 16` | `sealed layout : UInt 16`, fixed at 512 | `increase`, `total` |

Both slots grow from one byte to two, so no state fits both versions and a second
migration cannot read its cells. Each version 2 entrypoint also requires the layout
number 512.

`Badge` changes other kinds of cells:
[`UInt 8` to `UInt 16`, `Bool` to `UInt 8`, `Native` to `Bytes 32` and `UInt 16` to `UInt 8`](../../tests/layout-migration/kinds-migration/Badge.lean).
A `Bytes 32`, an `OpaqueBytes` and an `OpaqueString` cell keep their values. The step
to `UInt 8` fails on a value above 255.

A [third migration](../../tests/layout-migration/literal-migration/ByteTotal.lean)
changes no stored form and marks its result only with 512 in place of a `UInt 9`. Its
test runs the circuit on the in-memory ledger. A second run fails on the 512 and
succeeds after a 7 in the same cell.

A contract with more than 15 cells keeps them in segments of 15 inside its root.
[`Wide`](../../tests/layout-migration/wide-migration/Wide.lean) has 17 cells. Its test
upgrades and migrates it on the in-memory ledger and refuses a root whose segments were
cut at another place.

## What is proved in Lean

[`ByteTotalMigration`](../../proofs/ByteTotalMigration.lean) elaborates the three
compiled sources and runs them in the source evaluator on two raw slots. A raw slot
is a number and the width that the ledger keeps beside it. The theorems have no
hypotheses beyond those written in each statement.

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

`LayoutMigration::new` compares the migration's plan with both versions. The `prior`
cells must be those of version 1 and the `next` cells those of version 2, by order,
name and type. A plan that does not come from a `noctium_migration` gives
`BindingMismatch`. The host also refuses to deploy a migration as a contract.

If the migration writes a value to a sealed cell that depends on no prior cell,
`LayoutMigration::new` compares it with the value that version 2 seals. A difference
gives `LayoutMismatch`, because no state could then be migrated.

`propose_upgrade` runs the migration on the current cells before it returns something
to sign. It uses the same call preparation as a real call but makes no proof. If the
step fails, or version 2 refuses the result, the owner gets `LayoutMismatch` and version 1
stays installed. An example is `cast(UInt 8, level)` for a stored 256.

| Attempt | Host | In-memory ledger, bypassing the host |
| --- | --- | --- |
| Migration before the upgrade | `LayoutMismatch` | `VerifierKeyNotPresent` |
| Version 1 call after the upgrade | `LayoutMismatch` | `InvalidProof` for `total`, `VerifierKeyNotPresent` for `store` |
| Version 2 call before the migration | `LayoutMismatch` | `InvalidPrivateInput` while preparing `total`, so there is no proof to send |
| Second migration | `LayoutMismatch` | `InvalidPrivateInput` while preparing it, so there is no proof to send |
| Second proof made before the first migration settled | Not applicable | `Transcript` |
| Two versions that one state could fit | `LayoutMismatch` at setup | Not applicable |
| Upgrade while the migration fails on the cells | `LayoutMismatch`, nothing to sign | The ledger accepts it, and preparing `migrate` then gives `InvalidPrivateInput` |
| Signed upgrade with two new keys exchanged | Not applicable | `InvalidCommitteeSignature` |

The tests compare every reason in this table by name. `InvalidPrivateInput` is the
name for any call that cannot be prepared. It does not say which read or requirement
failed.

The host gives `BindingMismatch` in all of the following cases, and the tests compare that
name. It does not tell the cases apart. Each test differs in one point from a request that
the host accepts:

- a state token of another contract with the same owner and versions, in `cells`,
  `prepare_call` and both proposals;
- a second upgrade proposal after the upgrade;
- a retirement proposal before the migration;
- an upgrade signed with another key than the owner's;
- `admit` before the host knows the deployment;
- `admit` with a receipt that holds another contract state;
- `admit` for an upgrade that the journal names as a `migrate` call.

The receipt of a partly failed update must belong to it. Another transaction, intent or
contract address gives `Receipt`, a block height before the submission `StaleReceipt`, and
another chain `Network`. The tests compare these names too.

The [Rust tests](../../runtime/src/proof/layout_migration/tests.rs) cover these with
real proofs on an in-memory ledger. One test stops after the upgrade. A fresh
`LayoutMigration` with only the owner's public key then finishes the migration
from the journal.

## What a stranger can do

A stranger can send the owner's signed upgrade again, in a transaction of their own. A
stranger can also run the migration once the upgrade is in place. Neither changes the
outcome.

**The signed upgrade.** The owner's signature covers the contract address, every key that
the update removes or installs, and the authority's counter. A stranger can therefore only
send the same change. The change raises the counter, so it applies once. In
[`an_upgrade_that_fails_after_a_copy_of_it_does_not_strand_the_owner`](../../runtime/src/proof/layout_migration/tests/observe.rs)
the contract state after the stranger's copy equals, byte for byte, the state after the
owner's own upgrade. The same test exchanges two of the new keys, and the ledger refuses
that copy with `InvalidCommitteeSignature`.

**The migration.** `migrate` takes no arguments and no witnesses. Its result depends only
on the stored cells, so its caller has nothing to choose. In
[`a_strangers_migration_leaves_the_owner_able_to_retire_the_contract`](../../runtime/src/proof/layout_migration/tests/observe.rs)
both callers prove the migration of the same cells. The contract state after the
stranger's call equals, byte for byte, the state after the owner's own call.

Both comparisons use real proofs on the in-memory ledger. A stranger still decides when
these transactions land, and may call `store` before the upgrade and `increase` after the
migration, as anyone may. A `store` before the upgrade changes which cells are migrated.
[Limits](#limits) describes the case where that makes the migration impossible.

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

**This run is an earlier trial.** It ran on a local Ledger 10 node before the code was
merged, and it says nothing about the merged code. It names no compiler digest and holds
no bundle manifests, so the checks below refuse it. A new run is still to come and will
replace this record.

The [record](sdk-layout-migration.json) comes from a new development ledger on macOS on
25 December 2026. Its `code` and `trial` fields were added after the run, from the commit
that was checked out. The replay now writes them itself and refuses a checkout with
uncommitted files. The run has two contracts. The nine transactions of the first one
share one address. The migration changes both slots from one stored byte to two.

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
owner's private key. Before its private commit, `observe` refused the upgrade
with `UnresolvedAttempt`.

After the migration the first host treated the second one as a stranger. Its last
attempt was the upgrade. It read the migrated contract with `observe` and made the
call in block 20 from that state.

### The competing wallet

On the second contract, which already held `store(44, 1)`, a second funded
development wallet raced the owner's upgrade, `migrate` and `increase`. Both wallets
ran in one test process. The code for the second wallet uses only the owner's sealed
transactions and the finalized state, not the owner's key.

| Block | What landed | Owner's attempt | Slots |
| ---: | --- | --- | --- |
| 39 | The stranger's copy of the signed upgrade, then the owner's own upgrade, which failed in part | `Included` | 44, 1 |
| 43 | The stranger's `migrate`. The node never included the owner's | `UnresolvedAttempt`, then `Absent` after two minutes | 300, 512 |
| 63 | The owner's `increase(50)` inside a transaction that the stranger merged and sent | `Included` at once and again after two minutes | 350, 512 |
| 84 | The owner's retirement | Accepted as predicted | 350, 512 |

The owner continued from each observed state and finished the migration. The test
gave the stranger the owner's transactions directly and sent the stranger's first.
It does not show how often a real competitor would win.

Part of this table rests on the test alone. The record does not hold the slot values
for blocks 39, 43 and 63. It lists the node's events and the owner's outcomes as the
test reported them. It does not keep the extrinsic of the stranger's `migrate`, only
its hashes and position. The contract state itself is kept only for the retirement in
block 84.

The run does not cover the following cases. They are shown only on the in-memory
ledger: a version 1 call that lands during the upgrade, and two calls of different
callers in one block.

### How each refusal was checked

| Refusal in the run | Reason | How it was checked |
| --- | --- | --- |
| Migration before the upgrade, second migration, version 1 call after the migration, either version's `total` between upgrade and migration | `LayoutMismatch` | By name, from the host |
| Observation before the private commit, and of the owner's `migrate` before it expired | `UnresolvedAttempt` | By name, from the host |
| Late version 1 proofs of `total` and `store` | `InvalidProof`, `VerifierKeyNotPresent` | By name, from the ledger library |
| Second `migrate` proof after the first one settled | `Transcript` | By name, from the ledger library |
| The owner's upgrade after the stranger's copy | None recorded | The node reports only `TxPartialSuccess` |
| The owner's `migrate` after the stranger's | None recorded | The transaction appears in no finalized block |

The ledger library checked the refused proofs on the host against the finalized state.
The run sent none of them to the node.

The [replay](../../scripts/proofs/replay-layout-migration.py) checks the receipts
against the chain before it removes its node. The
[WASM reader](../../scripts/zkir/check-layout-migration.mjs) decodes all nine states,
both maintenance updates and the migration call with Midnight's own package. For the
second contract it checks that both upgrades carry the same signed update in
different intents, and that the merged transaction contains the owner's intent.
The outcomes in the record come from the test and cannot be checked offline.

A record holds the manifest of each of its five bundles. Each manifest must match its
pin, and all five must name the compiler digest that the record names. A live run stops
before it starts a node if its commit has another compiler digest. The WASM reader
takes the verifier key digests from these manifests and compares them with the keys in
each finalized state.

## Check the record

```sh
python3 -B scripts/proofs/replay-layout-migration.py --check
python3 -B tests/test_layout_migration.py
npm ci --prefix scripts/zkir --ignore-scripts
node scripts/zkir/check-layout-migration.mjs docs/development/sdk-layout-migration.json
lake env lean proofs/ByteTotalMigration.lean
```

## Reproduce

Use the prerequisites from the [verifier upgrade](staged-verifier-upgrade.md#reproduce-on-a-fresh-development-ledger).
The builder pins the five `ByteTotal`
bundles, three `Badge` bundles, three `Wide` bundles, two with a checkpoint, a version 2
that seals another number and the migration that changes no stored form. Only the unit
tests use the last ten.

**The pinned digests belong to the code of the earlier trial.** On the merged code the
bundles have other digests, and the builder stops with `changed ... manifest`. The new run
will renew the pins together with the record.

`--unit` compares the tests that passed with the
[list of runtime tests](../compatibility/runtime-suites.json). It stops with the name of a
test that is missing on either side.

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
- A migration takes no arguments and no witnesses.
- Some slot must tell the versions apart: its stored form changes, or version 2 seals
  it to a value that version 1 cannot hold.
- The host treats all foreign field and curve types as one stored form, and both Jubjub
  types as the form of `Native`. The compiler distinguishes them. If such a change is
  the only difference, `LayoutMigration::new` refuses the versions.
- Version 2 needs a constructor without arguments. The host runs it once to learn the
  sealed values. `constructor() where end` is enough if no cell is sealed.
- An installed version 2 entrypoint can run before the migration on another host. It
  fails if it reads a slot whose stored form changed. If it reads none, give version 2
  a sealed layout number and require it in each entrypoint, as `ByteTotal` does.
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
- A version 1 call can still land between the check in `propose_upgrade` and the
  upgrade, because the signed update names no contract data. If the migration can fail
  on some value, such a call can store that value. The upgrade then removes version 1
  and `migrate` fails. The cells keep their values, but version 2 does not declare their
  forms, and this interface offers no way on. The contract's service is lost. A
  migration that succeeds on every value of its prior types, such as `ByteTotal`, does
  not have this risk.
- The ledger itself lets the same owner put the version 1 verifiers back with another
  signed update, as long as the contract is not locked. A test does this with the Ledger
  10 library in memory and then calls version 1 again. It has not been done on a node,
  and `LayoutMigration` has no function for it.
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
