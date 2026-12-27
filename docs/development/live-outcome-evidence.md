# Live evidence for attempt outcomes

A sealed attempt can end in several ways besides a normal receipt. The [native client](native-client.md#host-boundaries-and-recovery) describes them. This page says which of them were seen on a live ledger and which are covered by offline tests only.

The runs used the production source of commit `3b1ee404` and disposable local development ledgers. They were a check before merging. They are not retained reports, and no release claim rests on them.

## Outcomes and where they were seen

| Outcome | Seen on a live ledger | Not seen on a live ledger |
| --- | --- | --- |
| `StaleState` | Node client | |
| `StateSuperseded` | Node client, with two calls in one block | |
| `Rejected` after the time to live | Node client after a crash before broadcast. Rust adapter over 56 blocks | |
| `IncludedElsewhere` | Rust adapter and relay report, with a merge that another wallet paid for | Any client step, host language or browser |
| Relay report of an expiry | Rust relay report. Still pending 30 seconds past the time to live, expired after that | A browser that reads the reply of a running relay |
| Partial success | Rust adapter, once, in a trial run that was not counted | Any client step or host language |
| `FailedInPart` for a contract call | Never | Covered by offline tests only |

`FailedInPart` has never been seen for a contract call on a live ledger. Offline tests cover it with constructed evidence. The attempt to show it live failed because of the test contract. Both test calls overwrote the same cell, so the state after the second call was the one that it had predicted. The adapter reports a partial success in that case, and that is correct. A contract with a counter would tell the two apart. In the [layout migration run](layout-migration.md#the-competing-wallet), an owner's upgrade transaction failed in part. That is maintenance, and its client reported `Included`, not `FailedInPart`.

The web client was also run under Node, outside a browser. Its transaction was real. The replies for `expired`, `rejected`, `superseded` and `failedInPart` were constructed by the test, and the test set the clock. The client recorded none of them. A `merged` reply was not part of this run. No run has given the web client such a reply from a running relay.

## Repeat the Rust runs

[`replay-live-outcomes.py`](../../scripts/proofs/replay-live-outcomes.py) compiles [`StoredValue.lean`](../../tests/live-outcomes/StoredValue.lean), builds its keys and runs each [test](../../runtime/src/localnet/outcome_live_tests.rs) on its own ledger. It needs the pinned Docker images, the checked parameters, a free port 39944 and a build folder that no other checkout uses.

```sh
source scripts/noctium-dev-env.sh
export CARGO_TARGET_DIR="$PWD/build/experiments/live-outcomes-target"
lake build noctium
cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked \
  --features localnet --bin noctium-bundle
python3 -B scripts/proofs/replay-live-outcomes.py merged expiry long-expiry
```

The tests read the chain through the Rust adapter and through the relay report. They do not drive `observe`, a journal, a host language or a browser.

## Eight points that only a live run can settle

| Point | Result |
| --- | --- |
| 1. A scan reads real blocks and finds nothing | Shown. The scanned blocks held only the entries that the block author adds. A block with an ordinary signed extrinsic is covered by reading the code only. |
| 2. An attempt that was never sent ends as `Rejected`, and nothing lands later | Shown with the Node client. |
| 3. Two calls in one block give `StateSuperseded` | Shown with the Node client. |
| 4. A failed second part gives `FailedInPart` | Not shown. See above. |
| 5. A scan of more than 40 blocks, which the adapter requests in two batches | Shown. The Rust adapter scanned 56 blocks and the attempt ended as `Rejected`. |
| 6. Both start calls accept the state of a real deployment | Shown for `noctium_client_start` with a call (Rust, C++, Android) and for `noctium_client_contract_witness_start` (Node). |
| 7. The relay's replies reach the web client | Partly shown. The replies were constructed, and the web client ran under Node. |
| 8. A layout migration with a competing wallet still passes | Shown, in 511 seconds. |

## A merged transaction must pay for its own size

The node refuses a merge when nobody pays for the added intent. In a diagnostic run, the attempt's own payment did not cover it. The node answered with code 1010 and `Custom error: 138`, and its log said `BalanceCheckOverspend`. The merge landed when the other caller paid for it. The refused merge did not affect the attempt.

An offline fee check must use the live chain's parameters, not the pinned defaults. The development chain has other parameters and lower fees. The ledger's check accepted the unpaid merge with the defaults and refused it with the live state.

## A call can need more gas than it declared

A call declares its gas when it is proved, from the state at that time. If the state grows before the call lands, the call can need more.

Measured offline with the ledger's default cost model. The contract inserts one entry into a map. A call proved on the empty map declared 225 written bytes. After other calls had added one to five entries, it needed 464, 700, 822, 944 and 1,066 bytes, and the ledger's own execution refused it as out of gas. Larger maps were not measured.

Read in the code:

- The margin comes from the gas heuristic in the pinned ledger (`gas_heuristic` in `ledger/src/construct.rs`). It adds 20 percent to time and to the net growth of written bytes. Bytes that are rewritten get no margin. Noctium adds none of its own.
- A guaranteed part that runs out of gas makes the whole transaction invalid, so no block can include it and no fee is taken.
- When the node refuses the transaction, the client keeps the attempt `Uncertain` and gives no reason. The attempt ends as `Rejected` once its time to live has passed. In the browser it ends as `ReportedExpired`.

In an uncounted trial run the node refused such a transaction. The run did not record the node's answer.

A real application can meet this. It happens when other users add to the same map between the proof and the block. Waiting for `Rejected` and then proving a new call on the current state is safe, but it can be slow. Read the state just before you prove, and choose a short time to live. When the client already sees a changed contract, it returns `StaleState` before it asks the wallet.
