# Standard public events

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

Use `emitEvent` with named fields inside a ledger entrypoint. The [example](../../examples/StandardEvents.lean) emits all eleven catalog events in one call and exercises a guarded event inline and through a checked helper.

Checked ledger helper bodies use `Statement.emitEvent kind payload`. The checker enforces the catalog payload width, preserves event order across helper calls, and carries the caller's branch into the event activity guard. Disclosure analysis requires a public guard and a public or explicitly disclosed payload.

```lean
emitEvent(Paused)
when active emitEvent(ShieldedSpend, nullifier := disclose(nullifier))
emitEvent(Unpaused)
```

Write arguments in any order. The compiler checks field names, duplicates, required fields, and exact types, then encodes them in the catalog order. Payload values and the decision to emit are public. Each private input to either needs an explicit `disclose`. Presence and address flags are public data too. Both slots of an address choice and the value of an absent optional are encoded. Put zero in slots you want left empty. [Pinned standard event catalog](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/compiler/midnight-events.ss) · [Disclosure policy](disclosure.md)

| Event | Named fields in wire order |
| --- | --- |
| `ShieldedSpend` | `nullifier` |
| `ShieldedReceive` | `commitment`, `hasCiphertext`, `ciphertext`, `hasContractAddress`, `contractAddress` |
| `ShieldedMint` | `commitment`, `domainSep`, `hasAmount`, `amount` |
| `ShieldedBurn` | `nullifier`, `hasAmount`, `amount` |
| `UnshieldedSpend`, `UnshieldedReceive` | `isUser`, `userKey`, `contractAddress`, `domainSep`, `tokenType`, `amount` |
| `UnshieldedMint` | `domainSep`, `tokenType`, `amount` |
| `UnshieldedBurn` | `isUser`, `userKey`, `contractAddress`, `tokenType`, `amount` |
| `Paused`, `Unpaused` | Empty |
| `Misc` | `name`, `payload` |

Flags have type `Bool`. Amounts are `UInt 128` and use 16 little-endian bytes. `ciphertext` takes `Bytes 512`, `payload` takes `Bytes 256`, and the other byte fields take `Bytes 32`.

Lean emits two Impact groups per event. The first pushes the version, tag and encoded bytes as three cells. The second executes `Log`. The ZKIR statement binds the ordered public groups and their activity. The Rust runtime returns the decoded native logs in `Execution::logs` during local simulation. [Ledger event format](https://github.com/midnightntwrk/midnight-improvement-proposals/blob/main/mips/mip-0002-public-contract-log-emission.md)

## Size limits of the ledger

For each limit, `Log` counts each distinct node hash once, adding 32 bytes for the hash plus the serialized node data. [Ledger source](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/onchain-vm/src/vm.rs#L38-L43) · [Node size](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/storage-core/src/arena.rs#L1911-L1923)

| What is measured | Limit | Above the limit |
| --- | ---: | --- |
| The serialized argument of `Log`: version, tag and payload | 524,288 bytes | `Log` fails with `LogBoundExceeded`, and so does its section |
| The serialized payload alone | 1,024 bytes | If the argument fits and gas suffices, `Log` charges gas but writes no event |

The largest standard payload is `ShieldedReceive` with 578 bytes. The tests below read all eleven events back from the ledger code.

## Events when a part of a transaction fails

The ledger applies the guaranteed section first, then each fallible segment. [Ledger source](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/ledger/src/semantics.rs#L149-L191)

- The guaranteed section fails: the state stays as it was, and there are no events.
- A fallible segment fails: its state changes and its events are dropped. Events of the guaranteed section and of the other segments that succeed stay.

## Focused qualification

On Ledger 10 and ZKIR 4.0.0-rc.2, native key generation reported K13 and 4,123 rows for the eleven-event call. The pinned Compact 0.38.0 toolchain and its 0.23.0 runtime produced the reference values. Noctium's native checker matches all eleven versions, tags, declared widths and SHA-256 digests of the full-width payloads. The fixtures exercise a 128-bit amount with the high bit set, both address branches, and a wide payload with a trailing zero. Lean rejects an undisclosed private event flag, missing or duplicate fields, and a non-Boolean flag. The helper event test checks active and inactive branches, event ordering around the helper call, its disclosed payload, and rejection of a private guard, an undisclosed payload, or a substituted public tape.

The Compact runner executes the same catalog inputs and checks the retained reference consumed by the Rust test. Pass the compiler binary and the Compact Runtime package directory. [Compact source](../../tests/compact/StandardEventCatalog.compact) · [Reference payloads](../../tests/standard-event-catalog-compact.json)

```sh
node tests/compact/standard-event-catalog.mjs "$COMPACTC" "$COMPACT_RUNTIME"
```

The catalog checks reject a 255-byte `Misc` memo and an amount of `2^128` on both runtimes. Native checking accepts separately prepared alternate payloads and rejects each altered event tape against its original call. The finalized receipt records the digests of the Compact runner and source. [Finalized catalog receipt](../../tests/standard-event-catalog-localnet-evidence.json)

## Optional-field and address branches

`EventFlagBranches.emitFlagBranches` exercises six events across all four combinations of two public Bool inputs. The inputs independently control ShieldedReceive ciphertext and contract address presence, ShieldedMint and ShieldedBurn amount presence, and the user-key or contract-address arm for UnshieldedSpend, UnshieldedReceive, and UnshieldedBurn. Every absent optional and unselected address arm carries nonzero bytes or amount data, so the payload checks cover the discarded slots too.

The pinned Compact 0.38.0 runner and runtime 0.23.0 retain 24 ordered event digests. The ZKIR 3.2.1 native test checks the same four cases against the exact emitted Impact plan and ZKIR circuit. It compares version, catalog tag, order, aligned width, and SHA-256 over each full padded event payload. Replacing the false/false case's public flag tape with the true/true tape fails native checking. This is checker-only flag-branch evidence. It does not establish proof generation or ledger acceptance.

The [assertion rollback check](../../tests/event-assertion-rollback-evidence.json) ran in memory. A failed assertion after emission published no event and preserved the state for a retry. The test made no transaction. For a transaction, see [events when a part fails](#events-when-a-part-of-a-transaction-fails).

```sh
node tests/compact/standard-event-flag-branches.mjs "$COMPACTC" "$COMPACT_RUNTIME"
lake exe noctium compile tests/StandardEventFlagBranches.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/1061-event-flags
NOCTIUM_EVENT_FLAG_ARTIFACTS="$PWD/build/experiments/1061-event-flags" \
  cargo test --manifest-path runtime/Cargo.toml --locked --test standard_event_flag_branches -- \
  --ignored --exact standard_event_optional_and_address_flags_match_pinned_compact
```

The first catalog used a bytewise public prologue for the 256-byte memo. On 19 November 2026 the transaction pool of the isolated local network, then on Ledger 9.1.0.1, refused its 19,217-byte call with error 111, `TransactionTooLarge`. The [Ledger 10 catalog call](../../tests/standard-event-catalog-localnet-evidence.json) finalized at block 10 with a packed public memo. A committed memo argument qualified at 9,918 bytes and 5,000 rows. The current compiler packs an ordinary public memo into nine fields and one push/readback pair.

The table compares the layouts as measured when the packed input was introduced.

| Memo layout | VM operations for the whole call | Circuit rows | K | Signed transaction bytes |
| --- | ---: | ---: | ---: | ---: |
| Bytewise public input | 538 | 7,966 | 13 | 19,217 |
| Packed committed argument | 26 | 5,000 | 13 | 9,918 |
| Packed public input | 28 | 4,937 | 13 | 10,477 |

The same full-width payload digests passed with each layout. [Public byte inputs](fixed-bytes.md#public-byte-arguments) · [Committed call arguments](committed-returns.md#native-call-arguments) · [Node error codes](https://docs.midnight.network/nodes/error-codes) · [Issue 74](https://github.com/awjreynolds/noctium/issues/74)

The funded Ledger 10 localnet finalized the catalog deployment at block 7 and the proved call at block 10. Both helper calls also finalized on Ledger 10. Replay of the exact accepted transaction checked the ordered version 1 logs and their payload bytes. The active call emitted `Paused`, `ShieldedSpend` with the 32-byte nullifier, and `Unpaused`. The inactive call emitted `Paused` and `Unpaused`. The pinned Compact and fresh Noctium checks reject 31- and 33-byte nullifiers. Fresh `logHelperSpend` output matches the archived ZKIR and Impact plan hashes. [Finalized helper receipts](../../tests/standard-helper-event-localnet-evidence.json)

The current `logHelperSpend` Impact plan differs from the finalized receipt. All five native event tests pass, but the offline comparison stops at the plan digest. `C-EVENT-EMIT` needs fresh localnet evidence (R9b) and delivery checks (R9d-Standard).

The offline comparison reads the committed receipt of the helper run, a fixture that the same program copied from that receipt, and freshly compiled `logHelperSpend` artifacts. It checks the source, Impact plan and ZKIR digests against the receipt, then compares the transaction ID, block hash, height, event tag, order, width and full payload digest of the copy with the receipt. Six altered copies are refused: a changed nullifier byte, a wrong transaction ID, a wrong block hash, a wrong height, reordered logs and another compiler digest. It reads no node and no indexer, so it is no evidence of a delivery.

```sh
LEAN_PATH="$PWD/.lake/build/lib/lean" .lake/build/bin/noctium compile \
  examples/StandardEvents.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/standard-helper-replay
python3 scripts/check-standard-helper-event-delivery.py \
  --artifacts build/experiments/standard-helper-replay
node tests/compact/standard-helper-events.mjs "$COMPACTC" "$COMPACT_RUNTIME"
```

After a new helper run, add `--record` to copy the receipt into the fixture.

[Copied fixture](../../tests/standard-helper-event-delivery.json) · [Offline comparison](../../scripts/check-standard-helper-event-delivery.py) · [Compact helper oracle](../../tests/compact/standard-helper-events.mjs)

The [pinned development indexer](../../midnight-releases.json) delivered all five helper events on Ledger 10. The check deploys `logHelperSpend` on a disposable loopback chain and finalizes both calls. The active call must deliver `Paused`, `ShieldedSpend` and `Unpaused`, the inactive call `Paused` and `Unpaused`. The consumer filters by the exact contract address, transaction hash and block height, then checks the returned block hash against node RPC. It compares each raw record, ordered type, version and nullifier with the fresh native receipt and the pinned Compact helper reference. A wrong address, transaction or block filter must return no events. Changed typed and raw nullifier bytes, and a mismatched receipt block, must fail the check.

The [live receipt driver](../compatibility/native-220.md#repeat-a-live-run) starts the node and the indexer, repeats the funded test and runs this consumer before it writes the evidence:

```sh
python3 -B scripts/replay-live-receipts.py standard-helper-event-indexer-evidence \
  --cache PARAMETERS
```

The committed [indexer record](../../tests/standard-helper-event-indexer-evidence.json) comes from a separate Ledger 10 run. It retains the five raw records, exact receipt identifiers, source hash, bundle artifact digests, and the pinned indexer image. The funded test `localnet::tests::standard_event_helper_finalizes_logs` produced the receipt from three verified `StandardEvents.Token` bundles. Its helper circuit and Impact plan hashes equal those in the helper receipt.

The authenticated catalog bundle deployed on Ledger 10. Its call left the contract state unchanged. All eleven logs matched the pinned Compact reference in order, version, tag, aligned width, and full-width payload digest. The receipt records the bundle, source, profile, and tested optional and address flags. Other flag combinations have no ledger run. [Finalized catalog receipt](../../tests/standard-event-catalog-localnet-evidence.json)

```sh
lake build noctium
.lake/build/bin/noctium compile examples/StandardEvents.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/standard-events
NOCTIUM_EVENT_ARTIFACTS="$PWD/build/experiments/standard-events" \
  cargo test --manifest-path runtime/Cargo.toml --locked --test standard_events \
  standard_events_bind_payload_order_and_activity -- --ignored
```

Generate keys, assemble the authenticated bundle and submit with the Rust client for localnet qualification. [Bundle workflow](portable-artifacts.md#build-and-use) · [Native client](native-client.md)

The [live receipt driver](../compatibility/native-220.md#repeat-a-live-run) builds the bundles, starts a disposable node and repeats the funded runs:

```sh
python3 -B scripts/replay-live-receipts.py standard-event-catalog-localnet-evidence \
  standard-helper-event-localnet-evidence standard-event-flag-branches-localnet-evidence \
  --cache PARAMETERS
```


The same variable-flag entrypoint finalized all four input pairs on the isolated Ledger 10 chain. Deployment finalized at block 14, followed by calls at 17, 20, 23 and 26. The twelve optional-event logs and twelve address-choice logs matched Compact in order and full padded payload digest. The bundle records all source, key, ledger parameter and toolchain hashes. [Finalized flag-branch receipts](../../tests/standard-event-flag-branches-localnet-evidence.json)
