# Native Rust client

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The Rust SDK prepares, funds, approves, seals and submits native contract deployments, verifier installation updates and calls. The application path uses native Rust libraries throughout. `runtime/examples/native_client.rs` deploys the retained Lean claim and submits its claim call without a Node runtime, Compact compiler, toolkit executable or proof-server subprocess. C and C++ hosts use the [native client ABI](native-client-abi.md), which drives this same Rust transaction state machine through explicit host requests. They can today complete an attempt only on the local development net.

The host-neutral modules are `proof`, `funding` and `client`. The `localnet` feature adds an explicit loopback RPC adapter, development wallet adapter and filesystem journal. The added HTTP, BIP32 and metadata adapters build only with `localnet`. The core exposes no endpoint or seed policy.

## Transaction order

1. Authenticate the retained artifact manifest. Its profile must be the one that the runtime is built for. Supply separately trusted native SRS bytes. `PreparedProof` freezes the exact contract intent and verifies the returned proof with the retained verifier key before attaching ledger V4 proof bytes.
2. Obtain a finalized ledger snapshot through `ChainAdapter`. Check ledger network ID, genesis hash, runtime specification version, transaction version and selected contract profile before funding or approval.
3. Keep the proved contract intent unchanged in native segment 1. `DustFunding` selects native DUST outputs and proves a separate fee intent in segment 2. Merge the two native transactions. Iteration uses actual sealed size, the live ledger fee model and an explicit fee margin and budget. Selection is speculative. Replay accepted chain history before preparing another spend.
4. Use `BoundTransaction::prepare` for deployment and maintenance. For calls, pass `proved.native()` and `proved.origin()` to `prepare_proved_call`, `prepare_unshielded_caller` or `prepare_unshielded_mint`. For independently assembled calls, build `CallOrigin::from_snapshot` from the ledger state used for proof preparation. Rust compares the parameters and every called contract's state before requesting funds. Before approval, the client checks the budget, prices the transaction with signature placeholders and simulates execution. After signing, the client checks signatures, proofs, balance, execution and budget. The bound transaction retains the exact signed bytes, transaction and intent hashes, addresses and predicted states.
5. Bind the prepared host runtime journal to a fresh attempt ID and the frozen transaction. Persist the complete private record before broadcast. Only submit these frozen bytes on retry.
6. Validate canonical finalized ancestry, the exact submitted extrinsic, its event phase and index, and the native transaction hash. Full success requires exactly one `TxApplied`, the expected contract events, and the full predicted contract state at the inclusion block. A checkpointed call follows the prefix receipt checks below.
7. After acceptance, compare and exchange private writes against the journal's original private revision. Store the complete CAS identity and deduplication receipt atomically with private writes. Durably persist the validated terminal receipt before acknowledging the host runtime.

Use the [composed call flow](native-call-claims.md#fund-and-observe-on-localnet) for a Rust intent with multiple proved calls. The same funding and sealing path verifies the full intent, and the node adapter checks every call event and exact state in one finalized block. A composed Rust host manages its own retries. The private journal and C/C++ client admit single-action intents.

`PublicTransactionReference::from_composed_calls` supports read-only correlation for exactly two ordered calls. The caller supplies authenticated address, entrypoint and final-state bytes for each slot. The reference checks both action identities, derives the one-event count for each address, and binds the first state as the primary receipt state and the second as a secondary state. It reuses the canonical transaction envelope checks and `check_receipt` identity, finality-shape and state checks. `NetworkPolicy` binds the selected profile to the current runtime build, while transaction proof blobs remain opaque to this API. The constructor does not verify proofs, sign, submit or commit private state. The offline test uses public transaction and block-end state bytes from [the independent composition receipt](independent-composition-receipt.json). It pins the derived transaction ID and intent ID plus the caller and callee state digests. The report supplies inclusion height, block hash, extrinsic hash and index as trusted inputs. The test does not establish RPC receipt truth. The historical capture trusts the development RPC, and independent proof acceptance remains a separate assumption.

The development claim has no NIGHT offers or unshielded source accounts. Its signing adapter approves the complete transaction and creates native binding seals. The DUST spend proof authorizes fees using the host-held DUST key. This qualification does not cover a general unshielded-account signing wallet, shielded wallet or registration flow.

The legacy native DUST system precompile uses the pinned ledger's `midnight-zkir` 2.2.0 dependency. That system dependency is separate from the selected Lean contract target. Both DUST and contract proofs are real native proofs.

## Host boundaries and recovery

`ChainAdapter`, `FundingAdapter`, `SigningAdapter` and `JournalStore` are explicit host capabilities. The core reads no environment variables, files, credentials or endpoints. The host owns transport deadlines, entropy, wallet state, signing approval, trusted manifests and parameters.

`JournalStore::load` must return the current authoritative full record and its storage revision. Importing caller-supplied recovery bytes does not satisfy this contract. A record's self-hash authenticates neither its phase nor acceptance. `persist` uses versioned compare and exchange and acknowledges the exact full-record digest, including progress and CAS receipt. An identical first write after a lost acknowledgement returns revision 1. The transition to Submitted requires the current revision, even for identical bytes. `is_absent` tells a missing record from a failed read, so recovery can report `NoRecord`. Two fresh clients sharing revision 1 therefore get one broadcast between them. A client restoring the current Submitted record still has the explicit retry path for the same transaction. Terminal records do not roll back to submitted or uncertain.

Recovery validates native transaction encoding and hashes, the complete journal identity and immutable body. Recovered acceptance and terminal CAS records require a fresh finalized chain observation before private mutation or runtime reconciliation. The runtime's exact attempt, transaction, base revision, target, journal digest, pending operation, capability and request ID are checked before external CAS. A lost CAS acknowledgement reuses the store's atomic receipt. Repeating a committed operation does not apply private writes twice.

Chain acceptance and private CAS success are separate outcomes. A transaction accepted on chain stays accepted when private storage reports a revision conflict. The SDK makes no atomicity claim across those systems.

Before broadcast, cancellation clears active runtime writes and records cancellation. Cancelled and rejected durable records retain private journal material until the host removes them under its retention policy. Cancellation prevents CAS and does not promise durable-record erasure. After broadcast, cancellation reports `CancellationAfterBroadcast` and preserves the journal. A deadline or lost transport acknowledgement records uncertainty and keeps the exact transaction available for reconciliation. A refusal is terminal only for the first broadcast from Prepared. A refused resubmission stays uncertain, also after a crash during the broadcast. Pool stale, banned, replaced or invalid responses after an unknown broadcast do not establish absence of ledger effects. The loopback adapter keeps these outcomes uncertain unless a matching finalized receipt already establishes acceptance. A host adapter may return `Submission::Rejected` only when no node can have taken the bytes, because the client then ends the attempt as `Rejected` and the application may send a replacement. Return `Submission::Uncertain` in every other case, also when a node or its pool refused the transaction. A host adapter may return `Observation::Rejected` only from its own complete scan of the finalized chain. It returns `Observation::ReportedExpired` for what another party reports.

Another caller can merge a sealed transaction into their own. The loopback adapter then finds the intent in a transaction with other bytes, and `observe_once` and `observe_and_commit` return `IncludedElsewhere`. This attempt can never land again, but its call may have failed there. Read the contract state before deciding what to do. The client commits no private write for it.

Two more outcomes end an attempt without a receipt that the client can accept:

- `StateSuperseded`: the transaction is finalized and applied in full, but the contract state at the end of its block is not the predicted one. Another transaction changed the contract after the snapshot that the call was prepared on, up to the end of that block. It can be in an earlier block, or in the same block before or after this one.
- `FailedInPart`: the transaction is finalized, but its fallible part failed. The fee and everything before the checkpoint already took effect, including token movements. The call has no checkpoint receipt, or another transaction changed the contract around the checkpoint. Do not repeat the call blindly, because its first part would take effect twice. `BoundTransaction::has_guaranteed_part` tells whether anything besides the fee took effect.

The client commits no staged private write for either of them. For `StateSuperseded` the call did take effect, but the evidence does not show that its private writes still describe the contract. Keep the journal record, because it holds the staged values. Read the contract state and reconcile those private values in the application. Every other failure to read the chain stays `Uncertain`.

[Live evidence for attempt outcomes](live-outcome-evidence.md) lists which outcomes were seen on a live ledger. `FailedInPart` for a contract call was not. Only offline tests cover it.

After one of these three outcomes, the client refuses to submit the same transaction again, also after a reload. The outcome itself is not in the journal. A recovered client must observe the chain again.

An attempt that never reaches a block ends as `Rejected` when its time to live has passed. The ledger refuses an intent in every block whose time is later than its time to live, and it allows no tolerance. The loopback adapter adds 30 seconds, which is the clock error that the development runtime reports. It reads every finalized block after the attempt's snapshot and stops at the first one that is later than that limit. No later block can hold the attempt, because block times never decrease. It rejects only when it found such a block, and no block that it read holds the transaction or its intent. The attempt stays `Uncertain` when one of these blocks or extrinsics could not be read, when the replay limit ends the scan first, or when the runtime was upgraded before the scan ended. An upgrade after the end of the scan does not matter to an adapter that connected before the upgrade. The adapter accepts only the runtime that its policy names, so a client that restarts after the upgrade cannot connect with the old policy. Its attempt stays `Uncertain`. This version has no way to settle such an attempt. An extrinsic that is not a known ledger call also keeps it `Uncertain` when the ledger reported an outcome for it. A copy of the transaction in a block without a ledger outcome keeps the attempt pending, also after its time to live.

A scan does not follow the parent links from its last block to the finalized head. It relies on the node for the canonical block at each finalized height, and for all extrinsics and events in it. [Use only a node that you control](#loopback-adapter). A scan that reads the head itself requires the finalized hash there, and any other hash leaves the attempt `Uncertain`.

A browser relay reports the same outcomes, but none of its reports is final, because the client cannot check the chain. For an expiry the client returns `ReportedExpired`. For that and for `IncludedElsewhere`, `StateSuperseded` and `FailedInPart` it records nothing and accepts a later exact receipt. It does record a `partial` report permanently, on the relay's word alone. Check a node that you trust before you act on any of them. The [browser guide](web-witness-sdk.md) lists the evidence that each one needs and what the client cannot check.

The native client refuses a call that was proved on a contract state that has changed since. It returns `StaleState` before funding or approval. Any change to the contract counts, including a slot that the call does not read. Load the state again and prove a new call. Rust, C, web and packaged hosts share these checks. A client that starts from a proof session with its own deployment compares the chain with that deployment's initial state, so it also refuses a contract that is not deployed yet. After any change, such a session can never succeed. Start the next call from a current state token instead, with `noctium_client_contract_call_start` or `noctium_client_contract_witness_start` in the C ABI. Maintenance keeps its existing path, where the ledger checks the counter.

A call also carries a gas budget, which follows from the chain's ledger parameters. The proof session takes these parameters from its caller, who reads them from the node or indexer of the chain. If the chain's own snapshot later holds other parameters, `prepare` returns `ChainParametersChanged` before funding or approval. The fee prices are the exception, because the ledger changes them after every block and they do not affect the budget.

One race is left. Another transaction can change the contract between these checks and the block that would hold the call. The ledger then refuses the call if the change alters a value that the call reads, or if the call no longer fits its gas budget. The budget is fixed when the call is proved. An earlier change to the same collection can change what the call costs, and this happens most easily while the collection is small. Two inserts into an empty Set, proved from the same state, are an example. [Issue 903 of midnight-ledger](https://github.com/midnightntwrk/midnight-ledger/issues/903) describes the same cause for two different keys in a Map.

When the node refuses such a call, the client gives no reason. With the loopback adapter the attempt stays `Uncertain`. A host adapter that reports the first broadcast as rejected ends the attempt as `Rejected`. If the pool took the call first and the node dropped it later, the attempt stays `Submitted`. Do not send a replacement at this point. Observe the attempt until it ends as `Rejected` after its time to live, then load the state again and prove a new call. A short time to live shortens this wait. A part after a checkpoint can instead fail inside the block. Then the fee is paid and `observe` returns `FailedInPart` or a partial receipt.

The browser relay cannot prove that a submission was refused. Its `rejected` reply to `chain.submit.v1` leaves the attempt uncertain, also after the first submission. It can report a partly successful checkpointed call with `status: "partial"`, the segment results and the entrypoint.

### Checkpoint prefix receipts

For a single signed call with a guaranteed prefix and a checkpoint in its fallible transcript, the SDK records both native VM predictions at preparation. A finalized `TxPartialSuccess` event binds the transaction hash. The loopback adapter recovers the segment results by replaying the exact extrinsic and checking the inclusion block's native ledger root. It requires the guaranteed segment to succeed, the call's fallible segment to fail, and the contract state after the call and at block end to match the predicted prefix bytes.

`observe_once` returns `ObservedReceipt::Partial` for this terminal outcome. The journal retains the verified receipt and staged writes in `PartiallyAccepted`. Recovery returns the same classification from the authoritative journal. Resubmission and private CAS are disallowed for this phase.

Proof-service cancellation follows the separately documented host stop future in [native-proof-api.md](native-proof-api.md). Native proving and fee construction still have synchronous work between await points. Cancellation does not interrupt arbitrary native CPU work or reverse a submitted transaction.

`localnet::journal::DirectoryJournal` treats its caller-selected directory and current contents as a trusted host capability. Unix directories use mode 0700, files use 0600. New directory creation syncs each directory and its parent before the store acknowledges a record. Atomic no-follow, nonblocking Unix opens and regular-file checks reject symlinks, FIFOs and other special files. An OS lock serializes readers and writers. Updates use a new file with a random name, file sync, rename and directory sync. Each update first removes uncommitted files that a stopped process left behind. Versioned records, monotonic transitions and atomic private-state/CAS receipts survive process restart and lost acknowledgements. Hashes detect corruption and correlate records. They do not defend against a malicious owner editing the trusted directory. Production hosts should supply storage with their own authentication, access control, backup and durability guarantees. Rust-owned private journal buffers receive best-effort zeroization. JSON libraries and native proving dependencies retain additional copies outside a whole-process erasure guarantee.

## Loopback adapter

Connect this adapter only to a node that you control. It trusts the node for complete and correct blocks and events. It cannot tell when the node leaves out an extrinsic or an event, and then a transaction that landed can end as `Rejected`. A loopback address does not show that you control the node, because a tunnel or a proxy can forward it.

`Node::connect` accepts only an explicit loopback endpoint and pinned `NetworkPolicy`. It validates the network and negotiated metadata before opening a wallet seed. HTTP deadlines and response caps are mandatory. Redirects and ambient proxies are disabled.

The tested node is the linux/arm64 image of `midnight-node` 3.0.0-beta.1. It reports genesis `1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf`, ledger network `undeployed`, runtime spec version 3000000 and transaction version 4. The amd64 image of the same release carries another runtime, so its development genesis [is different](https://github.com/midnightntwrk/midnight-node/issues/2661). Default `state_getMetadata` returns V14. The adapter explicitly negotiates V16 with `Metadata_metadata_at_version`, at a pinned finalized block. It pins the negotiated metadata fingerprint and runtime code hash, checks metadata at finalized heads and genesis, and checks runtime code identity at every decoded historical block. Runtime transitions fail closed. It validates the actual call and event types, encodes `send_mn_transaction(midnight_tx: Bytes)` from metadata and uses unsigned Substrate extrinsic V4. Historical genesis bare V5 extrinsics are decoded only when advertised by metadata. These versions refer to the Substrate envelope, not the contract proof profile.

State hydration uses `system_properties.genesis_state`, published genesis extrinsics and finalized block replay through pinned native ledger APIs. System transactions, DUST events, timestamps and post-block cost updates run in order. The native stored ledger root must equal `MidnightRuntimeApi_get_ledger_state_root` at the finalized head. `Midnight.StateKey` is a storage-root key, not serialized full ledger state. There is no root-as-state shortcut.

Receipt scans verify numbered parent links from the matching block through the finalized head, or through the first block that is too late for the attempt, before returning acceptance. Development funding requires the wallet replay cache to match the supplied finalized snapshot, state and block context before accessing the DUST key or consuming randomness. The optional adapter uses bounded blocking HTTP. Async applications should run this adapter on a dedicated host thread.

The adapter trusts the loopback node's genesis, complete historical data, canonical block hashes and finality reports. Local replay and root equality detect mismatches within that boundary. This is not a consensus light client or an independent finality proof. Unsupported historical effects or changed runtime/profile assumptions fail closed. Retained key/circuit correspondence, SRS ceremony provenance and SRS pairing relations retain the external trust scope documented by the proof API.

Native algorithms and interfaces were checked against official `midnight-node` source commit `3ef49177d59a2f9735cabd044af8fae35fd808ca`, especially `util/toolkit/src/fetcher/{fetch_task,compute_task,runtimes}.rs` and `ledger/helpers/unsafe/src/ledger_9/{context,wallet/hd,wallet/dust}.rs`. Those reference files carry Apache-2.0 notices. The narrow adapter is independently written against public native APIs. No toolkit source was copied into MIT runtime files. The image's Earthly build label does not authenticate that source commit as the running toolkit revision. The current runtime dependencies use the Ledger `10.1.0.0-rc.2` and ZKIR `4.0.0-rc.2` tags in `runtime/Cargo.toml`.

The current lockfile records parity-scale-codec 3.8.0 and libc 0.2.189. Older version observations from prior runs do not describe this dependency resolution.

## Standalone example

Build and run with `cargo run --manifest-path runtime/Cargo.toml --features localnet --example native_client -- HOST_CONFIG.json`. A host configuration has this shape:

```json
{
  "endpoint": "http://127.0.0.1:29944",
  "policy": {
    "networkId": "undeployed",
    "genesis": "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf",
    "specVersion": 3000000,
    "transactionVersion": 4,
    "profile": "midnight-ledger-10-zkir-4.0.0-rc.2",
    "maxDust": 10000000000000000000000
  },
  "bundle": "/trusted/claim-bundle",
  "manifestSha256": "HOST_PINNED_MANIFEST_SHA256",
  "privateConfig": "/private/claim-config.json",
  "parameterCache": "/trusted/native-parameter-cache",
  "parameterSource": "https://srs.midnight.network/",
  "journalDirectory": "/private/native-client-journal",
  "seed": { "kind": "publicDevelopmentGenesis" },
  "approve": true,
  "waitSeconds": 90,
  "resumeAttempt": null
}
```

`publicDevelopmentGenesis` is an explicit example-only choice for the published synthetic genesis seed. The example rejects a different genesis with that choice. A host-owned raw seed file uses `{"kind":"file","path":"/private/wallet-seed"}` and contains 16 or 32 raw bytes. The SDK core has no seed default. `ProofCache` reads only the explicit parameter directory in synchronous mode. It checks pinned native provider hashes and bounded checked native encodings, and never downloads missing material.

The example's host policy stages a Boolean `claims/accepted` private write in an address-specific namespace. This illustrates the host journal API. It is not a claim about source-program private effects. Set `resumeAttempt` to the printed attempt ID to reopen the trusted journal and reconcile the same immutable transaction. Recovery opens neither the private claim configuration nor wallet seed. A timeout leaves a recoverable journal. Output contains public identifiers and private commit status, never witnesses, seed bytes or journal contents.

The adapter bounds responses at 64 MiB in the example, metadata at 2 MiB, native transactions at 4 MiB, exact contract states at 1 MiB, private records at 32 MiB, journal database files at 128 MiB and retained attempts at 256. Fee construction uses at most ten convergence rounds, up to 64 spends by policy and an eight-block maximum margin. Example policies use eight spends and a three-block margin. Replay limits, request deadlines and lock deadlines are explicit host choices. Larger history or journal retention needs a different bounded host policy or adapter.

## Retained qualification

The opt-in Rust test `localnet::tests::real_rust_only_funded_deploy_and_call` runs real local contract and DUST proofs, funds and seals native transactions, submits them through metadata-encoded RPC, and requires exact finalized contract state. Its result on Ledger 10, and that of the linked C++ client ABI, need evidence.

The same test loses the first submission acknowledgement, persists uncertainty, rejects cancellation after broadcast, preserves a deadline as uncertainty, reopens the filesystem journal and retransmits identical bytes. It requires fresh finality after committed recovery. Both transactions remain chain-accepted when a shared private revision permits one CAS and conflicts the other. Invalid native proof bytes, a changed public commitment, the wrong network, wrong genesis/profile, altered receipt fields and replay all reject. The five retained invalid claim inputs are secret, path, direction, root and nullifier. The scalar suite targets the single linked native profile.

Focused tests cover stale recovered writers, forged progress and expected state, wrong runtimes and pending request IDs, lost CAS acknowledgements, live terminal-persistence retry, duplicate private commit, private revision conflict, corruption and bounded rejection of symlinks, FIFOs and nonregular files. The separately executed standalone example commits deployment and claim private revisions, then a new process resumes the committed claim with seed, private configuration and bundle paths deliberately absent.

Run the ordinary suite with `cargo test --manifest-path runtime/Cargo.toml --locked --features localnet`. The real test additionally needs authenticated `NOCTIUM_TEST_BUNDLE`, `NOCTIUM_TEST_MANIFEST_SHA256` and `NOCTIUM_TEST_PRIVATE_CONFIG`, the explicitly selected loopback node and the qualified native parameter cache. Set `NOCTIUM_TEST_EVIDENCE` to retain public receipt JSON. `runtime/Cargo.toml` has one runtime feature, `localnet`, and pins Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. There is no second linked 3.2.1 profile in this checkout. The test environment is test-harness policy, separate from the host-neutral core API.
