# Independent reading of the #1657 host recovery record

This is an offline reading, not a repeat of the run. The old record names
revision `66f67fc754a0749c29966dca6da512e713552d2e`. The reader does not
declare the current revision qualified. A matching digest identifies bytes;
it does not establish that a host or a node actually used them.

## Demand by demand

The requirements were taken from the current text of #1657 (not its replaced
text), before consulting the old receipt or the original checker.

| Demand | Verdict on the supplied record | Evidence or exact missing fields |
| --- | --- | --- |
| Circuit size from the bundle | shown | The public verifier key extracted from the deployment fixture hashes to the verifier-key digest in the stored bundle manifest; both size fields in the key are 9. The record and both hosts report 9. This is 512 domain rows, not a count of used gates. |
| Node rows | unconfirmed | The receipt rows and `nodeStates` agree with the fixture bytes, but there is no independent `nodeTransactions.{rust,browser}.{deployment,call}` with `event`, `outcome`, `height`, `transactionId`, `contractAddress`, `blockHash`, `extrinsicHash`, `extrinsicIndex`, `stateSha256` and `stateBytes`. |
| Rust approval | unconfirmed | No `rust.approvalRequest.attemptId` and `rust.approvalRequest.contractAddress`. A new record also needs `rust.approval.brokerDecision`, `rust.approval.declinedDecision`, `rust.approval.declinedBroadcasts` and `rust.approval.privateCommitsBeforeFinality`. `approvalDenied: true` alone is not the observable outcome. |
| Refusal | unconfirmed | Chrome says `alteredStateRefused: true` and `approvalDenied: true`. It needs `browserResult.localnet.alteredStateRefusal.{reason,privateCommits}` and `browserResult.localnet.approval.{brokerDecision,declinedDecision,declinedBroadcasts,privateCommitsBeforeFinality}` as well as the Rust fields above. |
| Restart | unconfirmed | Rust's submitted and recovered transaction identities agree with its call receipt and one broadcast/private commit is reported. It needs `rust.recovery.journalReloadCount`. Chrome says `workerRestarted: true` and `pendingBeforeRestart: true`, but needs `browserResult.workerBeforeRestart`, `browserResult.workerAfterRestart` and `browserResult.localnet.{submittedSha256,recoveredSha256}`. |
| Matching final states | shown | Both independently named host rows and both node-state digest/size reports match actual fixture bytes. The decoded cell goes from 0 to 14. Rust source result, Rust private value and Chrome result name 14. It is still the older build. |
| Two browser workers | unconfirmed | No `browserResult.twoWorkers.workerIds` naming two distinct workers. |
| One broadcast in the two-worker run | unconfirmed | No `browserResult.twoWorkers.broadcasts`. The single-worker counter cannot substitute for the race. |
| One private update in the two-worker run | unconfirmed | No `browserResult.twoWorkers.privateCommits`. |
| Unchanged sealed bytes | unconfirmed | No `browserResult.twoWorkers.{sealedBeforeSha256,sealedAfterSha256}` binding the actual bytes by digest. |
| Stale writer refusal | unconfirmed | No `browserResult.twoWorkers.staleWriter.{status,reason,expectedRevision,actualRevision}`. |
| Cached recovery | unconfirmed | No `browserResult.twoWorkers.{submittedSha256,cachedSha256,cachedBroadcasts,cachedPrivateCommits}`. The reader requires the cached transaction to match the submitted call and no further broadcasts or commits. |

The latter fields are a proposed evidence shape, not fields claimed to exist
in the old writer's output. A new writer can supply them without changing
the reader. At commit `77191826a` no writer of this repository supplies the
two-worker, `approval`, `alteredStateRefusal`, `workerBeforeRestart` or
`journalReloadCount` fields. A new record of `record-host-recovery.py` as it
is therefore still ends with "unconfirmed" and exit status 2. True-only declarations including
`browserResult.passed`, `browserResult.workerRestarted`,
`pendingBeforeRestart`, `recoveredWithoutReproof`, `exactState`,
`alteredStateRefused`, both `approvalDenied`, `rust.privateCommitAfterFinality`
and `rust.recovery.journalReloaded` do not close the corresponding demands.
They stay "unconfirmed" in the output of every record. The exit status is 0
when all other checks are shown, 2 when one of them is unconfirmed, and 1 when
anything is contradicted, a false declaration included.

The host reports name one historical bundle and parameters file. Manifest
digest is `3dcb0b502bd0508dd002aa7917321acaf49c1ecb237967a6320f482669e57739`;
the fixture metadata names a different manifest,
`a5bff46aeeb92bd2be3098cc30d84c5aac9edd8c2809a1cfac8b39f7058f4563`.
The circuit and key digests agree, not the whole builds. The reader checks the
development genesis and node image against repository pins, the same contract
within each host, distinct contracts between hosts, distinct transaction,
extrinsic and intent identifiers across all four receipts, and deployment
finality before each call. Direct observations of the key on Rust and of
the circuit and key on Chrome would strengthen the identity claim:
`rust.verifierKeySha256`, `browserResult.circuitSha256` and
`browserResult.verifierKeySha256` are missing. The manifest binds names,
not the facts of execution.

## Decoding bytes

At ledger commit
`e95ea686c5c586be7607af360b24f8e296cf6114` read:

- `serialize/src/serializable.rs:23-36,47-60` (tag, vector length and
  element order) and `serialize/src/util.rs:227-313` (SCALE compact integer);
- `storage-core/src/arena.rs:2022-2044,943-1009`: a vector of nodes, each
  with preceding child indices then data; the last entry is the root;
- `onchain-state/src/state.rs:107-124,990-1024`: the state is an array of
  cell values and the state fields precede operations, maintenance authority
  and balance; `storage/src/storage.rs:632-645,753-760`: the array wraps
  a trie, with empty path for index zero;
- `storage/src/merkle_patricia_trie.rs:476-498` (leaf value) and
  `storage-macros/src/lib.rs:140-161,420-452,504-556` (children and variant
  representation); `storage-core/src/storable.rs:211` (size annotation);
- `base-crypto/src/fab/serialize.rs:100-124,282-307,311-359,401-430`:
  singleton value atom then alignment; the empty value is zero. The root's
  first child is the singleton trie leaf, which points to a Cell, which
  points to the aligned one-byte value. Follow these references rather than
  assume the changed byte always occurs at an absolute file offset.
- `onchain-state/src/state.rs:1130-1155`: operation fields are v2, v3, v4
  and IR; the singleton operation is `claim`, with only the v4 verifier
  present. `transient-crypto/src/proofs.rs:641-658,699-727,746-753`:
  the tagged public verifier key contains a length-prefixed byte vector
  including four accumulator bytes and the processed library key.
- The ledger lock pins zk-stdlib to
  `4575056ad96a2e70321f0bd8577dea2cd8d8b2e3`.
  At that revision `zk_stdlib/src/interface.rs:107-116,129-152` names the
  outer PCS, architecture, size and input count; `zk_stdlib/src/lib.rs:112-178,211-235`
  defines the v4 architecture fields; `zk_stdlib/src/pcs.rs:81` identifies
  KZG; `proofs/src/plonk/mod.rs:96-105,132-157` gives the inner version
  and size. Both parsed sizes agree.

The fixture key, re-tagged from the operation, has SHA-256
`181c4c1f190500676438a6b401ca2ab6146c58e835c3b431669b825f199e2e14`.
The reader refuses unsupported state or key layouts; it is not a general
state serializer, full proof-key validator, or source of proof correctness.
For a newer bundle supply its manifest and public key as
`--manifest PATH --bundle-key PATH`. A different digest is never assumed
to be the old key.

## Comparison with the original writer and checker

Only after the independent reader ran, read
`scripts/localnet/check-host-recovery.py` and `record-host-recovery.py`.
They both know the key size, named bundle and ledger, transaction order,
state digests, Rust lost-ack recovery and single-worker counts. The existing
checker additionally verifies Chrome environment format, callback sequence,
funding ceiling, private revision, exact approval request shape (no extra
fields) and hash syntax of measured provider and wasm files. The writer
measures bundle component hashes, executes Rust/browser and queries actual
node inclusion; the independent reader does none of those live operations.
The writer invokes a two-worker race but the viewed old record has no race
counts, sealed-byte digests, stale-writer revisions or cached transaction
identities. Its exit success is not an independent receipt for those demands.

This reader independently extracts the actual fixture cell and the exact
tagged key bytes, distinguishes unconfirmed from contradicted, compares all
four receipt identities, and names the required missing race evidence.
It checks the node row fields when present, rather than trusting host
assertions alone. It does not certify the current release: that requires
a fresh run and proof that the executing code matches the new bundle.

## Mutation inventory

Change, remove and add one field or list entry (including each object/list
container), in isolation. Additions are new unknown siblings or extra list
entries and are not trusted as evidence. No changed verdict means the field
or added sibling is not used for that demand, or its absence leaves an
already unconfirmed declaration unconfirmed. The unused metadata is
qualification, revision, browser/environment labels, provider and browser wasm
digests, funding limits, callback sequence, private revision, witness control
digest, timing, public intent byte count and the narrative limits. They are
not independent measurements of a recovery event. The declaration-only
booleans are unconfirmed both when true and when absent; a false or malformed
declaration is contradicted. Newly added fields in the old record are ignored
unless specifically named by a check above.

The exact cases that do not change a verdict are listed below so the test
can distinguish an intentional nondecisive field from a silent omission.

In these cases a changed value becomes an object. Another whole number as an
`extrinsicIndex` of a receipt also leaves every verdict as it is, until the
record holds `nodeTransactions` to compare it with.

<!-- BEGIN UNCHANGED -->
- `add issue`
- `add k`
- `change qualification`
- `remove qualification`
- `add qualification`
- `add compilerDigest`
- `add nodeImage`
- `change revision`
- `remove revision`
- `add revision`
- `change browser`
- `remove browser`
- `add browser`
- `change environment`
- `remove environment`
- `add environment`
- `change environment.system`
- `remove environment.system`
- `add environment.system`
- `change environment.version`
- `remove environment.version`
- `add environment.version`
- `change environment.architecture`
- `remove environment.architecture`
- `add environment.architecture`
- `change environment.chrome`
- `remove environment.chrome`
- `add environment.chrome`
- `change browserWasmSha256`
- `remove browserWasmSha256`
- `add browserWasmSha256`
- `change providerSha256`
- `remove providerSha256`
- `add providerSha256`
- `add nodeStates`
- `add nodeStates.rust`
- `add nodeStates.rust.deployment`
- `add nodeStates.rust.deployment.bytes`
- `add nodeStates.rust.deployment.sha256`
- `add nodeStates.rust.call`
- `add nodeStates.rust.call.bytes`
- `add nodeStates.rust.call.sha256`
- `add nodeStates.browser`
- `add nodeStates.browser.deployment`
- `add nodeStates.browser.deployment.bytes`
- `add nodeStates.browser.deployment.sha256`
- `add nodeStates.browser.call`
- `add nodeStates.browser.call.bytes`
- `add nodeStates.browser.call.sha256`
- `add bundleManifestSha256`
- `add bundleCircuitSha256`
- `add bundleImpactSha256`
- `add bundleVerifierKeySha256`
- `add proofParametersSha256`
- `add browserClientGenesis`
- `add rust`
- `remove rust.approvalDenied`
- `add rust.approvalDenied`
- `add rust.circuitSha256`
- `add rust.compilerDigest`
- `add rust.deployment`
- `add rust.deployment.blockHash`
- `add rust.deployment.contractAddress`
- `add rust.deployment.contractStateBytes`
- `add rust.deployment.contractStateSha256`
- `add rust.deployment.event`
- `add rust.deployment.extrinsicHash`
- `add rust.deployment.extrinsicIndex`
- `add rust.deployment.finalizedHash`
- `add rust.deployment.finalizedHeight`
- `add rust.deployment.height`
- `add rust.deployment.intentId`
- `add rust.deployment.transactionId`
- `add rust.entrypoint`
- `add rust.exactState`
- `add rust.exactState.bytes`
- `add rust.exactState.sha256`
- `add rust.genesis`
- `add rust.impactSha256`
- `add rust.k`
- `add rust.manifestSha256`
- `change rust.maxDust`
- `remove rust.maxDust`
- `add rust.maxDust`
- `add rust.parametersSha256`
- `remove rust.privateCommitAfterFinality`
- `add rust.privateCommitAfterFinality`
- `add rust.privateCommits`
- `change rust.privateRevision`
- `remove rust.privateRevision`
- `add rust.privateRevision`
- `add rust.privateValue`
- `add rust.profile`
- `change rust.providerCalls`
- `remove rust.providerCalls`
- `add rust.providerCalls`
- `change rust.providerCalls.0`
- `remove rust.providerCalls.0`
- `add rust.providerCalls.0`
- `change rust.providerCalls.1`
- `remove rust.providerCalls.1`
- `add rust.providerCalls.1`
- `change rust.providerCalls.2`
- `remove rust.providerCalls.2`
- `add rust.providerCalls.2`
- `change rust.providerCalls.3`
- `remove rust.providerCalls.3`
- `add rust.providerCalls.3`
- `change rust.providerCalls.4`
- `remove rust.providerCalls.4`
- `add rust.providerCalls.4`
- `add rust.receipt`
- `add rust.receipt.blockHash`
- `add rust.receipt.contractAddress`
- `add rust.receipt.contractStateBytes`
- `add rust.receipt.contractStateSha256`
- `add rust.receipt.event`
- `add rust.receipt.extrinsicHash`
- `add rust.receipt.extrinsicIndex`
- `add rust.receipt.finalizedHash`
- `add rust.receipt.finalizedHeight`
- `add rust.receipt.height`
- `add rust.receipt.intentId`
- `add rust.receipt.transactionId`
- `add rust.recovery`
- `add rust.recovery.boundary`
- `add rust.recovery.broadcasts`
- `remove rust.recovery.journalReloaded`
- `add rust.recovery.journalReloaded`
- `add rust.recovery.recoveredSha256`
- `add rust.recovery.submittedSha256`
- `add rust.sourceResult`
- `change rust.witnessControlSha256`
- `remove rust.witnessControlSha256`
- `add rust.witnessControlSha256`
- `add browserResult`
- `remove browserResult.passed`
- `add browserResult.passed`
- `change browserResult.callbacks`
- `remove browserResult.callbacks`
- `add browserResult.callbacks`
- `add browserResult.result`
- `add browserResult.k`
- `change browserResult.proofMs`
- `remove browserResult.proofMs`
- `add browserResult.proofMs`
- `change browserResult.publicIntentBytes`
- `remove browserResult.publicIntentBytes`
- `add browserResult.publicIntentBytes`
- `add browserResult.entrypoint`
- `add browserResult.profile`
- `add browserResult.manifestSha256`
- `add browserResult.parametersSha256`
- `add browserResult.localnet`
- `add browserResult.localnet.deployment`
- `add browserResult.localnet.deployment.blockHash`
- `add browserResult.localnet.deployment.contractAddress`
- `add browserResult.localnet.deployment.contractStateBytes`
- `add browserResult.localnet.deployment.contractStateSha256`
- `add browserResult.localnet.deployment.event`
- `add browserResult.localnet.deployment.extrinsicHash`
- `add browserResult.localnet.deployment.extrinsicIndex`
- `add browserResult.localnet.deployment.finalizedHash`
- `add browserResult.localnet.deployment.finalizedHeight`
- `add browserResult.localnet.deployment.height`
- `add browserResult.localnet.deployment.intentId`
- `add browserResult.localnet.deployment.transactionId`
- `add browserResult.localnet.receipt`
- `add browserResult.localnet.receipt.blockHash`
- `add browserResult.localnet.receipt.contractAddress`
- `add browserResult.localnet.receipt.contractStateBytes`
- `add browserResult.localnet.receipt.contractStateSha256`
- `add browserResult.localnet.receipt.event`
- `add browserResult.localnet.receipt.extrinsicHash`
- `add browserResult.localnet.receipt.extrinsicIndex`
- `add browserResult.localnet.receipt.finalizedHash`
- `add browserResult.localnet.receipt.finalizedHeight`
- `add browserResult.localnet.receipt.height`
- `add browserResult.localnet.receipt.intentId`
- `add browserResult.localnet.receipt.transactionId`
- `remove browserResult.localnet.approvalDenied`
- `add browserResult.localnet.approvalDenied`
- `remove browserResult.localnet.alteredStateRefused`
- `add browserResult.localnet.alteredStateRefused`
- `change browserResult.localnet.maxDust`
- `remove browserResult.localnet.maxDust`
- `add browserResult.localnet.maxDust`
- `remove browserResult.localnet.recoveredWithoutReproof`
- `add browserResult.localnet.recoveredWithoutReproof`
- `remove browserResult.localnet.pendingBeforeRestart`
- `add browserResult.localnet.pendingBeforeRestart`
- `add browserResult.localnet.broadcasts`
- `add browserResult.localnet.privateCommits`
- `remove browserResult.localnet.exactState`
- `add browserResult.localnet.exactState`
- `remove browserResult.workerRestarted`
- `add browserResult.workerRestarted`
- `change limits`
- `remove limits`
- `add limits`
<!-- END UNCHANGED -->

Total: 226 cases changed a verdict; 200 cases are explicitly listed above.
