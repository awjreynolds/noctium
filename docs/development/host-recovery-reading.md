# Independent reading of the #1657 host recovery record

One command reads a recovery record and says for each demand of #1657 whether the record shows it:

```sh
python3 -B scripts/localnet/read-recovery-record.py [RECORD]
```

| Exit status | Meaning |
| --- | --- |
| 0 | Every demand is shown |
| 1 | Something is contradicted, or the record cannot be read |
| 2 | Something is unconfirmed, and nothing is contradicted |

"Shown" means that the fields of the record support the demand. It does not mean that somebody watched the event. The requirements were written from the text of #1657 before the record and our own checker were read.

## The record of today

[The record](k7-host-recovery-receipt.json) comes from an older build, revision `66f67fc75`. The reader finds 96 checks shown, 75 unconfirmed and none contradicted.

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

No program of this repository writes the two-worker, `approval`, `alteredStateRefusal`, `workerBeforeRestart` or `journalReloadCount` fields at commit `77191826a`. A new record from `record-host-recovery.py` as it is there still ends with exit status 2.

A new record can also name what each host really loaded: `rust.verifierKeySha256`, `browserResult.circuitSha256` and `browserResult.verifierKeySha256`. The manifest alone binds names, not the facts of a run. For a newer bundle give its files with `--manifest PATH --bundle-key PATH`.

## A yes or no is not enough

These fields hold only `true`. They stay unconfirmed in every record and do not change the exit status. A `false` contradicts the record.

- Rust: `approvalDenied`, `privateCommitAfterFinality`, `recovery.journalReloaded`.
- Chrome: `passed`, `workerRestarted`, and in `localnet`: `approvalDenied`, `alteredStateRefused`, `pendingBeforeRestart`, `recoveredWithoutReproof`, `exactState`.

## What the reader compares

- Both hosts name one bundle, one parameters file and one ledger, and the node image and first block equal the pins of this repository.
- Each host uses one contract, and the two contracts differ. All four transactions differ. Each deployment is final before its call.
- The state digests and sizes equal the real bytes in `tests/fixtures/scalar-witness/`. The reader decodes the one cell itself: 0 after the deployment and 14 after the call.
- The circuit size comes from the public key inside the deployed state. The digest of that key equals the one in the bundle manifest.

The manifest of the record and the manifest of the fixture differ. Only the circuit and the key are the same, not the whole build.

The reader understands only this shape: one cell of one byte, one operation, one kind of key. It refuses every other shape. The formats come from these sources:

| Part | Source |
| --- | --- |
| State, cell and operation | [Midnight's ledger](https://github.com/midnightntwrk/midnight-ledger/tree/e95ea686c5c586be7607af360b24f8e296cf6114): `serialize/src`, `storage-core/src/arena.rs`, `onchain-state/src/state.rs`, `base-crypto/src/fab/serialize.rs` |
| Verifier key | The same ledger, `transient-crypto/src/proofs.rs`, and `zk_stdlib/src/interface.rs` at the commit that its lock file names |

## What it does not read

These fields change no verdict: the labels of the record (`qualification`, `revision`, `limits`), browser and environment, the digests of the measured provider and browser files, the funding limit, the callbacks, the private revision, the digest of the witness control, and times and sizes of the browser proof. A field that the reader does not know is ignored. The position of a transaction in its block counts only when the record holds `nodeTransactions`. [The test](../../tests/test_read_recovery_record.py) changes, removes and adds every field and names each free one.

## Compared with our own checker

[check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) also checks the browser version, the order of the callbacks, the funding limit, the private revision and the form of the approval request. This reader alone decodes the cell and the key, compares all four transactions, and asks for the evidence of two workers. Neither of them runs a host or asks a node.

## Limits

The reader judges what a record says. A digest shows which bytes a record names, not that a host used them. It does not verify a proof, and it does not say that the current release is ready: that needs a new run.
