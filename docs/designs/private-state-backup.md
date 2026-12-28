# Moving a private journal to a new machine

Proposal for review. No export or import ships in this change. See [what to keep today](../../sdk/backup.md).

## Decision for the lead

Approve a portable encrypted format and choose an independent service for writer ownership and recovery checkpoints, or defer migration. Without an authoritative checkpoint and a way to retire the previous writer, leave import disabled. A host lacking either service must refuse activation.

The [directory store](../../runtime/src/localnet_store.rs) serializes attempts, namespace revisions and values, and private commit receipts. The [Node driver](../../sdk/node/transaction.mjs) hands the application a separate checkpoint before submission. The [installed command](../../scripts/project-localnet.ts) removes its working directory after each disposable run. None defines an encrypted container tying all these records to a specific finalized history. A persistent host directory and an explicit checkpoint provider are prerequisites for the installed commands. Do not change the lifetime of disposable runs.

## One implementation

Use a shared Node module for proposed `noctium state export` and `noctium state import` and SDK functions `exportState` and `importState`. Both hosts already use Node 24. Rust retains authority over journal locking, record validation, network policy, replay and activation. Add a narrow native snapshot and restore boundary. Never parse Rust revision counters through JavaScript numbers. Do not accept arbitrary paths or host capabilities from the archive.

Use Node’s built-in authenticated encryption through `node:crypto` (AES-256-GCM). Require a fresh random 32-byte recovery key per export, stored separately by the owner, and a random 12-byte nonce. Accept the key through a protected descriptor or a private SDK buffer. Reject passwords, command-line keys and environment keys. Never print keys, plaintext, private paths or record contents.

Proposed wire layout, in order:

1. Fixed magic, format version, algorithm ID, nonce and bounded unsigned ciphertext length in network byte order. Authenticate the exact header as associated data.
2. One encrypted payload with a length-prefixed manifest and length-prefixed opaque byte strings. Include the exact journal snapshot, descriptors and private checkpoints. Bind profile, genesis, wallet identity, contract addresses, deployment and bundle pins, finalized height and hash, writer generation and checkpoint sequence. Include every attempt ID, transaction ID and outcome needed for reconciliation. Exclude wallet seeds and independent application secrets. Name required external records in the manifest.
3. A 16-byte authentication tag. Reject unknown versions, duplicate entries, oversized fields, truncation and trailing bytes. Cap the journal at the store’s 128 MiB limit and the entire archive at 256 MiB. Authenticate before decoding or writing any plaintext. Clear temporary buffers on every exit.

## Export and transfer

Quiesce writers. Hold the journal lock and checkpoint provider snapshot together. Verify an exact match between records and checkpoints. Require a fresh finalized view from the pinned chain. Refuse incomplete, conflicted, partial or unresolved attempts. Write a new owner-only archive, sync file and parent, then record its digest and sequence outside the machine. Preserve the previous usable generation if publishing fails.

The independent authority must record every pending dispatch before broadcast and every subsequent private change, even between exports. Require an exclusive writer generation at the submission boundary. Revoke the old generation and drain outstanding dispatches before transfer. A local lock, archive timestamp or promise to close the other laptop gives no cross-machine guarantee. If the old signer has direct broadcast authority outside this control, require enforceable rotation or refuse transfer.

## Import and refusal

Stage only in a fresh private directory. Start with no submit or signing capability. Verify authentication, identity, record digests, receipts, schema, private revisions and matching contexts through Rust. Compare against the latest external generation, sequence and archive digest. Reject missing history, an outstanding dispatch, any newer checkpoint or a mismatched branch.

Independently replay finalized history from the pinned genesis within the adapter’s limits. Require the archive block on the canonical chain. Reject any later relevant activity, even if balances returned to their old values. If coverage of relevant events is incomplete, require exact finalized tip equality or refuse. Unrelated new blocks alone do not establish a private change. Reobserve each original transaction without submission. Never infer absence from a timeout. Do not expose a balance until public state and all private transitions reconcile.

Recheck the tip and writer generation before activation. Atomically claim the new generation, install the synced staged directory without replacing existing data and enable only the new writer. A crash between claim and installation must resume under the same transfer ID with signing disabled. Preserve the source and refuse conflicting retries.

## Acceptance before release

Test CLI to SDK and SDK to CLI with synthetic secrets. Reject a wrong key, altered header or payload, stale valid archive, different deployment, incomplete history and simultaneous imports. Interrupt each durable step. Check the prior destination stays intact and count submissions during import, including after a lost reply. Require zero. Verify later calls, a return to the same public balance and two competing machines against a real ledger before claiming recovery support.
