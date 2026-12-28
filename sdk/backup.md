# Keep access after losing a machine

Before using a new account, save its secrets in protected storage off the machine. Keep the recovery key separate. Test access from a second device without connecting a wallet or sending a transaction. The development tools have no portable backup command.

## What to keep

- Save the wallet recovery material and any separate signing keys. Record the network, genesis hash, contract address, deployment identity and account derivation settings. With the original seed and complete finalized history, the Rust development adapter derives the DUST key and replays DUST events within its replay limit. This covers DUST, not a general wallet restore.
- Save each independent application secret before first use. In [Owned](../docs/guide/owner.md), Alice’s 32 secret bytes give her account hash. The public contract map gives her balance. Losing those bytes leaves the balance visible without a way for Alice to authorize a transfer. The wallet seed has no role in choosing Alice’s example secret. Never reuse the published test keys.
- Keep private inputs, witness data and application records needed for later calls. A proof or public receipt does not contain a copy of each private write. Back up the project, deployment records and matching client configuration too.

## When to save

Before broadcast, durably save the attempt ID, transaction ID, contract address, event and private recovery context together with the matching descriptor. If saving fails, stop before sending. After each outcome or change to private data, refresh the protected copy with all writers stopped. Keep previous generations for diagnosis. Never run two writers from separate copies.

Rust’s directory journal keeps attempts, private values, revisions and commit receipts together in `state.json`. Keep the complete journal with the host’s matching checkpoints. In [Node](node/README.md), persist the checkpoint callback’s context bytes before returning. The driver clears the buffer. Keep keys and application data held outside the journal separately.

In the [browser](web/README.md), the application owns the journal and checkpoints. Ask the application for its protected export before clearing site data or changing profiles. An application using only origin storage loses those records when the profile disappears.

The installed `noctium localnet` command uses a disposable chain and a public development seed. Cleanup removes the temporary journal. `--save-evidence` keeps a public transcript and verifier files. Neither restores a deployment. Save your project and private inputs separately.

## After a loss or an unanswered call

Keep the original copy untouched. Stop the old writer. Check the network and contract against independent records. Treat balances as unknown until checked against fresh finalized state. A file date or local revision alone gives no evidence of freshness.

For an intact current journal and matching checkpoint, recover the original attempt and observe its transaction. After an uncertain reply, wait for the outcome. Never send a replacement or retry from an older copy. If records disagree, a checkpoint is missing, or the old writer still has access, keep signing disabled and reconcile with the application operator. Private data absent from every backup and never published needs an independent recovery source.
