# Guarantees and limits

Noctium is a research preview. Most results cover one operation of one contract. Nobody outside the project has reviewed the compiler, and nothing here approves a contract for real funds.

## Current evidence

Noctium keeps a [list of 220 rows](../../docs/compatibility/native-220.md). One row is one thing that a contract or its host can do on Midnight. For example, one row is "set a cell back to its default value". The row says what must work, what must be refused, and which test shows it.

A row counts only when its tests ran for the present code and the present Midnight versions, and a second reader accepted the result. $accepted of 220 rows count today. $open rows wait for a refresh of their evidence. One row is paused.

This does not mean that nothing works. It means that no result is recent enough to count. The code and the target changed after the earlier runs.

## Source and compiled behaviour

A Lean theorem covers every call that its rule describes. In the guide, [one rule](../../docs/guide/proof.md) covers every successful claim in the source. You decide what the rule says, so a wrong rule gives a correct proof of the wrong thing.

The compiler turns the source into a circuit. The [test command](../../docs/guide/testing.md) replays your calls through the circuit. It then changes values as a dishonest caller might and reports each change that passes. This is a sample. Some operations in the repository have their own proof from source to circuit, such as this [mint](../../proofs/ConfidentialTokenMintPreservation.lean). A more general theorem covers any call that passes one check of the finished circuit. The compiler does not run this check today. [How the compiler works](../../docs/compiler.md) gives the theorem and its limits. There is no proof for the whole compiler.

## Public observations

The checker refuses an output that depends on a private input until you write `disclose`. A permitted result might still give a private value away. Try the slider on the home page, then read [what the faucet publishes](../../docs/guide/privacy.md). Timing, logs, failed calls and the bytes of a proof are outside this check.

## Ledger and deployment

The [local run](../../docs/guide/localnet.md) makes real proofs and sends real transactions to a disposable node. The node runs older development rules. No public network has run the current target with Noctium.

## What remains open

- A proof that covers the whole compiler.
- A review by people outside the project. The [review pack](../../docs/review/README.md) lists the scope and the known gaps.
- A run on a public network, and a second party who rebuilds the same files.
- Applications in the browser with [real transactions](clients.md) on the current ledger.
