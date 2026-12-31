# Guarantees and limits

Noctium is a research preview. Many proofs cover one operation of one contract. For a [listed set of operations](../../docs/compatibility/compositions.md#state-effects), one theorem says what it means when a separate check accepts a circuit. It holds in our model of Midnight. No independent audit comes with it, and nothing here approves a contract for real funds.

## Current evidence

Noctium keeps a [list of 220 rows](../../docs/compatibility/native-220.md). One row is one requirement for a contract or its host on Midnight. For example, `C-ADT-CELL-RESETTODEFAULT` is about setting a cell back to its default value. The row says what must work, what must be refused, and which test shows it.

A row counts only when its tests ran for the present code and the present Midnight versions, and a second reader accepted the result. $accepted of 220 rows count today. $open rows wait for evidence or a review. One row is paused.

$qualification

## Source and compiled behaviour

A Lean theorem covers every call that its rule describes. In the guide, [one rule](../../docs/guide/proof.md) covers every successful claim of the faucet in the source. It says nothing about another entry or an upgraded contract. You decide what the rule says, so a wrong rule gives a correct proof of the wrong thing.

The compiler turns the source into a circuit. The [test command](../../docs/guide/testing.md) replays your calls through the circuit. It then takes up to four accepted calls of each operation, changes values as a dishonest caller might, and groups the changes that pass by reason. This is a sample. For a value that the report marks as not checked, not changed or not judged, this run gives no evidence. The replay makes no transaction proof. Some operations in the repository have their own proof from source to circuit under stated conditions, such as this [mint](../../proofs/ConfidentialTokenMintPreservation.lean). A more general theorem covers a call when its finished circuit passes a separate check, under its assumptions. noctium compile does not run this check. noctium test runs it. This needs a source checkout, and [the answer](../../docs/guide/testing.md#was-the-circuit-compared-with-the-contract) can be “no”. [How the compiler works](../../docs/compiler.md) gives the theorem and its limits. There is no proof for the whole compiler.

## Public observations

The checker follows private values through each output expression. It refuses a private value there until you write `disclose`. An assertion can still reveal something about a private value without it. In the example on the home page, a public total of 510 shows that both private numbers are 255. No general theorem says how much an observer learns from the compiled call. A permitted result, or the fact that a call succeeded, can still give a private value away. Try the slider on the home page, then read [what the faucet publishes](../../docs/guide/privacy.md). Timing, logs, failed calls and the bytes of a proof are outside this check.

## Ledger and deployment

The [local run](../../docs/guide/localnet.md) makes real proofs and sends real transactions to a disposable node. The node uses ledger 10.1.0.0-rc.0, an older version than the compiler’s target, so this run does not test the target’s rules on a node. This repository has no record of a run on a public network for the current target.

## What remains open

- A proof that covers the whole compiler.
- An independent audit. The [review pack](../../docs/review/README.md) describes an older commit and lists its known gaps.
- A second party who rebuilds the same files. We have no record of one.
- Applications in the browser with [real transactions](clients.md) on a node with the target’s ledger. The recorded run used 10.1.0.0-rc.0.
