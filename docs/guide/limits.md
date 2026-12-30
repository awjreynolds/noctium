# What you cannot do yet

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

A token transfer, a vault limit or a registry lookup needs no special workaround for unsigned comparisons, stored enums or local variables. The [whole-call check](../compatibility/compositions.md#state-effects) covers unsigned comparisons when the circuit limits both numbers to the width of the comparison. The limits below matter when your contract relies on another proof, another contract or an application outside the circuit.

## Count votes from a separate proof

Suppose a vote contract accepts a tally only after checking a proof from a separate counting circuit. Compact offers proof verification and accumulation in experimental Ledger 10 mode. Noctium has a [standalone lowering test](../../tests/InnerProofs.lean) and an [opt-in Rust API](../../runtime/src/inner_proofs.rs). You cannot request this check from a contract entry. The ordinary runtime loader rejects circuits with inner proofs. Passing the tally as a public input gives no evidence of the count. For a small fixed ballot, check the votes in the entry itself. Each extra vote adds circuit work.

## Use a payment receipt

For scalar arguments, write `let receipt := call target.pay(disclose(requested))`. Use `receipt.amount` and `receipt.approved` inside the branch where you bind the result. The [vault example](../../tests/GroupedCallResults.lean) uses one named group. A scalar result uses the binding directly. Omit the binding for unit.

For one record argument, write each field by name: `call target.pay({amount := a, fee := f, approved := ok})`. The [order example](../../tests/GroupedCallArguments.lean) shows both sides. A record beside other arguments, a nested record and a field with a nominal type still need explicit expected fields, a fresh opening, `callCommitment` and `claimContractCall`. The typed runtime prepares one call site. The [local guide runner](localnet.md) handles one contract at a time. A [pair test](testing.md#test-a-vault-and-a-token-in-one-transaction) runs one claiming contract and one called contract against the circuits and the ledger rules, without a proof or a node. It needs `claimContractCall`. The typed form `call target.pay(...)` does not run in a test yet.

## Exchange bytes with an application

Compact runtime 0.23.0 [encodes 300 as four bytes](../../tests/compact/application-interface.mjs), `00 00 2c 01`, for a 16-bit unsigned value in format 0.0. A Noctium circuit can write and read such bytes. So can the [TypeScript SDK](../../sdk/typescript/README.md#sign-or-hash-a-contract-value), for booleans, unsigned numbers, field values, fixed byte strings, and records of booleans and numbers. For other types, pass typed values to the circuit or maintain a separate encoder and test both directions. Noctium rejects nonzero padding even where Compact accepts those bytes.

## Edit and debug source

Noctium reports the file and line for [failed test assertions](testing.md) with source locations. You do not get Compact’s generated JavaScript source map, source formatter or version updater. Budget time for manual edits when syntax changes.

This comparison uses [Compact 0.38.0, language 0.30.0](../compatibility/compact-source-inventory.md), with `--feature-ledger-10`. The linked inventory identifies the grammar, ledger reference and library source. These examples describe available forms. See the [comparison](../compatibility/comparison.md) for proof and network evidence.
