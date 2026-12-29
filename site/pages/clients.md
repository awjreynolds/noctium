# Use a contract from an application

An application prepares a call, makes the proof and sends the transaction. So far this happens on a local development net only.

| Host | State today | What to know |
| --- | --- | --- |
| Rust | In use | The [local proofs](../../docs/guide/localnet.md) page uses this client for its deployment and calls. |
| TypeScript on Node and Chrome | In progress | Lean generates the types. Node has an adapter for the local network. Node and WebAssembly have recorded state lookups on Ledger 10. New transactions from Node and Chrome still need [evidence](../../docs/development/typescript-sdk-replay.md#runs-not-repeated-on-the-current-build). |
| Swift, Kotlin, C and C++ | Paused | These hosts are [paused until after 1.0](../../docs/development/paused-hosts.md). |

## If a reply gets lost

Sending a call again might make it happen twice. The Rust client keeps a journal of its attempts. After a lost reply, it reopens the journal and waits for the same transaction. The [local run](../../docs/guide/localnet.md) drops the reply to its first claim on purpose, so you see the recovery.

## Upgrade a contract at the same address

A contract stores the code that checks its proofs. One recorded test on a local Ledger 10 node [replaced this code](../../docs/development/staged-verifier-upgrade.md). The address and the saved value of 14 stayed the same. The next call raised the value to 15. A last step locked the contract against further changes.

The guide deploys its faucet locked. Under the ledger’s rules, nobody has the right to replace the code of a locked contract, and that includes you.
