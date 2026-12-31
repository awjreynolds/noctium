# Use a contract from an application

An application prepares a call, makes the proof and sends the transaction. So far this is recorded on a local development net only, with ledger 10.1.0.0-rc.0. That is older than the target.

| Host | State today | What to know |
| --- | --- | --- |
| Rust | Used on the local net | The [local proofs](../../docs/guide/localnet.md) page uses this client for its deployment and calls. |
| TypeScript on Node and Chrome | In progress | The compiler writes the client and its types ([test](../../tests/typescript-bindings.sh)). In [one run](../../docs/compatibility/host-results.md), this client called one small contract from Node and Chrome. That page lists what stays unconfirmed. An earlier build [looked up map keys](../../docs/development/typed-witnesses.md#recovering-a-map-on-two-hosts) on Node and with WebAssembly. |
| Swift, Kotlin, C and C++ | Paused | These hosts are [paused until after 1.0](../../docs/development/paused-hosts.md). |

## If a reply gets lost

Sending a call again might make it happen twice. The Rust client keeps a journal of its attempts. The [local run](../../docs/guide/localnet.md) drops the reply to its first claim on purpose. The client then reopens the journal and waits for the same transaction. The [record of the hosts](../../docs/compatibility/host-results.md) shows the same once for another contract. It proves nothing about other calls.

## Upgrade a contract at the same address

A contract stores the code that checks its proofs. One recorded test on a local Ledger 10 node [replaced this code](../../docs/development/staged-verifier-upgrade.md). It used an earlier compiler build, and its [record](../../docs/development/sdk-staged-upgrade.json) gives no date. The address and the saved value of 14 stayed the same. The next call raised the value to 15. A last step locked the contract against further changes.

The guide [deploys its faucet locked](../../docs/guide/localnet.md): no key may replace its code, and that includes yours. We rely on the ledger for this and do not prove it.
