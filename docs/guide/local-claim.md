# Run a private claim on a local network

This walkthrough compiles the [private claim](../../examples/PrivateClaim.lean),
deploys the contract on an isolated development chain and claims once.

It never contacts a public network. The
[Preview harness](../../scripts/preview/README.md) needs a funded wallet and an
owner decision.

## What the claim proves

The claimant knows a secret in a two-level Merkle tree. The circuit checks the
path to the public root and derives a nullifier from the secret and campaign.
The contract checks the stored root and campaign, requires an unused nullifier,
then records it. A second claim with the same nullifier fails.

The root, campaign and nullifier are public. The secret and path are private
inputs. A small tree gives a small anonymity set, and this fixture uses
published test values.

## Prepare

You need the [compiler](README.md#build-the-compiler), Rust 1.100.0 through
rustup, Node.js 24, a C toolchain and a running Docker. Never configure a
wallet that holds funds.

Install the script dependencies and fetch the public proof parameters once:

```sh
npm ci --prefix scripts/zkir --ignore-scripts
npm ci --prefix scripts/localnet10 --ignore-scripts
node scripts/localnet10/stack.mjs params
```

The [local stack page](../../scripts/localnet10/README.md) lists the images,
ports and folders.

## Deploy and claim

```sh
node scripts/localnet10/runtime.mjs claim
```

The command refuses to start with uncommitted changes. It then:

1. compiles the source with our compiler and builds Midnight's ZKIR tool, whose
   build record goes into the bundle;
2. starts the network and reads the ledger parameters of the chain;
3. lets `noctium-bundle` check the circuit against the compiler's record, make
   both keys from it and write a pinned bundle;
4. writes the public development inputs and five altered cases with
   `claim-config.mjs`;
5. deploys the contract, makes the claim and compares the finalized state with
   the predicted state, also after a lost acknowledgement and a restart;
6. tries every refusal in the table below;
7. removes the network.

The last output is the record of the run. It names the commit, the SHA-256 of
the source and the circuit, and the finalized transactions.

### Who refuses what

Our runtime refuses a bad claim before it makes a proof. That saves work and
fees, but it protects nobody: an attacker does not run our runtime. The refusals
by the node protect the contract. For those, the test goes around our checks and
sends the transaction to the node.

| Attempt | Refused by | Answer |
| --- | --- | --- |
| Another secret, path, direction, root or nullifier in the inputs | our runtime | no proof is made |
| The proved claim with another nullifier, paid for and sealed by the sender | the node | `Custom error: 115`, the proof is invalid |
| A changed proof | the node | `Custom error: 115` |
| A changed commitment to the inputs | the node | `Custom error: 123`, the seal does not match |
| Another network | the node | `Custom error: 166` |
| A second claim with the same nullifier, in a new transaction with a valid proof and fee | the node | `Custom error: 104`, the nullifier is no longer unused |
| The same transaction again, byte for byte | the node's transaction pool | code 1012 in the recorded run |
| A second claim through our runtime | our runtime | no proof is made |

For the second claim the test also applies the transaction to the synchronized
ledger state. The ledger gives the reason `ReadMismatch`: the claim says that the
nullifier is absent, and the state now holds it.

To compile without a chain, use `lake exe noctium check examples/PrivateClaim.lean`.
Keep real witness files outside the repository.

## Existing evidence

| Record | Profile | Covers |
| --- | --- | --- |
| [First local claim, 16 November 2026](../development/native-localnet.md) | `midnight-ledger-9` | An earlier harness and an earlier revision of the source. The current file has a different hash |
| [Deployment audit, 26 December 2026](../development/private-claim-deployment-audit.md#ledger-10-development-replay-26-december-2026) | `midnight-ledger-10-zkir-4.0.0-rc.2` | The current source, finalized at blocks 25 and 28 on a development chain |
| [SDK receipt replay](../development/private-claim-receipt-replay.md) | `midnight-ledger-9-zkir-3.2.1` | Rust, C++, Swift and Android emulator hosts |

These records apply to their own revisions, keys and networks. A run of your
own has its own keys, address and receipts.

## Build an application

The command above starts a development network and sends transactions to it. For an application,
start with the [Rust client](../development/native-client.md#standalone-example)
and package artifacts with the
[bundle tool](../development/portable-artifacts.md#build-and-use).
The [teaching copy](../../examples/NoctiumPrivateClaim.lean) shows explicit
disclosure, but none of the records above cover it.
