# Run a private claim on a local network

This walkthrough compiles the [private claim](../../examples/PrivateClaim.lean),
generates keys, deploys the contract on an isolated development chain and
claims once. It uses the default `midnight-ledger-9` profile with ZKIR 3.2.0.

**What the author of this page ran.** Only the `noctium` commands. The key
generation, proof, container and transaction steps were not run for this page.
Their arguments were checked against the scripts. For recorded runs, see
[existing evidence](#existing-evidence).

**Preview is not available.** The
[Preview harness](../../scripts/preview/README.md) needs a funded wallet and an
owner decision. These steps never contact a public network.

## What the claim proves

The claimant knows a secret in a two-level Merkle tree. The circuit checks the
path to the public root and derives a nullifier from the secret and campaign.
The contract checks the stored root and campaign, requires an unused nullifier,
then records it. A second claim with the same nullifier fails.

The root, campaign and nullifier are public. The secret and path are private
inputs. A small tree gives a small anonymity set, and this fixture uses
published test values.

## Prepare

You need the [compiler](README.md#build-the-compiler), Rust 1.100.0, Node.js,
a C toolchain and Docker. The chain runs from pinned images that must already
be present, because the launcher never pulls. The
[localnet guide](../../scripts/localnet/README.md) lists the images and explains
how to supply the verified K9 proving parameters. Never configure a wallet that
holds funds.

```sh
npm ci --prefix scripts/zkir --ignore-scripts
npm ci --prefix scripts/preview --ignore-scripts
tools=build/native-zkir
node scripts/zkir/bootstrap-native.mjs "$tools"
node scripts/localnet/stack.mjs up
mkdir -p build/native-claim
node scripts/localnet/ledger-parameters.mjs build/native-claim/ledger.params
```

## Compile and generate keys

```sh
work=build/native-claim
lake exe noctium check examples/PrivateClaim.lean
lake exe noctium compile examples/PrivateClaim.lean --output "$work/source"
"$tools/bin/zkir" compile "$work/source/PrivateClaim.claim.zkir" \
  "$work/claim.prover" "$work/claim.verifier"
```

Use `PrivateClaim.claim.zkir`, the contract-call relation. `claimRelation.zkir`
is the standalone relation and its keys do not fit the contract.

## Prove and assemble

`claim-config.mjs` writes public development inputs and five altered cases that
must fail. Keep real witness files outside the repository.

```sh
node scripts/zkir/claim-config.mjs "$work/inputs.json"
node scripts/zkir/native-contract.mjs \
  "$work/source/PrivateClaim.claim.impact.json" \
  "$work/source/PrivateClaim.claim.zkir" \
  "$work/claim.prover" "$work/claim.verifier" "$work/artifacts" \
  --ledger-params "$work/ledger.params" --config "$work/inputs.json" --prove
```

## Deploy, claim and replay

```sh
node scripts/localnet/deploy-native.mjs "$work/artifacts" "$work/local"
node scripts/localnet/stack.mjs down
```

The runner rejects the altered cases, deploys, claims, compares the finalized
state with the predicted state and confirms that a second claim fails. It
writes its result to `build/native-claim/local/native-localnet.json`. Keep
files from one assembly together, because each deployment address includes
fresh randomness.

## Existing evidence

| Record | Profile | Covers |
| --- | --- | --- |
| [First local claim, 16 November 2026](../development/native-localnet.md) | `midnight-ledger-9` | This harness with an earlier revision of the source. The current file has a different hash |
| [Deployment audit, 18 December 2026](../development/private-claim-deployment-audit.md#ledger-9-development-replay-18-december-2026) | `midnight-ledger-9-zkir-3.2.1` | The current source, finalized at blocks 42 and 45 on a development chain |
| [SDK receipt replay](../development/private-claim-receipt-replay.md) | `midnight-ledger-9-zkir-3.2.1` | Rust, C++, Swift and Android emulator hosts |

These records apply to their own revisions, keys and networks. A run of your
own has its own keys, address and receipts.

## Build an application

The scripts above are a JavaScript development harness. For an application,
start with the [Rust client](../development/native-client.md#standalone-example)
and package artifacts with the
[bundle tool](../development/portable-artifacts.md#build-and-use).
The [teaching copy](../../examples/NoctiumPrivateClaim.lean) shows explicit
disclosure, but none of the records above cover it.
