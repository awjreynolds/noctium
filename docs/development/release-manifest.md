# Release manifest and profile upgrades

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

[Issue #101](https://github.com/awjreynolds/noctium/issues/101) asks for a
reviewable release record and for upgrades that name what they invalidate. The
[manifest](release-manifest/manifest.json) covers one constructor, six operations and one
composed route. It is **not approved for release**, and no command here can
approve it.

The release manifest describes the Ledger 9 commit it names and was not rebuilt for this change.

## What existed and what this adds

| Requirement | Already present | Added |
| --- | --- | --- |
| Operation record | [Proof profiles](proof-profiles.md) and offline review of one operation | One manifest for the portfolio |
| Profile change | [Staged verifier change](staged-verifier-upgrade.md), layout migration, [second authority rotation](second-authority-rotation.md) | Affected records and replays for a changed fingerprint |
| Two builders | [Scalar record and comparison](sdk-scalar-builders.md), made on Ledger 9. New evidence is needed on Ledger 10 | Claim, escrow pair, constructor and counter |
| Rejections | Single-operation checks | Altered key, wrong network, stale evidence and mismatched profile across the portfolio |

## Build, check and compare

`--zkir` takes the output of `scripts/zkir/bootstrap-native.mjs`.
`--parameters` takes a directory with `bls_midnight_2p9`.

```sh
python3 -B scripts/release/release_manifest.py build --zkir "$zkir" --parameters "$parameters" "$output"
python3 -B scripts/release/release_manifest.py check docs/development/release-manifest/manifest.json
python3 -B scripts/release/release_manifest.py compare docs/development/release-manifest "$linux_output"
```

`build` needs a clean checkout. It compiles an archive of the current commit,
generates each key with the ZKIR command, and regenerates it in the Rust runtime.
It then proves one accepted call per operation. Verification must refuse the proof
after a change to any public field, and under another operation's key. The escrow
pair must also verify under one intent and refuse another. All inputs are synthetic.

`build` writes two files. `manifest.json` says nothing about the machine, so two
builders can match byte for byte. `builder.json` identifies the platform and tools.

`check` runs from any clone that contains the manifest's commit. It takes the
measured digests from the manifest, recomputes every other field from Git, and
requires the same bytes. It cannot detect a false measurement that no receipt
contradicts. It lists those digests as `supportedOnlyByRebuild`.

## Evidence kinds

| Field | Meaning |
| --- | --- |
| `keyVerification` | Two callers of the pinned key generator made equal keys. |
| `proofVerification` | The builder verified its own fresh proof. |
| `modelAgreement` | A named Lean theorem exists in the pinned source. The builder does not replay it. Inspect and the scalar witness list none. |
| `trustedObservation` | A retained receipt from a disposable development node. It binds the listed roles to one network, address and finalized call. |

The receipt of `TypedWitness.ScalarWitness.claim` comes from the run of the four native hosts. It
counts only while both parts of the [ScalarWitness review](sdk-operation-coverage.md#the-two-parts-of-the-scalarwitness-review)
sign it, read from the commit of the manifest. Without a signature no manifest is built or
accepted. No other receipt can stand for that operation.

These receipts come from earlier runs. This tool never funds, signs or submits a
transaction.

## Change a profile

```sh
python3 -B scripts/release/profile_upgrade.py plan --from docs/development/release-manifest/manifest.json --commit "$commit"
python3 -B scripts/release/profile_upgrade.py plan --from "$old_manifest" --to "$new_manifest"
python3 -B scripts/release/profile_upgrade.py accept --from "$old_manifest" --to "$new_manifest"
```

`plan` compares the ZKIR, Impact, ledger, key parameter, host adapter and
serialization fingerprints. It lists every affected record with the commands to
run. With `--commit` it sees changed inputs only. With `--to` it also sees changed
circuits, plans and keys.

`accept` requires the `--from` commit to be a strict ancestor of the `--to` commit. It
refuses an affected record that has lost all its evidence, cites a file already present
before the change, or cites a transaction that the earlier manifest already cited. For host and
lifecycle records it compares only the file, so a reviewer must confirm that those
runs are new.

## Reproduction status

Two macOS builds of `3ebc7119431b4c4683601c8e15525f47a825e607` produced the same `manifest.json`
(`e0ce1bf2752dcd569f13c629184496b35748805e100a6eed5c068882a2a2e30e`). One used the shared Lake cache. The other used a new clone and an empty
Lake cache. Both used one machine and one ZKIR binary, so `compare` refuses the
pair. No Linux build of this manifest exists yet, and the two-builder criterion
stays open. The second build's [record](release-manifest/builder.json) is retained for
comparison with a Linux build.

Keep that commit reachable. A squash merge would make `check` refuse the manifest.

Key generation takes no random input. The
[scalar record](sdk-scalar-builders.md#key-generation-randomness) traces this
through the pinned sources. It also describes one chip that reads system entropy
for circuits on secp256k1, P-256 or BLS12-381 points. None of the six circuits has
an elliptic curve instruction. Proof bytes are random, so the manifest omits them
and each builder verifies its own proofs.

## Preview

No Preview evidence exists. This work had no authorized Preview endpoint or funded
account. The manifest names the disposable development chain only, and `build` and
`check` refuse a receipt from any other genesis.
