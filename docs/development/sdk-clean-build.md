# Reproduce the ScalarWitness SDK build

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This local check for #101 compares a clean build with the reviewed development
edition of `TypedWitness.ScalarWitness.claim`. The compiler emits both SDK
fixtures. Fresh Lean kernels check four roles for the scalar claim. The
optional Rust stage regenerates the verifier and reconstructs two retained
Ledger 10 states.

## Run locally

Keep the commit named by `COMMIT` in the [rebuild script](../../scripts/proofs/rebuild-sdk-scalar.py) in local Git history. A source tarball or a shallow
clone missing the object will fail. The checker uses `git archive` on the
pinned tree without switching the checkout.

```sh
revision=$(python3 -B -c 'import runpy; print(runpy.run_path("scripts/proofs/rebuild-sdk-scalar.py")["COMMIT"])')
git cat-file -e "$revision^{commit}"
source scripts/noctium-dev-env.sh
before=build/experiments/sdk-clean-before
```

Set `before` to an earlier replay directory containing `sdk-registry.json`,
`proof-profile.json` and `proof-profile.md`. To produce the earlier replay
once, choose a new directory and run the following command with the [three inputs](sdk-operation-coverage.md#reproduce-the-review).

```sh
bash scripts/proofs/replay-sdk-scalar.sh "$before"
```

The replay needs the signed source part of the
[ScalarWitness review](sdk-operation-coverage.md#the-two-parts-of-the-scalarwitness-review).

Use Python 3.11 or newer, Lean 4.35.0 with `leanexport`, a native C toolchain
and space under `build/experiments`. Allow space for a fresh Lean build and Cargo target.
The checker requires the reviewed registry and both report pins before
starting a build. Without `--srs`, the checker skips Rust and reports
`"keyRegeneration": null`.

```sh
python3 -B scripts/proofs/rebuild-sdk-scalar.py "$before"
```

For a single run that includes the Rust stage, use this command instead. Rustup needs
Rust 1.100.0 installed. Cargo needs the locked dependencies in the local
cache. Supply the official K9 parameters. The checker uses a fresh Cargo
target directory and runs with `--locked --offline`.

```sh
python3 -B scripts/proofs/rebuild-sdk-scalar.py "$before" \
  --srs "$NOCTIUM_CHECKOUT/build/verified-params/bls_midnight_2p9"
```

The command prints a JSON summary after removing its temporary directory.
For fast controls, set `witness` and `constructor` to the corresponding
compiler output directories.

```sh
python3 -B tests/check-sdk-scalar-rebuild.py "$before" "$witness" "$constructor"
```

The test copies the 27 expected files into fresh directories. It rejects
each changed file and omission, extra files and directories, symlinks,
swapped roots, a changed registry and either modified proof report.

## Observed run

On 26 December 2026 the macOS rebuild checked 5,305 archived files,
matched the registry and all 27 SDK outputs, and reproduced both proof
reports. The kernel checked the functional, privacy, native soundness and
native completeness roles. The offline Rust test regenerated the K9
verifier and reconstructed the retained states for totals 0 and 14.

| Output | SHA-256 |
| --- | --- |
| JSON report | `8c87e498c8d8ed611d6a4b335cfe49260f0d7edfe6412195c612c292ce03dffa` |
| Markdown report | `3007d5082b9fc354027570e8ac289f8cdd2a1e7516f02c1edcbf2346a3bd8133` |
| Verifier key | `181c4c1f190500676438a6b401ca2ab6146c58e835c3b431669b825f199e2e14` |
| Summary with key regeneration | `b70cb68217052fbd78b46a56b760c30d6299d93f57c2c0b96dce52045417ddc1` |

## Scope

This repeat trusts local Git objects, installed toolchains, the Cargo
dependency cache, reviewed pins and proof parameters. The same host ran both
builds. The comparison excludes compiler binaries, shared libraries, object
files, Lean build products and randomized proofs. The run gives no fresh
credit for the separate processor and SDK boundary checks. Reconstructing
public states does not authenticate deployment, finality or a live receipt.
The summary keeps `releaseApproved` false. The [two-builder
comparison](sdk-scalar-builders.md) covers a separate hosted Linux machine on Ledger 9. It
needs a new run on Ledger 10.

## Compiler with module quotation

The [module quotation replay](sdk-module-rebuild-2026-12-18.json) on
26 December 2026 used the same archive as the default build. The option
checks the archive inventory and runs the module quotation tests.

```sh
python3 -B scripts/proofs/rebuild-sdk-scalar.py "$before" --module-quotation \
  --srs "$NOCTIUM_CHECKOUT/build/verified-params/bls_midnight_2p9"
```

The cold build reproduced 27 SDK outputs, all four ScalarWitness proof
roles, the K9 verifier key and both ledger states. The generated
ModuleLedger contract went from zero to six to eight registered roles
as the test imported its policies. Its independent model matched all
nine ledger files. A contract with the same entrypoints under a
different name received no roles. These module results cover source
registration and file equality. The run used one macOS host.
