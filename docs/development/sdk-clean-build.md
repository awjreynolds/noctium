# Reproduce the ScalarWitness SDK build

This local check for #101 compares a clean build with the reviewed development
edition of `TypedWitness.ScalarWitness.claim`. The compiler emits both SDK
fixtures. Fresh Lean kernels check four roles for the scalar claim. The
optional Rust stage regenerates the verifier and reconstructs two retained
Ledger 9 states.

## Run locally

Keep the following commit in local Git history. A source tarball or a shallow
clone missing the object will fail. The checker uses `git archive` on the
pinned tree without switching the checkout.

```sh
git cat-file -e '4b26e704f0298ea78a02f9d75b78d4d86a7ed8c3^{commit}'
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
and space under `build/experiments`. The observed run used about 2 GiB.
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

The run used tree `29aad848ac8864411604376c0d847633397b3541` and Lean
revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The earlier report
directory was `build/experiments/bb9-policy/six-full`. We invoked the Python
stages directly to overlap the Lean and Rust builds in separate empty
directories. The CLI runs sequentially. Stage times overlap.

| Stage | Seconds | Result |
| --- | ---: | --- |
| `cold_lean` | 424.23 | Built the compiler with Lake cache restoration disabled. Matched the registry and 27 files including five TypeScript bindings and two manifests. |
| `cold_key_test` | 142.33 | Compiled the locked Rust case offline with an empty target directory. |
| `rebuild_profile` | 143.41 | Recomputed the scalar binding and checked the source and native exports. The kernel refused swapped source roles. |
| `check_key` | 1.35 | Regenerated the verifier and reproduced the complete retained states for totals 0 and 14. |
| `compare` | 0.37 | Rechecked 4,831 archived files, 27 edition source pins, six scalar artifacts, four exports and both rendered reports. |

The roles were functional, privacy, native soundness and native completeness.
The JSON report matched `f45ad0b116abaed1e6fe7f318fdc7467943338edad97dbf4f4581253027deda5`.
The Markdown report matched `1e149dbb57e6f322b76f4fbe0c12b02f715f01d29b813731e8163d13eda1fa69`.
The verifier key matched `68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482`.
The combined public summary, with the K7 key check on ZKIR 3.2.1, had SHA-256
`5ff3a38a2f7af54f07809405133124446a87af6d22c482d139f14ac711e40fc6`.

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

The [18 December replay](sdk-module-rebuild-2026-12-18.json) starts from
commit `02f45ebacab0b34c047d0dbb9dd7859859e22f75`. The option selects
this tree and its fixed source inventory. The default command still
selects the earlier tree used by the [Linux comparison](sdk-linux-key.md).

```sh
python3 -B scripts/proofs/rebuild-sdk-scalar.py "$before" --module-quotation \
  --srs "$NOCTIUM_CHECKOUT/build/verified-params/bls_midnight_2p9"
```

The cold build reproduced 27 SDK outputs, all four ScalarWitness proof
roles, the K7 verifier key and both ledger states. The generated
ModuleLedger contract went from zero to six to eight registered roles
as the test imported its policies. Its independent model matched all
nine ledger files. A contract with the same entrypoints under a
different name received no roles. These module results cover source
registration and file equality. The run used one macOS host.
