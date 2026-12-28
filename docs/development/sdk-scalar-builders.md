# Compare ScalarWitness across two builders

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

[Issue #101](https://github.com/awjreynolds/noctium/issues/101) asks two
independently configured builders to reproduce the release artifacts and audit
reports byte for byte. For `TypedWitness.ScalarWitness.claim` the builders are a
macOS ARM64 machine and a GitHub-hosted Ubuntu x86-64 runner. The
[comparison tool](../../scripts/proofs/compare-sdk-scalar-builders.py) joins one
record from each.

The [release manifest](release-manifest.md) covers this operation with the claim, the
escrow pair, the constructor and the counter. The release manifest describes the Ledger 9 commit it names and was not rebuilt for this change.

## Result on 23 December 2026

> **New evidence is needed.** Both builders ran the Ledger 9 target with ZKIR 3.2.1.
> No two builders have been compared on Ledger 10 and ZKIR 4.0.0-rc.2 yet.

Both builders built `fd984afe`. All four inputs and all 11 outputs are equal,
including the prover key, the verifier key and both proof reports. The hosted
record comes from
[run 51274771308](https://github.com/awjreynolds/noctium/actions/runs/51274771308).

- [macOS record](sdk-scalar-builders/macos.json)
- [Hosted Linux record](sdk-scalar-builders/linux.json)
- [Comparison output](sdk-scalar-builders/comparison.json)

This covers one operation. One owner ran both builders, so it is not the
independent second builder that the issue also asks for. See
[independence limits](#independence-limits).

The earlier [BoundedScalars comparison](bounded-scalars-cold-proof-replay.md)
matched 15 fields at `a2756805`. Both of its builders ran on one physical host.

## Produce both records

Both builders must use the same commit. Push the branch, then dispatch the
workflow on it.

```sh
gh workflow run sdk-linux-qualification.yml --ref "$branch" -f policy=sdk-development-v1
```

After the run succeeds, confirm its revision and download the record into a new
directory. Treat the file as data.

```sh
gh run view "$run" --json headSha,conclusion,attempt
gh run download "$run" --name scalar-builder-linux --dir build/experiments/scalar-linux
```

On macOS, check out the same commit with no modified tracked files. Pass the
[official ZKIR 4.0.0-rc.2 build](../../scripts/zkir/bootstrap-native.mjs) and the K9
parameters. The command archives `HEAD`, builds the compiler with an empty Lake
cache, emits the fixtures, rechecks the four proof roles and generates both keys.

```sh
python3 -B scripts/proofs/compare-sdk-scalar-builders.py build \
  --zkir "$zkir" --srs "$srs" > build/experiments/scalar-builder-macos.json
python3 -B scripts/proofs/compare-sdk-scalar-builders.py compare \
  build/experiments/scalar-builder-macos.json \
  build/experiments/scalar-linux/scalar-builder-linux.json
```

Retain both records with the comparison output. Check the hosted record's
`runId`, `attempt` and commit against `gh run view`. The tool does not contact
GitHub.

## What the comparison checks

A record holds SHA-256 digests of four inputs, and the size and digest of 11
outputs. The outputs are the circuit, Impact plan, compiler manifest, witness
binding, witness control, TypeScript binding, prover key, verifier key,
operation registry and both proof reports. The registry and compiler manifest
carry the digests of the other emitted fixture files. Each record also names the
commit and tree, Lean and ZKIR builds, operating system and run.

Recording hashes files on the builder and consults no output pins. The comparison
first requires equal inputs and outputs. It then checks the shared values against
the reviewed pins. It refuses the following.

- A missing, extra or duplicate field, including one absent from both records.
- Two macOS records, two hosted records, or one native ZKIR binary used twice.
- Different commits or trees, or a tree outside the named commit.
- A different Lean revision, ZKIR revision, Rust version or ZKIR lockfile.

Run the offline checks with `python3 -B tests/test_sdk_scalar_builders.py`.

## Key generation randomness

ScalarWitness key generation takes the circuit and the public parameters. It takes
no random number generator, seed or entropy input.

- Both builders call the ZKIR `compile` command. The hosted call is in
  [`prepare-qualification.py`](../../sdk/typescript/test/prepare-qualification.py),
  lines 69 and 70. `zkir/src/main.rs:264` in `midnight-zkir` at `7a51b338`
  passes only the parameters to `keygen`.
- The `verifier` function of [`sdk_scalar_key.rs`](../../runtime/tests/sdk_scalar_key.rs) makes the
  same call from the Rust runtime.
- `zkir/src/ir.rs:122-133` calls `setup_vk` and `setup_pk`. Their signatures in
  `midnight-zk-stdlib` 2.4.0, `src/lib.rs:1938` and `src/lib.rs:1959`, have no
  generator parameter.
- `midnight-proofs` 0.8.2 and 0.8.3 have identical key generation source.
  `src/plonk/keygen.rs:231` and `src/plonk/keygen.rs:294` use no generator. The
  blinding factor counts there reserve rows. Blinding values are drawn while
  proving.

One dependency does read operating system entropy during circuit construction.
`ForeignWeierstrassEccChip::new` in `midnight-circuits` 7.3.0,
`src/ecc/foreign/weierstrass_chip.rs:1003`, samples a point for incomplete
addition. `midnight-zk-stdlib` constructs this chip only for circuits using
secp256k1, P-256 or BLS12-381. The ScalarWitness circuit has no elliptic curve
instruction. For circuits using the chip, line 1747 assigns the point as a
witness, and the key generator's `assign_advice` at
`src/plonk/keygen.rs:100` discards witness values. From the source, the
keys should stay deterministic. No two-builder measurement here covers such a
circuit.

Two other inputs carry randomness.

- The parameters come from Midnight's published setup. On Ledger 9 both builders used the
  same K7 file of ZKIR 3.2.1, pinned to `e82ae890…53fd9d`. This comparison does not audit the
  setup ceremony.
- Proofs use fresh operating system randomness, as in
  [`witness_checker.rs:592`](../../runtime/tests/witness_checker.rs#L592).
  Proof bytes differ between runs, so records exclude them and each builder
  verifies its own proofs.

## Independence limits

The builders use different machines, operating systems, processor architectures
and native binaries. One owner controls both, and both build one repository with
the same pinned Lean, Rust and dependency versions. An error in those shared
sources would appear on both. The hosted job may reuse Lake and Cargo build
caches from earlier hosted runs. The macOS command starts with an empty Lake
cache and uses a ZKIR binary built beforehand.

Records are unsigned statements. Someone able to edit a record could forge one,
so check the hosted record against its run. A match gives no release approval,
deployment identity or finalized receipt.
