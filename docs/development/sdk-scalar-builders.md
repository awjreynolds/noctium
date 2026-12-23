# Compare ScalarWitness across two builders

[Issue #101](https://github.com/awjreynolds/noctium/issues/101) asks two
independently configured builders to reproduce the release artifacts and audit
reports byte for byte. For `TypedWitness.ScalarWitness.claim` the builders are a
macOS ARM64 machine and a GitHub-hosted Ubuntu x86-64 runner. The
[comparison tool](../../scripts/proofs/compare-sdk-scalar-builders.py) joins one
record from each.

## Status on 22 December 2026

No two-builder comparison exists yet. The successful
[hosted run](https://github.com/awjreynolds/noctium/actions/runs/50648926520) on
`26ec4aef01247c343c9f26eb1f7789ad246a15ba` retained no artifacts. Its job log
gives the following evidence.

| Output | Evidence in the hosted log |
| --- | --- |
| TypeScript binding | The runner hashed its file and printed `3cb85a33…57049d`. |
| Proof reports | The job checked both files against reviewed pins. The summary printed the JSON report pin `f45ad0b1…7deda5`. |
| Circuit and both native keys | The job checked them against the pinned circuit and bundle manifest `700921cb…71ddfc`. The log has no separate key digests. |
| Verifier key and both ledger states | `emitted_scalar_key_matches_both_retained_states` passed against digests in the test. |

Checking each builder against a shared pin shows where each one agrees with the
pin. It leaves no measurement from the hosted builder to compare. The workflow now
records and uploads those measurements after the ledger replay passes. The next
hosted run supplies the missing record.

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
[official ZKIR 3.2.1 build](../../scripts/zkir/bootstrap-native.mjs) and the K7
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

ScalarWitness key generation takes the circuit and the K7 parameters. It takes
no random number generator, seed or entropy input.

- Both builders call the ZKIR `compile` command. The hosted call is in
  [`prepare-qualification.py`](../../sdk/typescript/test/prepare-qualification.py),
  lines 69 and 70. `zkir/src/main.rs:264` in `midnight-zkir` at `7a51b338`
  passes only the parameters to `keygen`.
- [`sdk_scalar_key.rs:26`](../../runtime/tests/sdk_scalar_key.rs#L26) makes the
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

- The K7 parameters come from Midnight's published setup. Both builders use the
  same file, pinned to `e82ae890…53fd9d`. This comparison does not audit the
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
