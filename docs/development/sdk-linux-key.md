# Check the ScalarWitness verifier on Linux ARM64

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The [clean SDK build](sdk-clean-build.md) provides the macOS reference for
`TypedWitness.ScalarWitness.claim`. To pass, a fresh Linux Rust test must
regenerate the verifier from the pinned circuit, check the installed
verifier bytes and reconstruct the complete deploy and call states. Both
canonical encodings must match the retained Ledger 10 bytes.

## Status on 22 December 2026

The same Rust test passed on GitHub-hosted Ubuntu x86-64 on 20 December.
[Run 50648926520](https://github.com/awjreynolds/noctium/actions/runs/50648926520)
on `26ec4aef` compiled the ScalarWitness fixture on the runner, regenerated
the K7 verifier of ZKIR 3.2.1 and reconstructed both ledger states. The run checked them
against the pinned digests and retained no separate output record. A later run
is compared with macOS in the [two-builder comparison](sdk-scalar-builders.md). All of
these runs used Ledger 9. The comparison needs new evidence on Ledger 10.

The offline ARM64 container replay described below still has no passing
result. The first attempt lost its
compiler process during the runtime build. The shared development node also
ran out of memory. We stopped the second attempt to free the builder. The
third run used the lower limits below. The memory guard stopped the build
after 97 seconds, before the Rust verifier test ran. Each run discarded
the container, writable storage and staging directory.

Offline Cargo metadata resolved 339 packages for Linux ARM64. On macOS,
the existing ARM64 test executable accepted the staged inputs and rejected
both altered inputs with the expected errors. The transcript parser rejected
15 mutations. These offline checks give no ARM64 Linux key or state
reproduction credit.

## Prerequisites

Keep the commit named by `COMMIT` in the [rebuild script](../../scripts/proofs/rebuild-sdk-scalar.py) in local Git history. Use the macOS summary from the clean build, the earlier six-operation
report, and both SDK compiler output directories. The checker requires
summary SHA-256 `b70cb68217052fbd78b46a56b760c30d6299d93f57c2c0b96dce52045417ddc1`.
It checks all 27 selected files against the summary and registry, including
the manifests. Downstream products in the supplied directories stay outside
the container.

Use Python 3.11 or newer, Git, a populated Cargo sparse cache and an ARM64
Docker engine. The required image is
`rust@sha256:75d26c23c24cc6ea1cdabf0714a6bff8fd7bf3248716043fd7ae86dac7f41b94`.
Docker must already hold this image. Use a quiet builder without concurrent
ledger traffic. The script disables pulls, gives the container no external
network or published ports, caps CPU at one core and memory at 2 GiB, and
limits the test to 20 minutes. The runner checks the cgroup v2 memory and
zero-swap limits before compilation. It also checks the Linux VM's
`MemAvailable` every two seconds and stops the build below 2 GiB. Cargo
uses one job and development optimization level 0 to reduce compiler
memory. The macOS run used level 1.

## Replay

Set `before` to a directory containing the earlier `sdk-registry.json`,
`proof-profile.json` and `proof-profile.md`. Set `witness` and `constructor`
to the corresponding compiler output directories. The regular replay
removes its temporary emissions. To retain a fresh pair, run the following
commands from the checkout with a built compiler.

```sh
mkdir -p build/experiments
inputs=$(mktemp -d "$PWD/build/experiments/sdk-pair.XXXXXX")
witness="$inputs/first"
constructor="$inputs/ctor"
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --emit ledger --emit witness --emit control --bindings typescript --output "$witness"
.lake/build/bin/noctium compile tests/ConstructorPreflight.lean \
  --emit ledger --bindings typescript --output "$constructor"
```

Reuse the clean JSON summary when available. Running
`rebuild-sdk-scalar.py` performs a complete macOS rebuild.

```sh
source scripts/noctium-dev-env.sh
srs="$NOCTIUM_CHECKOUT/build/verified-params/bls_midnight_2p9"
summary=build/experiments/sdk-mac-key.json
python3 -B scripts/proofs/rebuild-sdk-scalar.py "$before" --srs "$srs" > "$summary"
python3 -B scripts/proofs/replay-sdk-scalar-linux.py \
  "$summary" "$before" "$witness" "$constructor" "$srs"
```

The host stages only the archived source, reference inputs, checksums,
public registry entries, 420 locked crate archives and Git object packs for
three commits. It checks each crate against the lockfile and preserves the
distinct Git revisions of packages sharing a name and version. The container
receives one read-only input mount. Its writable Cargo home and new target
directory live on an anonymous Docker volume at `/tmp`. Docker removes
the volume with the container. No checkout, user configuration, credentials
or compiled host objects enter the Cargo home.

The positive test must run exactly once and pass. The two isolated negative
runs change one byte of the circuit or the parameters. Each must run the same
test and fail for its specific reason. The checker rejects a failed build
or a skipped test as evidence. For the transcript controls alone, run
`python3 -B tests/check-sdk-scalar-linux.py`. No Docker daemon is needed.

The Linux builder uses the same physical host and the same reviewed SDK
compiler outputs as macOS. This comparison gives no independent Linux Lean
build, separate builder custody, live deployment or finalized receipt.
The output keeps `compilerRebuiltInContainer` and `releaseApproved` false.

For another attempt, prefer a quiet Linux ARM64 builder with enough spare
memory for the runtime compilation. A future staged run might retain
Linux dependency objects across attempts. Such a cache would need to match
the image digest, lockfile, features, compiler flags and target architecture.
Reusing objects would change the evidence to a warm build. The existing
macOS Mach-O binary is unsuitable for Linux, and a cache alone would leave
the peak memory cost of compiling the runtime.
