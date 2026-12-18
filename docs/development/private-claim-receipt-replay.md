# PrivateClaim K9 SDK receipt replay

The [receipt runner](../../scripts/proofs/replay-private-claim-receipts.py) exercises `PrivateClaim.claim` with the reviewed K9 bundle for `midnight-ledger-9-zkir-3.2.1`. The SDK targets are Swift on macOS arm64 and Kotlin on an AOSP Android 35 ARM64 emulator. Use the synthetic claim and the public development genesis.

## Retained development evidence

The [18 December replay](private-claim-receipts-2026-12-18.json) used separate
disposable networks. Swift deployed at block 5 and called at block 8.
Android deployed at block 9 and called at block 12. The live Rust auditor
checked canonical inclusion, the submitted proof and both public states on
each network. The four SDK binary hashes were measured separately before
teardown.

```sh
bash tests/check-private-claim-retained-receipts.sh
```

The [offline comparison](../../scripts/proofs/check-private-claim-evidence-join.py)
checks the exact report bytes against the recorded pins, the four-host proof
record and the reviewed deployment. The records agree on the operation,
manifest, K9 parameters and state digests. Offline comparison does not repeat
proof verification or establish identical binaries or proof statements.
This exercise covers macOS Swift and an Android emulator on a development network.
It grants no release approval.

## Offline preflight

Use Python 3.11 or later and the [reviewed deployment audit directory](private-claim-deployment-audit.md). In this worktree the directory is `build/experiments/bb9-claim-deploy`. The runner checks the reviewed record, native bundle, public K9 proving parameters, and pinned synthetic fixture. It also checks K13 funding parameters and the three `dust/10/spend.*` files under the audit directory's `params/`. Supply `--funding-cache` if the funding files live elsewhere.

```sh
claim_raw="$PWD/build/experiments/bb9-claim-deploy"
python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw"
```

Preflight stages both SDK fixture layouts and checks the Android asset inventory in an unsigned in-memory ZIP. It exercises both parsers with test streams assembled from retained public receipts and state. Preflight runs without SDK builds, signing, emulators, or a ledger.

## Check the local inputs

The reviewed deployment directory lives outside Git. A new deployment
produces different transaction and receipt bytes. To separate the reviewed
inputs from unrelated files, choose a new experiment name and run the
[fixture checker](../../scripts/proofs/export-private-claim-fixture.py).

```sh
python3 -B scripts/proofs/export-private-claim-fixture.py --raw "$claim_raw" \
  --funding-cache "$claim_raw/params" --export k9-replay-inputs
python3 -B scripts/proofs/replay-private-claim-receipts.py \
  --raw build/experiments/k9-replay-inputs --funding-cache "$claim_raw/params"
```

Omit `--export` for validation alone. The directory contains exactly 24
digest-checked files, including the pinned synthetic claim. The four funding
files stay in their separate cache. The checker excludes journals, wallet
data and node storage.

To compare preflight output byte for byte, run the [reconstruction check](../../tests/check-private-claim-reconstruction.py).
The test uses temporary copies and checks rejection of a different deployment
address, network ID or profile.

```sh
python3 -B tests/check-private-claim-reconstruction.py "$claim_raw" "$claim_raw/params"
```

## Disposable development run

Use Xcode on Apple silicon for Swift, and the [Android SDK, NDK, Kotlin, JDK, and AVD configuration](../../scripts/proofs/native_k7_android.py) for Android. Build with Rust 1.100.0 and the checkout's existing offline dependencies. The runner uses the local Docker socket and the [pinned node and relay images](../../scripts/proofs/replay-bounded-scalars-finality.py) already present on the host. Keep loopback port 39944 free. The Android run also needs ports 5580, 5581, 5749, and 5751.

Build the separate Rust auditor from the reviewed checkout and review its executable digest.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
claim_auditor_target=$(mktemp -d "$PWD/build/experiments/private-claim-auditor.XXXXXX")
CARGO_TARGET_DIR="$claim_auditor_target" cargo +1.100.0 build --offline --locked \
  --manifest-path runtime/Cargo.toml --no-default-features --features localnet,zkir-321 \
  --example sdk_private_claim_receipt_audit
claim_auditor="$claim_auditor_target/debug/examples/sdk_private_claim_receipt_audit"
shasum -a 256 "$claim_auditor"
```

Set `claim_auditor_sha256` to the independently reviewed digest. With `--execute`, the runner builds the selected SDKs and invokes development tests to fund, sign, and submit a deployment and a claim per host. Specify `--host swift` or `--host android` for one host. The default runs both serially.

```sh
claim_report="$claim_auditor_target/receipt-report.json"
python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw" \
  --execute --auditor "$claim_auditor" --auditor-sha256 "$claim_auditor_sha256" \
  > "$claim_report"
```

Each host gets a fresh ledger and a dedicated relay bridge with a loopback port. The [auditor](../../runtime/examples/sdk_private_claim_receipt_audit.rs) reads finalized blocks before teardown, checks canonical transaction inclusion and the public state transition, and verifies the submitted K9 proof against the deployed key. It checks the reconstructed public statement and rejects a change to each statement field. The report carries public receipts, starting heads, and executable and package digests. Journal data, witness values, and raw SDK diagnostics stay out of the report.

## Offline report review

Retain the reviewed report, auditor, and SDK package digests independently. Use the matching checker mode and supply only the binary pins for those hosts. The following command shows both hosts.

```sh
python3 -B scripts/proofs/check-private-claim-receipt-report.py "$claim_report" \
  --mode both --sha256 "$claim_report_sha256" --auditor-sha256 "$claim_auditor_sha256" \
  --binary-sha256 "swiftRuntime=$claim_swift_runtime_sha256" \
  --binary-sha256 "swiftTests=$claim_swift_tests_sha256" \
  --binary-sha256 "androidAar=$claim_android_aar_sha256" \
  --binary-sha256 "androidApk=$claim_android_apk_sha256"
```

The [offline checker](../../scripts/proofs/check-private-claim-receipt-report.py) authenticates the retained bytes and checks the report's identity, receipt order, and pinned public state digests. The live auditor checks fresh inclusion and the submitted proof. It relies on the disposable node for canonical history and finality. Consensus verification, physical-device execution, journal recovery, and release approval remain outside this workflow.
