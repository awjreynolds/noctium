# PrivateClaim K9 SDK receipt replay

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

The [receipt runner](../../scripts/proofs/replay-private-claim-receipts.py) exercises `PrivateClaim.claim` with the reviewed K9 bundle for `midnight-ledger-10-zkir-4.0.0-rc.2`. The SDK targets are Rust, C++ and Swift on macOS arm64 and Kotlin on an AOSP Android 35 ARM64 emulator. Use the synthetic claim and the public development genesis.

## Retained development evidence

The [26 December mobile replay](private-claim-receipts-2026-12-26.json) used separate
disposable networks. Swift deployed at block 5 and called at block 8.
Android deployed at block 9 and called at block 12. In a separate
[desktop replay](private-claim-desktop-receipts-2026-12-26.json), Rust
and C++ each deployed at block 5 and called at block 8. All four addresses
and all eight transaction IDs were distinct. The live Rust auditor
checked canonical inclusion, the submitted proof and both public states on
each network. The runner checked separately measured executable and package hashes.

The [Rust recovery replay](private-claim-rust-recovery-2026-12-26.json)
deployed at block 4 and called at block 7 on a fifth disposable network.
Four more disposable ledgers exercised lost submission replies. The
[Rust](private-claim-rust-recovery-suffix-2026-12-26.json),
[C++](private-claim-cpp-recovery-suffix-2026-12-26.json) and
[Swift](private-claim-swift-recovery-suffix-2026-12-26.json) runs each
deployed at block 5 and called at block 8. The
[Android emulator](private-claim-android-recovery-suffix-2026-12-26.json)
deployed at block 9 and called at block 12. Each driver dispatched one
call submission, withheld the reply, then loaded the same sealed call
without a wallet seed. The shared auditor verified each complete proof.
The 75 ordered public operation fields matched the archived digest in
all four runs. The two proof-specific fields remain outside this comparison.

Across seven reports, the checker requires nine distinct deployment
addresses and 18 distinct transaction IDs, intent IDs and extrinsic hashes.
The counts describe local dispatches and audited inclusions. They do
not establish how many times a network transported a request.

```sh
bash tests/check-private-claim-retained-receipts.sh
```

The [offline comparison](../../scripts/proofs/check-private-claim-evidence-join.py)
checks the exact report bytes against the recorded pins, the four-host proof
record and the reviewed deployment. The records agree on the operation,
manifest, K9 parameters and state digests. Offline comparison does not repeat
proof verification or establish identical binaries or proof statements.
These runs cover three macOS hosts and an Android emulator on development networks.
These runs grant no release approval.

## Offline preflight

Use Python 3.11 or later and the [reviewed deployment audit directory](private-claim-deployment-audit.md). The runner checks the reviewed record, native bundle, public K9 proving parameters, and pinned synthetic fixture. It also checks K12 funding parameters and the three `dust/11/spend.*` files under the audit directory's `params/`. Supply `--funding-cache` if the funding files live elsewhere.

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

Use Xcode on Apple silicon for Swift, and the [Android SDK, NDK, Kotlin, JDK, and AVD configuration](../../scripts/proofs/native_k9_android.py) for Android. Build with Rust 1.100.0 and the checkout's existing offline dependencies. The runner uses the local Docker socket and the [pinned node and relay images](../../scripts/proofs/replay-bounded-scalars-finality.py) already present on the host. Keep loopback port 39944 free. The Android run also needs ports 5580, 5581, 5749, and 5751.

Build the separate Rust auditor from the reviewed checkout and review its executable digest.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
claim_auditor_target=$(mktemp -d "$PWD/build/experiments/private-claim-auditor.XXXXXX")
CARGO_TARGET_DIR="$claim_auditor_target" cargo +1.100.0 build --offline --locked \
  --manifest-path runtime/Cargo.toml --features localnet \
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

## Rust and C++ development hosts

Each host uses the synthetic fixture and its own disposable ledger. Build
the [Rust example](../../runtime/examples/sdk_private_claim_localnet.rs)
and [C++ driver](../../runtime/tests/native_client_cpp_smoke.cpp) before
the replay. This example uses Apple silicon and Xcode. Keep assertions
enabled. The linker stub locates the adjacent runtime without changing its
bytes.

```sh
desktop=$(mktemp -d "$PWD/build/experiments/k9-desktop.XXXXXX")
export CARGO_TARGET_DIR="$desktop/cargo"
cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --features localnet --example sdk_private_claim_localnet
cargo +1.100.0 rustc --locked --offline --manifest-path runtime/Cargo.toml \
  --lib --features localnet --crate-type cdylib
rust_host="$CARGO_TARGET_DIR/debug/examples/sdk_private_claim_localnet"
cpp_runtime="$CARGO_TARGET_DIR/debug/libnoctium_runtime.dylib"
cpp_host="$desktop/native_client_cpp_smoke"
xcrun tapi stubify --filetype=tbd-v4 "$cpp_runtime" -o "$desktop/original.tbd"
sed 's#^install-name:.*#install-name: "@rpath/libnoctium_runtime.dylib"#' \
  "$desktop/original.tbd" > "$desktop/runtime.tbd"
clang++ -std=c++17 -Wall -Wextra -Werror -I runtime/include \
  runtime/tests/native_client_cpp_smoke.cpp "$desktop/runtime.tbd" \
  -Wl,-rpath,@loader_path -o "$cpp_host"
otool -L "$cpp_host" | grep -F '@rpath/libnoctium_runtime.dylib ('
shasum -a 256 "$rust_host" "$cpp_host" "$cpp_runtime"
```

Review the executable and library hashes separately. Supply the approved
local input pins below. The runner copies both C++ files into the same
private directory and checks the file hashes before and after execution.

```sh
python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw" \
  --execute --host rust --host cpp \
  --auditor "$claim_auditor" --auditor-sha256 "$claim_auditor_sha256" \
  --rust-binary "$rust_host" --rust-binary-sha256 "$rust_sha256" \
  --cpp-binary "$cpp_host" --cpp-binary-sha256 "$cpp_sha256" \
  --cpp-runtime "$cpp_runtime" --cpp-runtime-sha256 "$cpp_runtime_sha256" \
  > "$desktop/receipts.json"
```

For offline review, select `--mode rust-cpp` with binary pin names
`rustTests`, `cppTests` and `cppRuntime`. The live Rust executable links
its runtime statically. The offline proof record has a separate Rust
runtime pin. Use `--mode all` for a single run with four explicit hosts.
The default mobile pair continues to use `--mode both`.

## Recover a Rust call after losing the submission reply

Use the Rust executable and auditor pins from the build steps above.
Choose a fresh output path. Use the K12 funding cache from the preflight.

```sh
python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw" \
  --funding-cache "$claim_raw/params" --execute --host rust --drop-call-submit \
  --auditor "$claim_auditor" --auditor-sha256 "$claim_auditor_sha256" \
  --rust-binary "$rust_host" --rust-binary-sha256 "$rust_sha256" \
  > "$desktop/recovery.json"
```

The Rust driver checks the sealed call against the durable Submitted row
and invokes `Node::submit` once. The adapter must classify the result as
`Broadcast`. This includes a matching RPC hash, a duplicate-pool response
or a qualifying pool refusal followed by observed inclusion. The driver
withholds this result and returns a correlated service failure to the SDK.
The count measures local dispatches. A transport failure before this point
does not qualify.

The first client saves Uncertain and detaches. A new client loads the
same journal through an adapter with no wallet seed or funding parameters.
The driver checks the original transaction ID and sealed bytes before
observation. It refuses a second submission or wallet request. The separate
auditor checks the final proof, receipt and state. This exercises client
replacement in one process. The original mobile and desktop batches used normal submission.

Select `--mode rust-recovery` for the offline reader. The normal Rust
reader refuses a recovery report and vice versa. Use the batch checker below to compare fresh reports. The retained shell
check takes no arguments and reads only pinned reports.

## Lose the call submission reply on one selected host

`--drop-call-submit` supports one host per invocation. It requires
`--execute` and exactly one `--host`. The Swift and Android paths build their
packages, then run the recovery test. C++ uses the pinned executable and
runtime from the Rust/C++ build steps above. Run separate invocations for
separate hosts, and write each report to a different file.

```sh
python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw" \
  --funding-cache "$claim_raw/params" --execute --host rust --drop-call-submit --verified-public-suffix \
  --auditor "$claim_auditor" --auditor-sha256 "$claim_auditor_sha256" \
  --rust-binary "$rust_host" --rust-binary-sha256 "$rust_sha256" \
  > "$desktop/rust-recovery.json"

python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw" \
  --funding-cache "$claim_raw/params" --execute --host swift --drop-call-submit \
  --verified-public-suffix \
  --auditor "$claim_auditor" --auditor-sha256 "$claim_auditor_sha256" \
  > "$desktop/swift-recovery.json"

python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw" \
  --funding-cache "$claim_raw/params" --execute --host android --drop-call-submit \
  --verified-public-suffix \
  --auditor "$claim_auditor" --auditor-sha256 "$claim_auditor_sha256" \
  > "$desktop/android-recovery.json"

python3 -B scripts/proofs/replay-private-claim-receipts.py --raw "$claim_raw" \
  --funding-cache "$claim_raw/params" --execute --host cpp --drop-call-submit \
  --verified-public-suffix \
  --auditor "$claim_auditor" --auditor-sha256 "$claim_auditor_sha256" \
  --cpp-binary "$cpp_host" --cpp-binary-sha256 "$cpp_sha256" \
  --cpp-runtime "$cpp_runtime" --cpp-runtime-sha256 "$cpp_runtime_sha256" \
  > "$desktop/cpp-recovery.json"
```

`--verified-public-suffix` requires `--drop-call-submit`. It asks the
independent Rust auditor to verify the complete K9 proof and all 77 public
statement fields, including each single-field mutation check. The auditor
then fingerprints the 75 ordered operation fields after the two proof
binding fields. The report carries only the suffix arity and its domain-bound
SHA-256, not the field values. The fixed retained pin is arity 75 and
`0af16c3eae73e872694156ac19ba675f6b2597eb2ff884f30f7ef609719d0958`.
The [archived proof test](../../runtime/examples/sdk_private_claim_receipt_audit.rs)
checks this 75-field pin against its archived K9 claim. This pin summarizes
those operation fields. It does not establish equality of the full statement
or of proof-binding fields across hosts.

The checker accepts each recovery report through a repeatable
`--recovery-report` option. Use the matching `HOST-recovery-suffix` mode for a
report created with `--verified-public-suffix`, such as `swift-recovery-suffix`,
`android-recovery-suffix`, `cpp-recovery-suffix`, or `rust-recovery-suffix`.
The `HOST-recovery` mode expects a report without the suffix field.
Supply the mode, report path, report SHA-256,
auditor SHA-256, and each host binary pin. For example, append one option per
report to the ordinary mobile and desktop batch comparison.
Use `--require-all-public-suffixes` to require all four suffix reports,
one shared auditor digest and the archived 75-field digest.

```sh
python3 -B scripts/proofs/check-private-claim-receipt-batches.py \
  --mobile-receipts docs/development/private-claim-receipts-2026-12-26.json \
  --mobile-receipts-sha256 bfaa295d2edd6a19c1627302a61883c4cf3935971b6c415f8298f35c1eb07351 \
  --mobile-auditor-sha256 8ae5b31a679d9125cb3e3b7455583a0f79c2542d7958ba1e86f62490e9382874 \
  --mobile-binary-sha256 swiftRuntime=807062bdadbc3796152080134af7188e846608a03a87cb56702374963f340b90 \
  --mobile-binary-sha256 swiftTests=21c2d6186445445f1ceb733531e10029a43b499d67f983be6b871a131f4ce137 \
  --mobile-binary-sha256 androidAar=93760d67f3344e8d8cf01ec1b38aa4a5d8fb97c6a2c293eb3881b5c42ccfa9e4 \
  --mobile-binary-sha256 androidApk=24b0af08a775d607883619387a83d9ef99b278cb8e0c61257e095c2af093858c \
  --desktop-receipts docs/development/private-claim-desktop-receipts-2026-12-26.json \
  --desktop-receipts-sha256 b9817963fcd221eabdd3b30e9047d68d3d38745b4359d67131907be112eb8ddd \
  --desktop-auditor-sha256 8ae5b31a679d9125cb3e3b7455583a0f79c2542d7958ba1e86f62490e9382874 \
  --desktop-binary-sha256 rustTests=66f413a3ce37aa0aee47d5bdf0fafd4ff2d50662ddefc43595450109cc6901a4 \
  --desktop-binary-sha256 cppTests=d9376f352f296db4b9732a0854df60e24d60d448448a89053d81cfd9c2b21053 \
  --desktop-binary-sha256 cppRuntime=d2edd21b90236f30ed8ea42d5f2aab086c75cb82341f578822e45fa6069f93ce \
  --require-all-public-suffixes \
  --recovery-report rust-recovery-suffix "$desktop/rust-recovery.json" "$rust_report_sha256" \
    "$claim_auditor_sha256" "rustTests=$rust_sha256" \
  --recovery-report swift-recovery-suffix "$desktop/swift-recovery.json" "$swift_report_sha256" \
    "$claim_auditor_sha256" "swiftRuntime=$swift_runtime_sha256" "swiftTests=$swift_tests_sha256" \
  --recovery-report android-recovery-suffix "$desktop/android-recovery.json" "$android_report_sha256" \
    "$claim_auditor_sha256" "androidAar=$android_aar_sha256" "androidApk=$android_apk_sha256" \
  --recovery-report cpp-recovery-suffix "$desktop/cpp-recovery.json" "$cpp_report_sha256" \
    "$claim_auditor_sha256" "cppTests=$cpp_sha256" "cppRuntime=$cpp_runtime_sha256"
```

The recovery mode must match its host and suffix setting. The checker rejects
duplicate modes, crossed report types, changed report bytes, a changed suffix
pin, and reused receipt identities.
Choose fresh report and hash values from each run, and review the executable,
package, and auditor digests independently. Any report
created with these commands stays unverified until its bytes and binary pins
receive independent review and the batch checker accepts it.

## Offline report review

Retain the reviewed report, auditor, and SDK package digests independently. Use the matching checker mode and supply only the binary pins for those hosts. The following command checks the mobile pair.

```sh
python3 -B scripts/proofs/check-private-claim-receipt-report.py "$claim_report" \
  --mode both --sha256 "$claim_report_sha256" --auditor-sha256 "$claim_auditor_sha256" \
  --binary-sha256 "swiftRuntime=$claim_swift_runtime_sha256" \
  --binary-sha256 "swiftTests=$claim_swift_tests_sha256" \
  --binary-sha256 "androidAar=$claim_android_aar_sha256" \
  --binary-sha256 "androidApk=$claim_android_apk_sha256"
```

The [offline checker](../../scripts/proofs/check-private-claim-receipt-report.py) authenticates the retained bytes and checks the report's identity, receipt order, and pinned public state digests. The live auditor checks fresh inclusion and the submitted proof. It relies on the disposable node for canonical history and finality. Consensus verification, physical-device execution, process restart, and release approval remain outside this workflow.
