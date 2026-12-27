# Android API 35 ARM64 qualification

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

This page gives the replay of the Android SDK on an emulator and what the replay
checks. No record of a run on Ledger 10 and ZKIR 4 is in the repository yet.

## Host

Use Android SDK Platform 35, Build Tools 35.0.0, Emulator 37.3.10, NDK
30.0.16248370, Kotlin 1.9.24, JDK 21.0.13.1+2, Rust 1.100.0 with
`aarch64-linux-android`, and an AOSP API 35 ARM64 AVD named `noctium-api35-arm64`.
The [runner](../../scripts/proofs/replay-android-rust-k7.sh) reads these tools
and the AVD from `build/toolchains` in the main checkout.


## Replay

The runner has three modes. Each builds a fresh AAR and APK and runs the APK on
the emulator.

| Mode | What runs on the emulator |
| --- | --- |
| No option | The typed witness proof. Rust then verifies it and [compares it with its own proof](android-rust-k7-replay-1663.md) |
| `--collections-only` | The [List](android-list-pages-1378.md), [Map](android-map-pages-1379.md) and [Set](android-set-pages-1380.md) pages |
| `--private-claim DIRECTORY` | The [PrivateClaim proof](#k9-privateclaim-proof-on-android) |

```bash
bash scripts/proofs/replay-android-rust-k7.sh
bash scripts/proofs/replay-android-rust-k7.sh --collections-only
```

The runner uses serial `emulator-5554`. It stops when another AVD runs there or when
the test app is already installed. On exit it removes the test app and its temporary
files, and stops the emulator only if it started it.

## Refusals

The [collection smoke test](../../sdk/android/tests/CollectionPagesSmoke.kt) first
makes each refused call with its valid input. For List, Set and Map pages it
changes the snapshot digest, the plan bytes, the target name, the target profile name,
and both names together. It also checks the Map offset and layout and a truncated Set
snapshot.

The [witness smoke test](../../sdk/android/tests/WitnessSmoke.kt) refuses a descriptor
with another profile, a changed control plan and an untrusted bundle manifest with
status 1.

The emulator has only the selected ABI. The
[offline checker tests](../../sdk/android/tests/test_check_smoke_proof.py) cover a
device or library with the wrong ABI. They use synthetic packages and a simulated ADB
device.

```bash
python3 -B sdk/android/tests/test_check_smoke_proof.py
```

## K9 PrivateClaim proof on Android

The [test](../../sdk/android/tests/PrivateClaimSmoke.kt) generates a proof for the
public [PrivateClaim fixture](../../scripts/zkir/claim-config.mjs) on the emulator.
The claim takes explicit inputs and no typed witness callback. The test submits no
transaction.

The [fixture tool](../../sdk/typescript/test/prepare-qualification.py)
compiles the claim, makes its keys and refuses a circuit or a bundle
manifest that differs from its reviewed pins. It needs the packages of
`scripts/zkir`, the pinned ZKIR 4.0.0-rc.2 command and Midnight's public
parameters from `scripts/localnet10/stack.mjs params`.

```bash
npm ci --ignore-scripts --prefix scripts/zkir
python3 -B sdk/typescript/test/prepare-qualification.py --private-claim \
  --compiler .lake/build/bin/noctium --bundler runtime/target/debug/noctium-bundle \
  --zkir "$ZKIR" --parameters build/experiments/l10/params build/experiments/private-claim
bash scripts/proofs/replay-android-rust-k7.sh --private-claim build/experiments/private-claim
```

## Limits

The replay covers one AOSP emulator image. It covers no Google APIs image, no other API
level and no physical device.
