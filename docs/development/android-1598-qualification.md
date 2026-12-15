# Android API 35 ARM64 qualification

The Noctium Android SDK passed a local K7 authenticated witness proof on an
Android 15, API 35, `arm64-v8a` AOSP emulator. The emulator used the Pixel 7a
profile and was named `noctium-api35-arm64`. The APK installed and ran through
instrumentation, which reported `Noctium Android K7 authenticated witness proof
passed`. The APK was uninstalled and the emulator was stopped. The AVD and SDK
remain available for reuse.

## Reproduce

Use Android SDK Platform 35, Build Tools 35.0.0, Emulator 37.3.10, NDK
30.0.16248370, Rust 1.100.0 with `aarch64-linux-android`, and an AOSP API 35
ARM64 AVD named `noctium-api35-arm64`. Start it in a separate terminal with
`emulator -avd noctium-api35-arm64`, then select its serial from the output of
`adb devices -l`. The AVD files live at
`$REPO_ROOT/build/toolchains/android-sdk/avd`.
The package script must use the shared Cargo target directory so parallel
worktrees reuse one build cache.

Compile `tests/WitnessSource.lean` for the pinned K7 control target. The
authenticated public proof fixture must contain its `bundle/`, K7 parameters
in `srs`, and pinned `target.json`. Set the SDK variables for the local
install, and set Cargo to the canonical shared target directory. Run these
commands from the repository root with a fresh output directory:

See [typed witness qualification](typed-witness-qualification.md) for the K7
fixture workflow.

```sh
export REPO_ROOT="$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")"
export ANDROID_SDK_ROOT="$REPO_ROOT/build/toolchains/android-sdk"
export ANDROID_AVD_HOME="$ANDROID_SDK_ROOT/avd"
export ANDROID_NDK_HOME="$ANDROID_SDK_ROOT/ndk/30.0.16248370"
export KOTLIN_HOME=/path/to/kotlin
export CARGO_TARGET_DIR="$REPO_ROOT/runtime/target"
export CARGO_HOME="$REPO_ROOT/build/toolchains/cargo"
export RUSTUP_HOME="$REPO_ROOT/build/toolchains/rustup"
export PATH="$ANDROID_SDK_ROOT/emulator:$ANDROID_SDK_ROOT/platform-tools:$CARGO_HOME/bin:$PATH"
mkdir -p "$REPO_ROOT/build/experiments/android-1598/replay"
emulator -avd noctium-api35-arm64 \
  > "$REPO_ROOT/build/experiments/android-1598/replay/emulator.log" 2>&1 &
adb devices -l
export ANDROID_SERIAL=emulator-5554 # Use the serial listed above.
adb -s "$ANDROID_SERIAL" wait-for-device
lake exe noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit control --output "$REPO_ROOT/build/experiments/android-1598/replay/plans"
bash sdk/android/package.sh "$REPO_ROOT/build/experiments/android-1598/replay/noctium-android.aar"
bash sdk/android/tests/package-smoke.sh \
  "$REPO_ROOT/build/experiments/android-1598/replay/noctium-android.aar" \
  "$REPO_ROOT/build/experiments/android-1598/replay/plans/TypedWitness.scalarHost.control.json" \
  "$REPO_ROOT/build/experiments/android-1598/replay/noctium-smoke.apk" \
  "$REPO_ROOT/build/experiments/1657-k7/web"
adb -s "$ANDROID_SERIAL" install -r "$REPO_ROOT/build/experiments/android-1598/replay/noctium-smoke.apk"
adb -s "$ANDROID_SERIAL" shell am instrument -w -r org.noctium.sdk.tests/.WitnessSmoke
```

The package script supports macOS Bash 3.2 and handles an empty optional
compiler flag array. The focused smoke checks the authenticated K7 witness
proof on the emulator.

## Recorded artifacts and terms

| Artifact | SHA-256 |
| --- | --- |
| Android AAR | `bfd58037fff4bf931009301d18481ccb7c90f64d7ad6919b1d44b0aa153945fb` |
| Smoke APK | `71ec05c18dd439703ec223d48ae649eddd56396550a6b2e4971241424f2fd066` |

An initial blanket SDK manager command accepted all eight license prompts.
The eight local acceptance markers were removed. After the user explicitly
authorized the January 16, 2019 SDK manager agreement, an interactive run
accepted only `android-sdk-license` and declined the other seven families.
The final SDK directory has only the `android-sdk-license` marker. The separate
Google APIs image and its license were not used. The default AOSP image was
sufficient for this test.

This result covers the API 35 ARM64 AOSP emulator path. Google APIs images,
other API levels, and physical devices remain untested. The local package list,
license acceptance record, and full qualification logs are under
`build/experiments/android-1598/`.
