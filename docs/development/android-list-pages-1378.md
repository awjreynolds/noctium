# Android authenticated List pages, #1378

The packaged Android SDK now exposes the native `noctium_ledger_collection_page`
ABI through `LedgerSnapshot.collectionPage` and a decoded `listPage` helper. JNI
borrows bounded request, plan, and state buffers, releases them after the native
call, then copies and frees the native result token.

The replay used a plan generated from
[`CollectionPages.lean`](../../sdk/android/tests/CollectionPages.lean). Its
three state declarations match the retained public empty and populated tagged
snapshot fixtures. The snapshots are synthetic test data, not finalized ledger
state. The hashes pin the exact bytes consumed by the emulator. They do not
establish chain provenance.

## Result

The signed APK passed on AVD `noctium-api35-arm64`, serial `emulator-5554`,
Android API 35, ABI `arm64-v8a`, emulator 37.3.10.0. Instrumentation returned
code `-1` and `NOCTIUM_ANDROID_COLLECTION_PAGES_PASS`.

The test read an empty List, then read `["11", "22"]` followed by `["33"]`
using the returned offset `2`. It rejected a changed state digest, different
plan bytes under the source plan digest, and a plan pinned to an invalid profile.
Each native rejection returned `INVALID_ARGUMENT` status `1`.

| Input or output | SHA-256 |
| --- | --- |
| Lean source | `0c6949f2ef5824683542d7be9b48c4995862ccfc229b24a17d871cf9af9800cf` |
| Generated `AndroidCollectionPages.inspect` plan | `cfb83447d09668cbce212083a83fdbe921a7694766de1f96ea3f0a340fbfd342` |
| Empty tagged snapshot | `dcaddae632fe51a9cf078590bc57684fd9d2031d5692ee8c4d5a9a9fb09c7998` |
| Populated tagged snapshot | `93cac1198dfeb5849e9f9e648a8cbff029080ec8625143db93c01651dadfd965` |
| Default ARM64 AAR | `c402d4b3da30de3a334ebc2d0408a6ebdecf36b1a2e1af15ca9d2da0bf75cbde` |
| Signed smoke APK | `76772ac12262d47e52d09537219e63d97231b4b657db1768462abd2454fb6937` |

## Replay

Run the emulator in Terminal A and leave it running. First check `adb devices`
and confirm `emulator-5554` is unused. Terminal A pins port 5554, which gives
this run serial `emulator-5554`. Run the remaining commands from Terminal B in
the repository worktree. They wait for that serial to finish booting. The trap
uninstalls the app only after this run installs it, stops the selected emulator,
and removes the scratch directory.

```sh
CANONICAL_ROOT="$(cd "$(git rev-parse --path-format=absolute --git-common-dir)/.." && pwd)"
export ANDROID_SDK_ROOT="$CANONICAL_ROOT/build/toolchains/android-sdk"
export ANDROID_AVD_HOME="$ANDROID_SDK_ROOT/avd"
ADB="$ANDROID_SDK_ROOT/platform-tools/adb"
if "$ADB" devices | awk '$1 == "emulator-5554" { found=1 } END { exit !found }'; then
  echo "emulator-5554 is already in use" >&2
  exit 1
fi

"$ANDROID_SDK_ROOT/emulator/emulator" -avd noctium-api35-arm64 -port 5554 -no-window -no-audio \
  -no-snapshot -no-snapshot-save -no-boot-anim
```

Run this block in Terminal B. The child shell runs cleanup on exit.

```sh
bash <<'ANDROID_LIST_REPLAY'
set -euo pipefail
CANONICAL_ROOT="$(cd "$(git rev-parse --path-format=absolute --git-common-dir)/.." && pwd)"
export ANDROID_SDK_ROOT="$CANONICAL_ROOT/build/toolchains/android-sdk"
export ANDROID_AVD_HOME="$ANDROID_SDK_ROOT/avd"
export ANDROID_NDK_HOME="$ANDROID_SDK_ROOT/ndk/30.0.16248370"
export JAVA_HOME="$CANONICAL_ROOT/build/toolchains/android-jdk21/jdk-21.0.13.1+2/Contents/Home"
export KOTLIN_HOME="$CANONICAL_ROOT/build/toolchains/android-kotlin-1.9.24/kotlinc"
export PATH="$JAVA_HOME/bin:$KOTLIN_HOME/bin:$ANDROID_SDK_ROOT/emulator:$ANDROID_SDK_ROOT/platform-tools:$PATH"
export ADB="$ANDROID_SDK_ROOT/platform-tools/adb"
mkdir -p build/experiments
OUT="$(mktemp -d "$PWD/build/experiments/android-list-pages-1378.XXXXXX")"
SERIAL=emulator-5554
INSTALLED=false
cleanup() {
  if [[ "$INSTALLED" == true ]]; then
    "$ADB" -s "$SERIAL" uninstall org.noctium.sdk.tests >/dev/null 2>&1 || true
  fi
  if [[ -n "$SERIAL" ]]; then
    "$ADB" -s "$SERIAL" emu kill >/dev/null 2>&1 || true
  fi
  rm -rf -- "$OUT"
}
trap cleanup EXIT
"$ADB" -s "$SERIAL" wait-for-device
BOOT=0
for attempt in {1..120}; do
  BOOT="$("$ADB" -s "$SERIAL" shell getprop sys.boot_completed | tr -d '\r')"
  [[ "$BOOT" == 1 ]] && break
  sleep 1
done
test "$BOOT" = 1

lake exe noctium compile sdk/android/tests/CollectionPages.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$OUT/source"
bash sdk/android/package.sh \
  "$OUT/noctium-android.aar"
bash sdk/android/tests/package-smoke.sh --collection-pages \
  "$OUT/noctium-android.aar" \
  "$OUT/source/AndroidCollectionPages.inspect.impact.json" \
  "$OUT/noctium-collection-pages.apk"
python3 sdk/android/tests/check-android-aar.py "$OUT/noctium-android.aar"
"$ANDROID_SDK_ROOT/build-tools/35.0.0/apksigner" verify "$OUT/noctium-collection-pages.apk"
shasum -a 256 sdk/android/tests/CollectionPages.lean \
  "$OUT/source/AndroidCollectionPages.inspect.impact.json" \
  tests/fixtures/native-collection-pages/empty.state \
  tests/fixtures/native-collection-pages/populated.state \
  "$OUT/noctium-android.aar" "$OUT/noctium-collection-pages.apk"
bash sdk/android/tests/check-smoke-emulator.sh "$SERIAL"
"$ADB" -s "$SERIAL" install "$OUT/noctium-collection-pages.apk"
INSTALLED=true
set -o pipefail
"$ADB" -s "$SERIAL" shell am instrument -w -r \
  org.noctium.sdk.tests/.CollectionPagesSmoke | tee "$OUT/instrumentation.log"
rg -q 'INSTRUMENTATION_CODE: -1' "$OUT/instrumentation.log"
rg -q 'NOCTIUM_ANDROID_COLLECTION_PAGES_PASS' "$OUT/instrumentation.log"
ANDROID_LIST_REPLAY
```

The source and fixture hashes live in
[`collection-pages-fixture.json`](../../sdk/android/tests/collection-pages-fixture.json).
The package script verifies those pins before adding the files to the APK.
