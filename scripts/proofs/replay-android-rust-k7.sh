#!/usr/bin/env bash
set -euo pipefail

claim=false
case "${1:-}" in
  "") collections=false; k7=true ;;
  --with-collections) collections=true; k7=true ;;
  --collections-only) collections=true; k7=false ;;
  --private-claim)
    [[ $# == 2 && ${2:-} =~ ^[0-9a-f]{64}$ ]] || {
      echo "usage: $0 --private-claim TRUSTED_MANIFEST_SHA256" >&2; exit 2;
    }
    claim=true; collections=false; k7=false
    manifest_sha=$2
    shift
    ;;
  *) echo "usage: $0 [--with-collections|--collections-only|--private-claim TRUSTED_MANIFEST_SHA256]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || { echo "unexpected arguments" >&2; exit 2; }

process_is_alive() {
  local running_pids
  running_pids="$(jobs -pr)"
  [[ $'\n'$running_pids$'\n' == *$'\n'$1$'\n'* ]]
}

wait_until_stopped() {
  local pid=$1 seconds=$2
  for ((elapsed = 0; elapsed < seconds; elapsed++)); do
    process_is_alive "$pid" || return 0
    sleep 1
  done
  ! process_is_alive "$pid"
}

run_bounded() {
  python3 - "$@" <<'PY'
import subprocess
import sys

try:
    result = subprocess.run(sys.argv[2:], timeout=int(sys.argv[1]))
except subprocess.TimeoutExpired:
    print(f"command timed out after {sys.argv[1]}s: {sys.argv[2]}", file=sys.stderr)
    raise SystemExit(124)
raise SystemExit(result.returncode)
PY
}

wait_for_device() {
  local seconds=$1 deadline state
  deadline=$((SECONDS + seconds))
  while ((SECONDS < deadline)); do
    if [[ -n ${emulator_pid:-} ]] && ! process_is_alive "$emulator_pid"; then
      wait "$emulator_pid" 2>/dev/null || true
      emulator_pid=
      echo "owned emulator exited before ADB reported $serial" >&2
      return 1
    fi
    if state="$(run_bounded 3 "$ADB" -s "$serial" get-state 2>>"$experiment/adb-readiness.log")"; then
      state="${state//$'\r'/}"
      [[ $state == device ]] && return 0
    fi
    sleep 1
  done
  echo "ADB device $serial did not become ready within ${seconds}s" >&2
  return 1
}

wait_for_boot() {
  local seconds=$1 deadline booted
  deadline=$((SECONDS + seconds))
  while ((SECONDS < deadline)); do
    if [[ -n ${emulator_pid:-} ]] && ! process_is_alive "$emulator_pid"; then
      wait "$emulator_pid" 2>/dev/null || true
      emulator_pid=
      echo "owned emulator exited before Android boot completed" >&2
      return 1
    fi
    if booted="$(run_bounded 3 "$ADB" -s "$serial" shell getprop sys.boot_completed 2>>"$experiment/adb-readiness.log")"; then
      booted="${booted//$'\r'/}"
      [[ $booted == 1 ]] && return 0
    fi
    sleep 2
  done
  echo "Android API 35 ARM64 emulator did not boot within ${seconds}s" >&2
  return 1
}

check_smoke_package_absent() {
  local package_list
  if ! package_list="$(run_bounded 10 "$ADB" -s "$serial" shell pm list packages org.noctium.sdk.tests)"; then
    echo "could not check whether the Noctium smoke package already exists" >&2
    return 1
  fi
  package_list="${package_list//$'\r'/}"
  if grep -Fxq 'package:org.noctium.sdk.tests' <<<"$package_list"; then
    echo "Noctium smoke package already exists on $serial; preserving emulator data" >&2
    return 1
  fi
  return 0
}

report_emulator_log() {
  if [[ -s ${experiment:-}/emulator.log ]]; then
    echo "emulator log (last 100 lines):" >&2
    tail -n 100 "$experiment/emulator.log" >&2
  fi
  if [[ -s ${experiment:-}/adb-readiness.log ]]; then
    echo "ADB readiness log (last 100 lines):" >&2
    tail -n 100 "$experiment/adb-readiness.log" >&2
  fi
}

repo="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$repo"
source "$repo/scripts/noctium-dev-env.sh"
shared="$NOCTIUM_CHECKOUT"
fixture="$shared/build/experiments/1657-k7/web"
sdk="$shared/build/toolchains/android-sdk"
ANDROID_SDK_ROOT="$sdk"
ANDROID_AVD_HOME="$sdk/avd"
ANDROID_NDK_HOME="$sdk/ndk/30.0.16248370"
KOTLIN_HOME="$shared/build/toolchains/android-kotlin-1.9.24/kotlinc"
JAVA_HOME="$shared/build/toolchains/android-jdk21/jdk-21.0.13.1+2/Contents/Home"
ADB="$sdk/platform-tools/adb"
ANDROID_EMULATOR="$sdk/emulator/emulator"
PATH="$JAVA_HOME/bin:$KOTLIN_HOME/bin:$sdk/platform-tools:$sdk/emulator:$PATH"
export ANDROID_SDK_ROOT ANDROID_AVD_HOME ANDROID_NDK_HOME KOTLIN_HOME JAVA_HOME ADB ANDROID_EMULATOR PATH

corpus="$shared/tests/fixtures/k7-rust-swift-corpus.json"
avd_name=noctium-api35-arm64
serial=emulator-5554
inputs=("$sdk/avd/$avd_name.ini" "$sdk/avd/$avd_name.avd/config.ini")
if $k7; then
  inputs+=("$fixture/target.json" "$fixture/srs" "$fixture/bundle/manifest.json" "$corpus")
fi
for required in "${inputs[@]}"; do
  [[ -f "$required" ]] || { echo "missing qualification input: $required" >&2; exit 2; }
done

mkdir -p "$shared/build/experiments"
experiment="$(mktemp -d "$shared/build/experiments/android-replay.XXXXXX")"
emulator_pid=
selected_avd=
installed=false
claim_fixture=
cleanup() {
  status=$?
  trap - EXIT INT TERM
  if [[ $installed == true ]]; then
    run_bounded 15 "$ADB" -s "$serial" uninstall org.noctium.sdk.tests >/dev/null 2>&1 || true
  fi
  if [[ -n $emulator_pid ]] && process_is_alive "$emulator_pid"; then
    if [[ $selected_avd == "$avd_name" ]]; then
      run_bounded 10 "$ADB" -s "$serial" emu kill >/dev/null 2>&1 || true
    fi
    if ! wait_until_stopped "$emulator_pid" 10; then
      echo "ADB did not stop owned emulator; sending TERM to PID $emulator_pid" >&2
      kill -TERM "$emulator_pid" 2>/dev/null || true
      if ! wait_until_stopped "$emulator_pid" 5; then
        echo "owned emulator did not stop after TERM; sending KILL to PID $emulator_pid" >&2
        kill -KILL "$emulator_pid" 2>/dev/null || true
      fi
    fi
    wait "$emulator_pid" 2>/dev/null || true
  fi
  if ((status != 0)); then report_emulator_log; fi
  if [[ -n $claim_fixture ]]; then rm -rf -- "$claim_fixture"; fi
  rm -rf "$experiment"
  exit "$status"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

host_plan="$repo/runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json"
if $claim; then
  fixture_name="${experiment##*/}-k9"
  bash scripts/zkir/prepare-private-claim-proof.sh --output-dir "$fixture_name" \
    --trusted-manifest-sha256 "$manifest_sha" >"$experiment/k9-summary.json"
  claim_fixture="$shared/build/experiments/$fixture_name"
fi
aar="$experiment/noctium-android.aar"
if ! bash "$repo/sdk/android/package.sh" "$aar" >"$experiment/aar-build.log" 2>&1; then
  cat "$experiment/aar-build.log" >&2
  exit 1
fi
aar_sha="$(shasum -a 256 "$aar" | awk '{print $1}')"
if $k7; then
  apk="$experiment/noctium-android-k7.apk"
  if ! bash "$repo/sdk/android/tests/package-smoke.sh" \
    "$aar" "$host_plan" "$apk" "$fixture" "$corpus" >"$experiment/apk-build.log" 2>&1; then
    cat "$experiment/apk-build.log" >&2
    exit 1
  fi
  manifest_sha="$(shasum -a 256 "$fixture/bundle/manifest.json" | awk '{print $1}')"
fi

if $claim; then
  apk="$experiment/noctium-android-k9.apk"
  bash sdk/android/tests/package-smoke.sh --private-claim "$aar" "$host_plan" "$apk" "$claim_fixture"
  "$sdk/build-tools/35.0.0/apksigner" verify "$apk"
fi

if $collections; then
  plan="$experiment/source/AndroidCollectionPages.inspect.impact.json"
  collection_apk="$experiment/noctium-collection-pages.apk"
  lake exe noctium compile sdk/android/tests/CollectionPages.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --output "$experiment/source"
  unset NOCTIUM_ANDROID_COLLECTION_EXPORT
  NOCTIUM_ANDROID_COLLECTION_PLAN="$plan" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test collection_reads \
      android_collection_snapshot_transitions -- --exact --ignored
  bash sdk/android/tests/package-smoke.sh --collection-pages "$aar" "$plan" "$collection_apk"
  python3 -B sdk/android/tests/check-android-aar.py "$aar"
  python3 -B sdk/android/tests/test_check_android_aar.py
  "$sdk/build-tools/35.0.0/apksigner" verify "$collection_apk"
  shasum -a 256 sdk/android/tests/CollectionPages.lean "$plan" \
    tests/fixtures/native-collection-pages/{empty,populated,removed}.state \
    sdk/android/tests/flags-{before,after}-overwrite.state \
    "$aar" "$collection_apk" "$ANDROID_EMULATOR" "$sdk/avd/$avd_name.avd/config.ini"
  unzip -p "$aar" jni/arm64-v8a/libnoctium_jni.so | shasum -a 256
fi

device_list="$(run_bounded 10 "$ADB" devices)"
device_state="$(awk -v selected="$serial" '$1 == selected {print $2}' <<<"$device_list")"
if [[ -z $device_state ]]; then
  "$ANDROID_EMULATOR" -avd "$avd_name" -port 5554 -no-window -no-audio \
    -no-snapshot-save >"$experiment/emulator.log" 2>&1 &
  emulator_pid=$!
elif [[ $device_state != device ]]; then
  echo "existing $serial is $device_state, leaving it untouched" >&2
  exit 1
fi
wait_for_device 90
wait_for_boot 180
selected_avd="$(run_bounded 10 "$ADB" -s "$serial" shell getprop ro.boot.qemu.avd_name)"
selected_avd="${selected_avd//$'\r'/}"
[[ $selected_avd == "$avd_name" ]] || { echo "unexpected emulator on $serial" >&2; exit 1; }
run_bounded 30 bash sdk/android/tests/check-smoke-emulator.sh "$serial"
check_smoke_package_absent

if $collections; then
  run_bounded 120 "$ADB" -s "$serial" install "$collection_apk"
  installed=true
  run_bounded 300 "$ADB" -s "$serial" shell am instrument -w -r \
    org.noctium.sdk.tests/.CollectionPagesSmoke | tee "$experiment/collections.log"
  grep -Fq 'NOCTIUM_ANDROID_COLLECTION_PAGES_PASS' "$experiment/collections.log"
  grep -Eq '^INSTRUMENTATION_CODE: -1[[:space:]]*$' "$experiment/collections.log"
  run_bounded 15 "$ADB" -s "$serial" uninstall org.noctium.sdk.tests
  check_smoke_package_absent
  installed=false
  if ! $k7; then exit 0; fi
fi

preflight=()
instrumentation=.WitnessSmoke
if $claim; then
  preflight=(--private-claim)
  instrumentation=.PrivateClaimSmoke
fi
if ! python3 -B "$repo/sdk/android/tests/check-smoke-proof.py" \
  ${preflight[@]+"${preflight[@]}"} "$serial" "$aar" "$apk" "$manifest_sha" \
  >"$experiment/android-preflight.json" 2>"$experiment/android-preflight.err"; then
  cat "$experiment/android-preflight.err" "$experiment/android-preflight.json" >&2
  exit 1
fi
if ! run_bounded 120 "$ADB" -s "$serial" install "$apk" >"$experiment/install.log" 2>&1; then
  cat "$experiment/install.log" >&2
  exit 1
fi
installed=true
if ! run_bounded 300 "$ADB" -s "$serial" shell am instrument -w -r \
  "org.noctium.sdk.tests/$instrumentation" >"$experiment/android-instrumentation.log" 2>&1; then
  cat "$experiment/android-instrumentation.log" >&2
  exit 1
fi

if $claim; then
  grep -Eq '^INSTRUMENTATION_CODE: -1[[:space:]]*$' "$experiment/android-instrumentation.log"
  grep -Ex "NOCTIUM_ANDROID_K9_CLAIM_PASS ${manifest_sha}[[:space:]]*" "$experiment/android-instrumentation.log"
  cat "$experiment/android-preflight.json"
  run_bounded 15 "$ADB" -s "$serial" uninstall org.noctium.sdk.tests
  check_smoke_package_absent
  installed=false
  exit 0
fi

python3 -I - "$experiment/android-instrumentation.log" "$experiment/android-report.json" <<'PY'
import json
import sys
from pathlib import Path

def unique(items):
    obj = dict(items)
    if len(items) != len(obj):
        raise SystemExit("duplicate Android evidence field")
    return obj

lines = Path(sys.argv[1]).read_text().splitlines()
reports = []
for line in lines:
    try:
        value = json.loads(line, object_pairs_hook=unique)
    except json.JSONDecodeError:
        continue
    if isinstance(value, dict) and "intent" in value:
        reports.append(value)
if len(reports) != 1:
    raise SystemExit(f"expected one Android proof report, found {len(reports)}")
codes = [line.strip() for line in lines if line.strip().startswith("INSTRUMENTATION_CODE:")]
if codes != ["INSTRUMENTATION_CODE: -1"]:
    raise SystemExit("Android instrumentation did not report success")
report = reports[0]
expected = {
    "message": "Noctium Android K7 authenticated witness proof passed",
    "operation": "TypedWitness.ScalarWitness.claim", "profile": "midnight-ledger-9-zkir-3.2.1",
    "k": 7, "result": "14", "resultUtf8Hex": "3134",
    "callbacks": ["cache", "cache", "lookup", "cache", "lookup"],
    "callbackValueBytesHex": ["31", "31", "3134", "31", "3134"],
}
if type(report.get("k")) is not int or any(report.get(key) != value for key, value in expected.items()):
    raise SystemExit("wrong Android K7 proof marker, operation or result")
replies = report.get("callbackReplyBytesHex")
if not isinstance(replies, list) or len(replies) != 5 or not all(bytes.fromhex(item) for item in replies):
    raise SystemExit("wrong Android callback count or missing reply")
if not all(report.get(field) is True for field in (
        "malformedReplyRejected", "crossedReplyRejected", "staleReplyRejected", "wrongTargetRejected")):
    raise SystemExit("Android K7 rejection check failed")
intent = report["intent"]
if (intent.get("status") != "proved" or intent.get("funded") is not False
        or intent.get("submitted") is not False or not intent.get("publicIntentHex")):
    raise SystemExit("expected an unfunded, unsubmitted Android proof")
Path(sys.argv[2]).write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
PY

export NOCTIUM_WITNESS_PUBLIC_BUNDLE="$fixture/bundle"
export NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256="$manifest_sha"
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS="$fixture/srs"
NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256="$(shasum -a 256 "$fixture/srs" | awk '{print $1}')"
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256
export NOCTIUM_SWIFT_RUST_CORPUS="$corpus"
export NOCTIUM_SWIFT_RUST_REPORT="$experiment/android-report.json"
cargo +1.100.0 test --locked --manifest-path "$repo/runtime/Cargo.toml" \
  --no-default-features --features zkir-321 --test witness_execution_public \
  packaged_swift_and_rust_verify_one_scalar_witness_statement \
  -- --ignored --exact --nocapture >"$experiment/rust-reference.log" 2>&1 || {
    cat "$experiment/rust-reference.log" >&2
    exit 1
  }

python3 -I - "$experiment" "$shared" "$repo" "$aar_sha" <<'PY'
import hashlib
import json
import os
import re
import sys
import zipfile
from pathlib import Path

def unique(items):
    obj = dict(items)
    if len(items) != len(obj):
        raise SystemExit("duplicate K7 evidence field")
    return obj

experiment = Path(sys.argv[1])
shared = Path(sys.argv[2])
repo = Path(sys.argv[3])
report = json.loads((experiment / "android-report.json").read_text(), object_pairs_hook=unique)
preflight = json.loads((experiment / "android-preflight.json").read_text(), object_pairs_hook=unique)
rust_log = (experiment / "rust-reference.log").read_text()
summaries = []
for line in rust_log.splitlines():
    try:
        value = json.loads(line, object_pairs_hook=unique)
    except json.JSONDecodeError:
        continue
    if isinstance(value, dict) and "matchingTranscriptFields" in value:
        summaries.append(value)
if len(summaries) != 1:
    raise SystemExit(f"expected one Rust cross-host summary, found {len(summaries)}")
rust = summaries[0]
if rust["result"] != report["result"] or rust["callbacks"] != report["callbacks"]:
    raise SystemExit("different Rust and Android results or callbacks")
counts = {"publicStatementFields": 22, "matchingTranscriptFields": 20, "individuallyCrossedHeadersRejected": 2}
if any(type(rust.get(k)) is not int or rust[k] != n for k, n in counts.items()):
    raise SystemExit("unexpected K7 statement comparison")
if not all(rust.get(field) is True for field in (
        "rustStaleReplyRejected", "hostReportedStaleReplyRejected", "crossedReplyRejected",
        "mismatchedBundleRejected", "crossedStatementRejected")):
    raise SystemExit("missing Android or Rust K7 refusal")

fixture = shared / "build/experiments/1657-k7/web"
files = {
    "source": repo / "tests/WitnessSource.lean",
    "bundleManifest": fixture / "bundle/manifest.json",
    "profile": fixture / "bundle/profile/target.json",
    "impactPlan": fixture / "bundle/plan/entrypoint.impact.json",
    "circuit": fixture / "bundle/circuit/entrypoint.zkir",
    "witnessBinding": fixture / "bundle/witness/entrypoint.binding.json",
    "witnessControl": fixture / "bundle/witness/entrypoint.control.json",
    "proofParameters": fixture / "srs",
    "verifierKey": fixture / "bundle/keys/entrypoint.verifier",
    "replayCorpus": shared / "tests/fixtures/k7-rust-swift-corpus.json",
    "hostControlPlan": repo / "runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json",
}
def digest(value):
    if isinstance(value, Path):
        value = value.read_bytes()
    return hashlib.sha256(value).hexdigest()

hashes = {name: digest(value) for name, value in files.items()}
artifacts = preflight["artifacts"]
intent_pin = digest(bytes.fromhex(report["intent"]["publicIntentHex"]))
if not (intent_pin == report["intent"]["publicIntentSha256"] == rust["swiftIntentSha256"]
        and re.fullmatch("[0-9a-f]{64}", rust["rustIntentSha256"]) and rust["rustIntentSha256"] != intent_pin
        and hashes["bundleManifest"] == artifacts["manifestSha256"] == rust["bundleManifestSha256"]
        and hashes["proofParameters"] == artifacts["proofParametersSha256"] == rust["proofParametersSha256"]
        and hashes["circuit"] == artifacts["circuitSha256"] and hashes["profile"] == artifacts["profileSha256"]
        and report["attemptId"] == json.loads(files["replayCorpus"].read_bytes())["hostContext"]["attemptId"]):
    raise SystemExit("crossed Android, Rust or preflight inputs")
aar = experiment / "noctium-android.aar"
apk = experiment / "noctium-android-k7.apk"
with zipfile.ZipFile(aar) as archive:
    jni_hash = digest(archive.read("jni/arm64-v8a/libnoctium_jni.so"))
    assert jni_hash == preflight["artifacts"]["jniSha256"]
assert digest(aar) == preflight["artifacts"]["aarSha256"] == sys.argv[4]
assert digest(apk) == preflight["artifacts"]["apkSha256"]
assert report["profile"] == preflight["artifacts"]["profile"]
assert report["operation"] == preflight["artifacts"]["operation"]
assert hashes["hostControlPlan"] == preflight["artifacts"]["hostPlanSha256"]

for command in ("install", "instrument"):
    preflight.pop(command, None)
preflight["emulatorBinarySha256"] = digest(Path(os.environ["ANDROID_EMULATOR"]))
avd = shared / "build/toolchains/android-sdk/avd/noctium-api35-arm64.avd/config.ini"
preflight["avdConfigSha256"] = digest(avd)
runtime_lock = repo / "runtime/Cargo.lock"
rust_test = repo / "runtime/tests/witness_execution_public.rs"
preflight["rustRuntimeLockSha256"] = digest(runtime_lock)
preflight["rustCrossHostTestSha256"] = digest(rust_test)
shared_hashes = {key: value for key, value in hashes.items() if key != "hostControlPlan"}
android_hashes = dict(shared_hashes)
android_hashes.update(hostControlPlan=hashes["hostControlPlan"], aarSha256=digest(aar),
                      apkSha256=digest(apk), jniLibrarySha256=jni_hash)
rust_hashes = dict(shared_hashes)
rust_hashes.update(runtimeCargoLockSha256=digest(runtime_lock),
                   crossHostTestSha256=digest(rust_test))
evidence = {
    "status": "passed",
    "operation": report["operation"],
    "profile": report["profile"],
    "k": report["k"],
    "attemptId": report["attemptId"],
    "typedCallbacks": report["callbacks"],
    "callbackValueBytesHex": report["callbackValueBytesHex"],
    "callbackReplySha256": [digest(bytes.fromhex(item)) for item in report["callbackReplyBytesHex"]],
    "result": report["result"],
    "resultUtf8Hex": report["resultUtf8Hex"],
    "androidPublicIntentSha256": report["intent"]["publicIntentSha256"],
    "rustPublicIntentSha256": rust["rustIntentSha256"],
    "androidAcceptedByRustVerifier": True,
    "rustGeneratedProofAccepted": True,
    "matchingPublicTranscriptFields": rust["matchingTranscriptFields"],
    "publicStatementFields": rust["publicStatementFields"],
    "individuallyCrossedHeadersRejected": rust["individuallyCrossedHeadersRejected"],
    "malformedReplyRejected": report["malformedReplyRejected"],
    "crossedReplyRejected": report["crossedReplyRejected"],
    "staleReplyRejected": report["staleReplyRejected"],
    "rustStaleReplyRejected": rust["rustStaleReplyRejected"],
    "wrongTargetRejected": report["wrongTargetRejected"],
    "funded": report["intent"]["funded"],
    "submitted": report["intent"]["submitted"],
    "emulator": preflight,
    "artifactSha256": {
        "sharedProofInputs": shared_hashes,
        "android": android_hashes,
        "rust": rust_hashes,
    },
}
(experiment / "summary.json").write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n")
PY

cat "$experiment/summary.json"
