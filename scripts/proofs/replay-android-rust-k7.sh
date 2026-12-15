#!/usr/bin/env bash
set -euo pipefail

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
  local seconds=$1
  shift
  "$@" &
  local command_pid=$!
  for ((elapsed = 0; elapsed < seconds; elapsed++)); do
    if ! process_is_alive "$command_pid"; then
      wait "$command_pid"
      return $?
    fi
    sleep 1
  done
  if ! process_is_alive "$command_pid"; then
    wait "$command_pid"
    return $?
  fi

  kill -TERM "$command_pid" 2>/dev/null || true
  wait_until_stopped "$command_pid" 2 || true
  if process_is_alive "$command_pid"; then
    kill -KILL "$command_pid" 2>/dev/null || true
  fi
  wait "$command_pid" 2>/dev/null || true
  echo "command timed out after ${seconds}s: $*" >&2
  return 124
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
for required in "$fixture/target.json" "$fixture/srs" "$fixture/bundle/manifest.json" \
  "$corpus" "$sdk/avd/$avd_name.ini" "$sdk/avd/$avd_name.avd/config.ini"; do
  [[ -f "$required" ]] || { echo "missing qualification input: $required" >&2; exit 2; }
done

experiment="$(mktemp -d "$shared/build/experiments/android-1663.XXXXXX")"
emulator_pid=
installed=false
cleanup() {
  status=$?
  trap - EXIT INT TERM
  if [[ $installed == true ]]; then
    run_bounded 15 "$ADB" -s "$serial" uninstall org.noctium.sdk.tests >/dev/null 2>&1 || true
  fi
  if [[ -n $emulator_pid ]]; then
    run_bounded 10 "$ADB" -s "$serial" emu kill >/dev/null 2>&1 || true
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
  rm -rf "$experiment"
  exit "$status"
}
trap cleanup EXIT INT TERM

host_plan="$repo/runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json"
aar="$shared/build/experiments/android-1598/noctium-android.aar"
[[ "$(shasum -a 256 "$aar" | awk '{print $1}')" == \
  bfd58037fff4bf931009301d18481ccb7c90f64d7ad6919b1d44b0aa153945fb ]] || {
  echo "Android API 35 qualification AAR does not match its recorded SHA-256" >&2
  exit 1
}
apk="$experiment/noctium-android-k7.apk"
if ! bash "$repo/sdk/android/tests/package-smoke.sh" \
  "$aar" "$host_plan" "$apk" "$fixture" "$corpus" >"$experiment/apk-build.log" 2>&1; then
  cat "$experiment/apk-build.log" >&2
  exit 1
fi
manifest_sha="$(shasum -a 256 "$fixture/bundle/manifest.json" | awk '{print $1}')"

if ! device_list="$(run_bounded 10 "$ADB" devices)"; then
  echo "ADB devices query failed" >&2
  exit 1
fi
connected="$(awk -v selected="$serial" '$1 == selected && $2 == "device" {print $1}' <<<"$device_list")"
if [[ -z $connected ]]; then
  "$ANDROID_EMULATOR" -avd "$avd_name" -port 5554 -no-window -no-audio \
    -no-snapshot-save >"$experiment/emulator.log" 2>&1 &
  emulator_pid=$!
else
  if ! running_avd="$(run_bounded 10 "$ADB" -s "$serial" shell getprop ro.boot.qemu.avd_name)"; then
    echo "could not identify existing emulator $serial" >&2
    exit 1
  fi
  running_avd="${running_avd//$'\r'/}"
  [[ $running_avd == "$avd_name" ]] || {
    echo "emulator-5554 is running $running_avd, expected $avd_name" >&2
    exit 1
  }
fi
wait_for_device 60
wait_for_boot 180
check_smoke_package_absent

if ! python3 "$repo/sdk/android/tests/check-smoke-proof.py" "$serial" "$aar" "$apk" "$manifest_sha" \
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
  org.noctium.sdk.tests/.WitnessSmoke >"$experiment/android-instrumentation.log" 2>&1; then
  cat "$experiment/android-instrumentation.log" >&2
  exit 1
fi

python3 - "$experiment/android-instrumentation.log" "$experiment/android-report.json" <<'PY'
import json
import sys
from pathlib import Path

lines = Path(sys.argv[1]).read_text().splitlines()
reports = []
for line in lines:
    try:
        value = json.loads(line)
    except json.JSONDecodeError:
        continue
    if isinstance(value, dict) and "publicIntentHex" in value.get("intent", {}):
        reports.append(value)
if len(reports) != 1:
    print(Path(sys.argv[1]).read_text(), file=sys.stderr)
    raise SystemExit(f"expected one Android proof report, found {len(reports)}")
if not any("INSTRUMENTATION_CODE: -1" in line for line in lines):
    print(Path(sys.argv[1]).read_text(), file=sys.stderr)
    raise SystemExit("Android instrumentation did not report success")
report = reports[0]
assert report["message"] == "Noctium Android K7 authenticated witness proof passed"
assert report["operation"] == "TypedWitness.ScalarWitness.claim"
assert report["profile"] == "midnight-ledger-9-zkir-3.2.1" and report["k"] == 7
assert report["result"] == "14" and report["resultUtf8Hex"] == "3134"
assert report["callbacks"] == ["cache", "cache", "lookup", "cache", "lookup"]
assert report["callbackValueBytesHex"] == ["31", "31", "3134", "31", "3134"]
assert len(report["callbackReplyBytesHex"]) == 5
assert report["malformedReplyRejected"] and report["crossedReplyRejected"] and report["wrongTargetRejected"]
assert report["intent"]["status"] == "proved"
assert report["intent"]["funded"] is False and report["intent"]["submitted"] is False
Path(sys.argv[2]).write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
PY

export NOCTIUM_WITNESS_PUBLIC_BUNDLE="$fixture/bundle"
export NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256="$manifest_sha"
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS="$fixture/srs"
export NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256="$(shasum -a 256 "$fixture/srs" | awk '{print $1}')"
export NOCTIUM_SWIFT_RUST_CORPUS="$corpus"
export NOCTIUM_SWIFT_RUST_REPORT="$experiment/android-report.json"
cargo +1.100.0 test --locked --manifest-path "$repo/runtime/Cargo.toml" \
  --no-default-features --features zkir-321 --test witness_execution_public \
  packaged_swift_and_rust_verify_one_scalar_witness_statement \
  -- --ignored --exact --nocapture >"$experiment/rust-reference.log" 2>&1 || {
    cat "$experiment/rust-reference.log" >&2
    exit 1
  }

python3 - "$experiment" "$shared" "$repo" <<'PY'
import hashlib
import json
import os
import sys
import zipfile
from pathlib import Path

experiment = Path(sys.argv[1])
shared = Path(sys.argv[2])
repo = Path(sys.argv[3])
report = json.loads((experiment / "android-report.json").read_text())
preflight = json.loads((experiment / "android-preflight.json").read_text())
rust_log = (experiment / "rust-reference.log").read_text()
summaries = []
for line in rust_log.splitlines():
    try:
        value = json.loads(line)
    except json.JSONDecodeError:
        continue
    if isinstance(value, dict) and "matchingTranscriptFields" in value:
        summaries.append(value)
assert len(summaries) == 1, f"expected Rust cross-host summary, found {len(summaries)}"
rust = summaries[0]
assert rust["result"] == report["result"]
assert rust["callbacks"] == report["callbacks"]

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
aar = shared / "build/experiments/android-1598/noctium-android.aar"
apk = experiment / "noctium-android-k7.apk"
with zipfile.ZipFile(aar) as archive:
    jni_hash = digest(archive.read("jni/arm64-v8a/libnoctium_jni.so"))
    assert jni_hash == preflight["artifacts"]["jniSha256"]
assert digest(aar) == preflight["artifacts"]["aarSha256"]
assert digest(apk) == preflight["artifacts"]["apkSha256"]
assert report["intent"]["publicIntentSha256"] == digest(bytes.fromhex(report["intent"]["publicIntentHex"]))
assert report["profile"] == preflight["artifacts"]["profile"]
assert report["operation"] == preflight["artifacts"]["operation"]
assert hashes["hostControlPlan"] == preflight["artifacts"]["hostPlanSha256"]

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
    "androidAcceptedByRustVerifier": True,
    "rustGeneratedProofAccepted": True,
    "matchingPublicTranscriptFields": rust["matchingTranscriptFields"],
    "publicStatementFields": rust["publicStatementFields"],
    "malformedReplyRejected": report["malformedReplyRejected"],
    "crossedReplyRejected": report["crossedReplyRejected"],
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
