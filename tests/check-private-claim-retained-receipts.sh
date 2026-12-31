#!/usr/bin/env bash
# Needs an independently reviewed R9d-deployment ledger record matching the retained K9 deployment.
set -euo pipefail
if (( $# )); then
  printf '%s\n' 'Usage: check-private-claim-retained-receipts.sh' >&2
  exit 2
fi
cd "$(dirname "$0")/.."

deployment_pin=$(python3 -B -c 'import runpy; print(runpy.run_path("scripts/record_pins.py")["claim_pins"]()["private-claim-current"])')
batch_args=()
join_claim_receipts() {
  local mode=$1
  shift
  python3 -B scripts/proofs/check-private-claim-evidence-join.py --receipt-mode "$mode" "$@" \
    --offline-proofs docs/development/private-claim-hosts-all-2026-12-26.json \
    --offline-proofs-sha256 1acb184d2a938ee383b9c5a7829dd00248c3e7932ccf5567bf4af4cdbb3da895 \
    --proof-mode all \
    --proof-android-aar-sha256 e720e76c29650821ccd8d7c669edcd95aefda6f52ed6bd34450b060daf0018e5 \
    --proof-cpp-library-sha256 d2edd21b90236f30ed8ea42d5f2aab086c75cb82341f578822e45fa6069f93ce \
    --deployment-evidence tests/private-claim-current.json \
    --deployment-evidence-sha256 "$deployment_pin"
}

compare_claim_receipts() {
  local batch=$1 mode=$2 option value
  shift 2
  local args=("$@")
  while (( $# )); do
    option=$1
    value=$2
    batch_args+=("--${batch}-${option#--}" "$value")
    shift 2
  done
  join_claim_receipts "$mode" "${args[@]}"
}

compare_claim_receipts mobile both \
  --receipts "docs/development/private-claim-receipts-2026-12-26.json" --receipts-sha256 "bfaa295d2edd6a19c1627302a61883c4cf3935971b6c415f8298f35c1eb07351" \
  --auditor-sha256 "8ae5b31a679d9125cb3e3b7455583a0f79c2542d7958ba1e86f62490e9382874" \
  --binary-sha256 "swiftRuntime=807062bdadbc3796152080134af7188e846608a03a87cb56702374963f340b90" \
  --binary-sha256 "swiftTests=21c2d6186445445f1ceb733531e10029a43b499d67f983be6b871a131f4ce137" \
  --binary-sha256 "androidAar=93760d67f3344e8d8cf01ec1b38aa4a5d8fb97c6a2c293eb3881b5c42ccfa9e4" \
  --binary-sha256 "androidApk=24b0af08a775d607883619387a83d9ef99b278cb8e0c61257e095c2af093858c"

compare_claim_receipts desktop rust-cpp \
  --receipts docs/development/private-claim-desktop-receipts-2026-12-26.json --receipts-sha256 b9817963fcd221eabdd3b30e9047d68d3d38745b4359d67131907be112eb8ddd \
  --auditor-sha256 8ae5b31a679d9125cb3e3b7455583a0f79c2542d7958ba1e86f62490e9382874 \
  --binary-sha256 rustTests=66f413a3ce37aa0aee47d5bdf0fafd4ff2d50662ddefc43595450109cc6901a4 \
  --binary-sha256 cppTests=d9376f352f296db4b9732a0854df60e24d60d448448a89053d81cfd9c2b21053 \
  --binary-sha256 cppRuntime=d2edd21b90236f30ed8ea42d5f2aab086c75cb82341f578822e45fa6069f93ce

recovery_report=docs/development/private-claim-rust-recovery-2026-12-26.json
pin() { python3 -B -c 'import runpy, sys; print(runpy.run_path("scripts/record_pins.py")["pins_of"]("claim-recovery")[sys.argv[1]])' "$1"; }
recovery_pin=$(pin private-claim-rust-recovery-2026-12-26)
recovery_auditor_pin=$(pin auditor)
recovery_rust_binary=rustTests=$(pin rustTests)
join_claim_receipts rust-recovery \
  --receipts "$recovery_report" --receipts-sha256 "$recovery_pin" \
  --auditor-sha256 "$recovery_auditor_pin" --binary-sha256 "$recovery_rust_binary"

# Funded suffix comparisons use a separate, fixed auditor build.
suffix_auditor=8ae5b31a679d9125cb3e3b7455583a0f79c2542d7958ba1e86f62490e9382874
compare_suffix() {
  local mode=$1 path=$2 pin=$3 binary
  shift 3
  local args=()
  for binary in "$@"; do
    args+=(--binary-sha256 "$binary")
  done
  join_claim_receipts "$mode" --receipts "$path" --receipts-sha256 "$pin" --auditor-sha256 "$suffix_auditor" "${args[@]}"
  batch_args+=(--recovery-report "$mode" "$path" "$pin" "$suffix_auditor" "$@")
}

other_auditor=$suffix_auditor
suffix_auditor=$recovery_auditor_pin
compare_suffix rust-recovery-suffix docs/development/private-claim-rust-recovery-suffix-2026-12-26.json \
  "$(pin private-claim-rust-recovery-suffix-2026-12-26)" \
  "$recovery_rust_binary"

suffix_auditor=$other_auditor
compare_suffix cpp-recovery-suffix docs/development/private-claim-cpp-recovery-suffix-2026-12-26.json \
  a7830731d5a23f70d09fb3719eb2f3af984f3df9f1efb9d646eb7c19eb16ec18 \
  cppRuntime=d2edd21b90236f30ed8ea42d5f2aab086c75cb82341f578822e45fa6069f93ce \
  cppTests=d9376f352f296db4b9732a0854df60e24d60d448448a89053d81cfd9c2b21053

compare_suffix swift-recovery-suffix docs/development/private-claim-swift-recovery-suffix-2026-12-26.json \
  0bba02c4acae95fb2d17d0fd3d7acc46d53b8fe471fe5f39a3c5e0d1b981692d \
  swiftRuntime=807062bdadbc3796152080134af7188e846608a03a87cb56702374963f340b90 \
  swiftTests=bd63de92db368948a97abbdc5e50e8425cd46a18d95ba493f470bd8786a8cea5

compare_suffix android-recovery-suffix docs/development/private-claim-android-recovery-suffix-2026-12-26.json \
  69563fede2355f2229e699cfeaea42d6bb615436db252b36d572d5c4632a3ff2 \
  androidAar=48ecb369fa8a9fe7f1725e0793a6361cb0f656d4a636b9459a38be9475f5f38f \
  androidApk=e0d4da5e0755675d7faddb0fba24c3c353bd964b0d2e9e5e328d31a40a2b402f

python3 -B scripts/proofs/check-private-claim-receipt-batches.py --require-all-public-suffixes "${batch_args[@]}" \
  --recovery-report rust-recovery "$recovery_report" "$recovery_pin" "$recovery_auditor_pin" "$recovery_rust_binary"
