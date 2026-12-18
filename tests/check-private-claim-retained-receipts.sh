#!/usr/bin/env bash
# Compare the retained public K9 development records without contacting a node.
set -euo pipefail
case $# in
  0)
    recovery_report=docs/development/private-claim-rust-recovery-2026-12-18.json
    recovery_pin=965da56f77ef7f558cafc6a413da29750507a72e1a8a095d7744e1d180f366bd
    auditor_pin=58f0ccc332acbe12e3e268494d8815b3556ffb51fbb8a78c52d8ded1d783a13c
    rust_pin=6a6a9df79924cfb1b0050e350463889c5cfee431f5563ac98b35c0496181204d
    ;;
  4)
    recovery_report=$1
    recovery_pin=$2
    auditor_pin=$3
    rust_pin=$4
    case $recovery_report in
      /*) ;;
      *) recovery_report="$PWD/$recovery_report" ;;
    esac
    ;;
  *)
    printf '%s\n' 'Usage: check-private-claim-retained-receipts.sh [RECOVERY_REPORT RECOVERY_REPORT_SHA256 RECOVERY_AUDITOR_SHA256 RECOVERY_RUST_BINARY_SHA256]' >&2
    exit 2
    ;;
esac
cd "$(dirname "$0")/.."

batch_args=()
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
  python3 -B scripts/proofs/check-private-claim-evidence-join.py --receipt-mode "$mode" "${args[@]}" \
    --offline-proofs docs/development/private-claim-hosts-all-2026-12-18.json \
    --offline-proofs-sha256 6fcebf5e64fd12e75855998c9c132c8deca5a6d995f31f879af3aad9bd819fe0 \
    --proof-mode all \
    --proof-android-aar-sha256 63b111f12e5fd68c33a92304f567ac063bcc4f88d71cec06f7ea361d600d0169 \
    --proof-cpp-library-sha256 ef1cfa71713313f3fa25fc4d4df5852ce0c10d6eafe89a7450254f4a35e2d2c3 \
    --deployment-evidence tests/private-claim-current.json \
    --deployment-evidence-sha256 7e5f46b35f56e2f5d16b0a7b288ac32e30d12b1826345c9176539fc680a40fe7
}

compare_claim_receipts mobile both \
  --receipts "docs/development/private-claim-receipts-2026-12-18.json" --receipts-sha256 "4a089e2300a60b6d65c8c915d7346a55dfd45601c4d00988173c94089231c395" \
  --auditor-sha256 "58f0ccc332acbe12e3e268494d8815b3556ffb51fbb8a78c52d8ded1d783a13c" \
  --binary-sha256 "swiftRuntime=18325899f5c5cf9bfbf473b705ca2567ae8676fb109ffe83da86c9f8f7778d13" \
  --binary-sha256 "swiftTests=d6dcaf404829a8611695ab36ba036581e5cf6c7db8be32889e01a48616e64408" \
  --binary-sha256 "androidAar=0a3759323c265ec942faacc3ab8850829f369b90d959f9e71bbde26b7b22fd68" \
  --binary-sha256 "androidApk=e29bc4ea4ed6a559e4690c5cd5139af42a7487560d072f07b1e84a7e22d73d95"

compare_claim_receipts desktop rust-cpp \
  --receipts docs/development/private-claim-desktop-receipts-2026-12-18.json --receipts-sha256 cf3cc44dd3ec8c6d2cbb396c16d94e4a8e584fc31f40cbb9106375564b49f7fd \
  --auditor-sha256 58f0ccc332acbe12e3e268494d8815b3556ffb51fbb8a78c52d8ded1d783a13c \
  --binary-sha256 rustTests=80bc68e0a046f8ce3800cb1bc50ad59b8e8a1814adeead076ab634d3183fa3b4 \
  --binary-sha256 cppTests=c449d81f51c72593802f7775ad6de9598cbac7baa569f3935243939f7a53e3d5 \
  --binary-sha256 cppRuntime=ef1cfa71713313f3fa25fc4d4df5852ce0c10d6eafe89a7450254f4a35e2d2c3

compare_claim_receipts recovery rust-recovery \
  --receipts "$recovery_report" --receipts-sha256 "$recovery_pin" \
  --auditor-sha256 "$auditor_pin" --binary-sha256 "rustTests=$rust_pin"

python3 -B scripts/proofs/check-private-claim-receipt-batches.py "${batch_args[@]}"
