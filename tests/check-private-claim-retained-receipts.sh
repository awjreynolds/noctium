#!/usr/bin/env bash
# Compare the retained public K9 development records without contacting a node.
set -euo pipefail
if (( $# )); then
  printf '%s\n' 'Usage: check-private-claim-retained-receipts.sh' >&2
  exit 2
fi
cd "$(dirname "$0")/.."

batch_args=()
join_claim_receipts() {
  local mode=$1
  shift
  python3 -B scripts/proofs/check-private-claim-evidence-join.py --receipt-mode "$mode" "$@" \
    --offline-proofs docs/development/private-claim-hosts-all-2026-12-18.json \
    --offline-proofs-sha256 6fcebf5e64fd12e75855998c9c132c8deca5a6d995f31f879af3aad9bd819fe0 \
    --proof-mode all \
    --proof-android-aar-sha256 63b111f12e5fd68c33a92304f567ac063bcc4f88d71cec06f7ea361d600d0169 \
    --proof-cpp-library-sha256 ef1cfa71713313f3fa25fc4d4df5852ce0c10d6eafe89a7450254f4a35e2d2c3 \
    --deployment-evidence tests/private-claim-current.json \
    --deployment-evidence-sha256 7e5f46b35f56e2f5d16b0a7b288ac32e30d12b1826345c9176539fc680a40fe7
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

recovery_report=docs/development/private-claim-rust-recovery-2026-12-18.json
recovery_pin=965da56f77ef7f558cafc6a413da29750507a72e1a8a095d7744e1d180f366bd
recovery_auditor_pin=58f0ccc332acbe12e3e268494d8815b3556ffb51fbb8a78c52d8ded1d783a13c
recovery_rust_binary=rustTests=6a6a9df79924cfb1b0050e350463889c5cfee431f5563ac98b35c0496181204d
join_claim_receipts rust-recovery \
  --receipts "$recovery_report" --receipts-sha256 "$recovery_pin" \
  --auditor-sha256 "$recovery_auditor_pin" --binary-sha256 "$recovery_rust_binary"

# Funded suffix comparisons use a separate, fixed auditor build.
suffix_auditor=4fefd9930f1dc26fa31e8f52e0cede80bb12e2a0882c5691355b6d08ac74962b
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

compare_suffix rust-recovery-suffix docs/development/private-claim-rust-recovery-suffix-2026-12-18.json \
  2a9faf5c39fe32e7a47f5a46bb1225da4503ffaa2c681511c9687c2122d1d533 \
  rustTests=ce16d2e3df07eb43de21a395f3b6c1a6cf3911f53882e39363990213f974485d

compare_suffix cpp-recovery-suffix docs/development/private-claim-cpp-recovery-suffix-2026-12-18.json \
  2ec0a7b32e2e14a40194647852d9a8c28b8423fbbe772ba67499be893df22bed \
  cppRuntime=3e9ff5879e597be112b8e2d26ec4e67a2745c0838acf102e9b2a73c018ee4c11 \
  cppTests=f0ab5e9f0dfef13ca595d81505003941425679f4b6d557be4bbe4fa2d06f4d00

compare_suffix swift-recovery-suffix docs/development/private-claim-swift-recovery-suffix-2026-12-18.json \
  dfc6e78ae9991505211112b6a2fb03ee473d68871e36d31cfdf0a7dbe6bfd397 \
  swiftRuntime=d35d2a724a3d83267766b98ba9cfe2d87565307ee7b74c18935c99cd359fb056 \
  swiftTests=975c9e2c4c2e591f4b2f593f0f735333a20f31328eecbf563cc71fd9c4dffa05

compare_suffix android-recovery-suffix docs/development/private-claim-android-recovery-suffix-2026-12-18.json \
  157db4c3c8a2c5cd6171405186823478669e0a4a5a5b2dc8aa49c8b868b5c908 \
  androidAar=116de931aced70ce7e1a8402124c03694c3b910229434e7effbf11fd05ad91cd \
  androidApk=b88808ec23c4a10c6bad25d66e402c9f96789795152185ca6cd5ab9233b63087

python3 -B scripts/proofs/check-private-claim-receipt-batches.py --require-all-public-suffixes "${batch_args[@]}" \
  --recovery-report rust-recovery "$recovery_report" "$recovery_pin" "$recovery_auditor_pin" "$recovery_rust_binary"
