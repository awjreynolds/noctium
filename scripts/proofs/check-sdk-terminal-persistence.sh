#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
scratch="${1:?Pass the scratch directory containing the terminal persistence oleans}"
unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Verification.GenericStateExportAudit >&2
exporter="$(lake env which leanexport)"
export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
module=proofs.SDKTerminalPersistence
theory=Noctium.SDKTerminalPersistence
axioms=(propext Classical.choice Quot.sound)

"$exporter" "$module" -- "${axioms[@]}" "$theory.run" "$theory.retryRuntime" "$theory.publish" \
  > "$scratch/terminal-model.ndjson"
"$exporter" "$module" -- "$theory.terminal_retry" "$theory.late_reply_preserves" \
  "$theory.retry_runtime_retains" "${axioms[@]}" > "$scratch/terminal-proofs.ndjson"

check_exports() {
  (cd "$scratch" && shasum -a 256 -c <<'PINS'
d97f0ee60a3448e70a247ed9e2f4eb01ae3434d34f59d93a22b313c161fe9fc4  terminal-model.ndjson
e31f1dbf56b2ff25111a4d78ad75fb85a2a50eba1f0e9f15f24d4cee820de3ed  terminal-proofs.ndjson
PINS
  ) >&2
}
check_exports
lean -DwarningAsError=true --run scripts/proofs/AuditSDKTerminalPersistence.lean \
  "$scratch/terminal-model.ndjson" "$scratch/terminal-proofs.ndjson" > "$scratch/terminal-theorems.json"
check_exports
cat "$scratch/terminal-theorems.json"
