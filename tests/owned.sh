#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/experiments
owned=$(mktemp -d "$PWD/build/experiments/owned.XXXXXXXX")
trap 'rm -rf -- "$owned"' EXIT
report="$owned/report"

check_owned() {
  LEAN_PATH="$owned:$PWD/.lake/build/lib/lean" lean "$@"
}
check_owned --root=examples/Owned -o "$owned/Contract.olean" examples/Owned/Contract.lean
check_owned examples/Owned/Proof.lean
cat examples/Owned/Tests.lean > "$owned/Run.lean"
cat >> "$owned/Run.lean" <<'LEAN'

run_cmd do
  for test in tests do
    if let .error reason := test.result then throwError "{test.name}: {reason}"
LEAN
check_owned "$owned/Run.lean"
sed 's/when add(before, amount) <= 4294967295 write supply/write supply/' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
if check_owned examples/Owned/Proof.lean >"$report" 2>&1; then exit 1; fi
grep -Fq 'mint.effectGuards = mintGuards' "$report"
echo 'PASS removing the supply cast guard breaks the mint proof'
sed '/"wrong spender"/d' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
if check_owned "$owned/Run.lean" >"$report" 2>&1; then exit 1; fi
grep -Fq 'wrong spender: expected refusal: wrong spender, actual: accepted' "$report"
if check_owned examples/Owned/Proof.lean >"$report" 2>&1; then exit 1; fi
grep -Fq 'transfer.effectGuards = transferGuards' "$report"
echo 'PASS removing the spender check breaks the transfer test and proof'
