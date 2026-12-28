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
python3 tests/owned-diagnostics.py
sed 's/insert balances\[to\]/insert balances[secret]/' examples/Owned/Contract.lean > "$owned/Contract.lean"
if check_owned "$owned/Contract.lean" >"$report" 2>&1; then exit 1; fi
grep -Fq "public map write key 'balances'; the key becomes public. Use a public account key like balances[to]. For a debit, assert eq(persistentHash32(secret), sender) and use balances[sender]." "$report"
echo 'PASS private map key suggests public account and spender check'
sed 's/send 2 2 3 15/send 3 2 3 15/' "$owned/Run.lean" > "$owned/Caller.lean"
if check_owned "$owned/Caller.lean" >"$report" 2>&1; then exit 1; fi
grep -Fq 'unexpected refusal: wrong spender' "$report"
grep -Fq 'help: Compare the test caller, inputs and starting state with the failing check.' "$report"
grep -Fq 'Contract.lean:36:5' "$report"
echo 'PASS wrong caller points to the spender check'
sed 's/cast(UInt 32, add(old, amount))/cast(UInt 8, add(old, amount))/' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
if check_owned "$owned/Run.lean" >"$report" 2>&1; then exit 1; fi
grep -Fq "private call failed writing map 'balances'." "$report"
grep -Fq 'help: Check the cast range. Assert the bound and guard the write with the same condition.' "$report"
grep -Fq 'Contract.lean:32:5' "$report"
echo 'PASS narrow mint points to the cast'
sed 's/when known read balances/read balances/' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
if check_owned "$owned/Run.lean" >"$report" 2>&1; then exit 1; fi
grep -Fq "private call failed reading map 'balances'." "$report"
grep -Fq "help: Check the key. A skipped read gives zero. If a missing entry must fail, assert membership before the read. To allow a new key, use 'member' and guard the read with 'when'." "$report"
grep -Fq 'Contract.lean:31:5' "$report"
echo 'PASS missing recipient points to the read'
sed 's/when add(before, amount) <= 4294967295 write supply/write supply/' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
if check_owned examples/Owned/Proof.lean >"$report" 2>&1; then exit 1; fi
grep -Fq 'mint.effectGuards = mintGuards' "$report"
echo 'PASS removing the supply cast guard breaks the mint proof'
sed '/"wrong spender"/d' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
if check_owned "$owned/Run.lean" >"$report" 2>&1; then exit 1; fi
grep -Fq 'wrong spender: expected refusal: wrong spender, actual: accepted' "$report"
grep -Fq 'help: Check the test inputs and confirm the entry asserts the expected rule.' "$report"
grep -Fq 'Contract.lean:35:3' "$report"
if check_owned examples/Owned/Proof.lean >"$report" 2>&1; then exit 1; fi
grep -Fq 'transfer.effectGuards = transferGuards' "$report"
echo 'PASS removing the spender check breaks the transfer test and proof'
