#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh
mkdir -p build/experiments
lake build Noctium.Verification.EntryTactic Noctium.Verification.EntryAcceptTactic \
  Noctium.Verification.FirstState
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
refused "$report" "$report" check_owned "$owned/Contract.lean"
grep -Fq "public map write key 'balances'; the key becomes public. Use a public account key like balances[to]. For a debit, assert eq(persistentHash32(secret), sender) and use balances[sender]." "$report"
echo 'PASS private map key suggests public account and spender check'
sed 's/send 2 2 3 15/send 3 2 3 15/' "$owned/Run.lean" > "$owned/Caller.lean"
refused "$report" "$report" check_owned "$owned/Caller.lean"
grep -Fq 'unexpected refusal: wrong spender' "$report"
grep -Fq 'help: Compare the test caller, inputs and starting state with the failing check.' "$report"
grep -Fq 'Contract.lean:36:5' "$report"
echo 'PASS wrong caller points to the spender check'
sed 's/cast(UInt 32, add(old, amount))/cast(UInt 8, add(old, amount))/' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
refused "$report" "$report" check_owned "$owned/Run.lean"
grep -Fq "private call failed writing map 'balances'." "$report"
grep -Fq 'help: Check the cast range. Assert the bound and guard the write with the same condition.' "$report"
grep -Fq 'Contract.lean:32:5' "$report"
echo 'PASS narrow mint points to the cast'
sed 's/when known read balances/read balances/' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
refused "$report" "$report" check_owned "$owned/Run.lean"
grep -Fq "private call failed reading map 'balances'." "$report"
grep -Fq "help: Check the key. A skipped read gives zero. If a missing entry must fail, assert membership before the read. To allow a new key, use 'member' and guard the read with 'when'." "$report"
grep -Fq 'Contract.lean:31:5' "$report"
echo 'PASS missing recipient points to the read'
sed 's/when add(before, amount) <= 4294967295 write supply/write supply/' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
refused "$report" "$report" check_owned examples/Owned/Proof.lean
grep -Fq 'mint.effectGuards = mintGuards' "$report"
echo 'PASS removing the supply cast guard breaks the mint proof'
sed '/"wrong spender"/d' examples/Owned/Contract.lean > "$owned/Contract.lean"
check_owned --root="$owned" -o "$owned/Contract.olean" "$owned/Contract.lean"
refused "$report" "$report" check_owned "$owned/Run.lean"
grep -Fq 'wrong spender: expected refusal: wrong spender, actual: accepted' "$report"
grep -Fq 'help: Check the test inputs and confirm the entry asserts the expected rule.' "$report"
grep -Fq 'Contract.lean:35:3' "$report"
refused "$report" "$report" check_owned examples/Owned/Proof.lean
grep -Fq 'transfer.effectGuards = transferGuards' "$report"
echo 'PASS removing the spender check breaks the transfer test and proof'

breaks() {
  python3 -B - "$@" <<'PY'
import re
import sys

source, report, expected = sys.argv[1:]
lines = open(source, encoding="utf-8").read().splitlines()
rows = re.findall(r"Reshaped\.lean:(\d+):\d+: error", open(report, encoding="utf-8").read())
broken = {
    next(match[1] for line in reversed(lines[: int(row)])
         if (match := re.match(r"(?:private )?theorem (\w+)", line)))
    for row in rows
}
if broken != set(expected.split()):
    raise SystemExit(f"expected {expected} to fail, found {sorted(broken)}")
PY
}

fault() {
  local name=$1 contract=$2 shape=$3 theorem=$4 symptom=$5
  local copy="$owned/$name"
  mkdir "$copy"
  sed "$contract" examples/Owned/Contract.lean > "$copy/Contract.lean"
  sed "$shape" examples/Owned/Proof.lean > "$copy/Reshaped.lean"
  cp "$owned/Run.lean" "$copy/Run.lean"
  if cmp -s examples/Owned/Contract.lean "$copy/Contract.lean"; then return 1; fi
  if cmp -s examples/Owned/Proof.lean "$copy/Reshaped.lean"; then return 1; fi
  LEAN_PATH="$copy:$PWD/.lake/build/lib/lean"
  export LEAN_PATH
  lean --root="$copy" -o "$copy/Contract.olean" "$copy/Contract.lean"
  refused "$copy/pinned" "$copy/pinned" lean examples/Owned/Proof.lean
  grep -Eq '(transfer|mint).effects = (transfer|mint)Effects' "$copy/pinned"
  refused "$copy/reshaped" "$copy/reshaped" lean "$copy/Reshaped.lean"
  breaks "$copy/Reshaped.lean" "$copy/reshaped" "$theorem"
  refused "$copy/run" "$copy/run" lean "$copy/Run.lean"
  grep -Fq "$symptom" "$copy/run"
  echo "PASS $name breaks $theorem"
}

faults=()
fault credit-without-debit \
  's/insert balances\[sender\] := sub(held, amount)/insert balances[sender] := held/' \
  's/coin sender (.usub held amount)/coin sender held/' \
  'transferAllowed transferConserves transferMoves transferRun' 'mint and transfer: wrong Alice balance' &
faults+=($!)
fault wrong-key \
  's/insert balances\[receiver\]/insert balances[sender]/' \
  's/coin receiver (plus "into")/coin sender (plus "into")/' \
  'transferConserves transferMoves transferRun' 'mint and transfer: wrong' &
faults+=($!)
fault self-transfer \
  's/boolNot(eq(sender, receiver))/eq(sender, sender)/' \
  's/\.require (\.boolXor (equalKey sender receiver) (\.bool _root_\.Bool\.true))/.require (equalKey sender sender)/' \
  'transferAllowed transferRun' 'self transfer: expected refusal' &
faults+=($!)
fault stale-supply \
  's/write supply := cast(UInt 32, add(before, amount))/write supply := before/' \
  's/\.writeCell "supply" coin (plus "before")/.writeCell "supply" coin supply/' \
  'mintAllowed mintConserves mintRun' 'wrong supply' &
faults+=($!)
for job in "${faults[@]}"; do wait "$job"; done

faults=()
fault open-mint \
  's/assert eq(persistentHash32(secret), expected)/assert eq(expected, expected)/' \
  's/equalKey (\.persistentHash32 (\.ref "secret")) (\.ref "expected")/equalKey (.ref "expected") (.ref "expected")/' \
  'mintAllowed mintAuthorized' 'stranger mint: expected refusal' &
faults+=($!)
fault recipient-mint \
  's/assert eq(persistentHash32(secret), expected)/assert eq(persistentHash32(secret), to)/' \
  's/equalKey (\.persistentHash32 (\.ref "secret")) (\.ref "expected")/equalKey (.persistentHash32 (.ref "secret")) (.ref "to")/' \
  'mintAllowed mintAuthorized' 'mint and transfer: ' &
faults+=($!)
fault reversed-transfer \
  's/:= sub(held, amount)/:= cast(UInt 32, add(held, amount))/; s/:= cast(UInt 32, add(into, amount))/:= sub(into, amount)/' \
  's/coin sender (.usub held amount)/coin sender (plus "held")/; s/coin receiver (plus "into")/coin receiver (.usub (.ref (ty := coin) "into") amount)/' \
  'transferAllowed transferConserves transferMoves transferRun' 'mint and transfer: ' &
faults+=($!)
fault whole-balance \
  's/:= sub(held, amount)/:= sub(held, held)/; s/:= cast(UInt 32, add(into, amount))/:= cast(UInt 32, add(into, held))/' \
  's/coin sender (.usub held amount)/coin sender (.usub held held)/; s/coin receiver (plus "into")/coin receiver (.cast coin (.uadd (.ref (ty := coin) "into") held))/' \
  'transferAllowed transferConserves transferMoves transferRun' 'mint and transfer: wrong' &
faults+=($!)
for job in "${faults[@]}"; do wait "$job"; done

faults=()
fault refuses-whole-balance \
  's/assert amount <= held/assert amount < held/' \
  's/^  \.require covered/  .require (.ult amount held)/' \
  'transferAllowed transferRun' 'insufficient balance' &
faults+=($!)
fault refuses-largest-supply \
  's/assert add(before, amount) <= 4294967295/assert add(before, amount) < 4294967295/' \
  's/^  \.require fits/  .require (.ult (.uadd supply amount) (.uint 4294967295 4294967295))/' \
  mintAllowed 'supply overflow' &
faults+=($!)
for job in "${faults[@]}"; do wait "$job"; done

constructor_fault() {
  local name=$1 owner=$2
  local copy="$owned/$name"
  mkdir "$copy"
  sed "s/initialize owner := ownerHash/initialize owner := $owner/" examples/Owned/Contract.lean \
    > "$copy/Contract.lean"
  if cmp -s examples/Owned/Contract.lean "$copy/Contract.lean"; then return 1; fi
  cp examples/Owned/Proof.lean "$copy/Reshaped.lean"
  LEAN_PATH="$copy:$PWD/.lake/build/lib/lean"
  export LEAN_PATH
  lean --root="$copy" -o "$copy/Contract.olean" "$copy/Contract.lean"
  refused "$copy/proof" "$copy/proof" lean "$copy/Reshaped.lean"
  breaks "$copy/Reshaped.lean" "$copy/proof" firstState
  echo "PASS $name breaks firstState"
}

faults=()
constructor_fault other-owner \
  'select(eq(ownerHash, persistentHash32(bytes32("AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"))), persistentHash32(bytes32("BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB")), ownerHash)' &
faults+=($!)
constructor_fault closed-constructor 'assert(false, "never deploy", ownerHash)' &
faults+=($!)
for job in "${faults[@]}"; do wait "$job"; done
