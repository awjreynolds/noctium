#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/selection.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
project="$work/price project"
cp -R examples/SharedPrice "$project"
log="$work/output"

"$cli" test "$project" --match "after stale" | tee "$log"
grep -Eq '^PASS build .* \([0-9]+ ms\)$' "$log"
grep -Fxq 'Selected 1 of 3 tests' "$log"
grep -Fxq 'PASS state machine retry after stale update' "$log"
test "$(tail -1 "$log")" = 'PARTIAL RUN: 1 of 3 tests'
grep -Fxq '1 passed, 0 failed, 2 not selected' "$log"
grep -Fq 'PASS compiled circuit replay (3 calls)' "$log"
if grep -Fq 'compiled replay:' "$log"; then exit 1; fi
"$cli" test "$project" --match price | tee "$log"
grep -Fxq 'Selected 2 of 3 tests' "$log"
grep -Fxq 'PASS unit reject stale price' "$log"
grep -Fxq 'PASS property store the new price' "$log"
test "$(tail -1 "$log")" = 'PARTIAL RUN: 2 of 3 tests'
grep -Fxq '2 passed, 0 failed, 1 not selected' "$log"
grep -Fq 'PASS compiled circuit replay (18 calls)' "$log"
refused "$log" "$log" "$cli" test "$project" --match PRICE
grep -Fq 'Selected 0 of 3 tests' "$log"
grep -Fq 'no tests matched' "$log"
for name in "reject stale price" "store the new price" "retry after stale update"; do
  grep -Fq "$name" "$log"
done
refused "$log" "$log" "$cli" test "$project" --match ""
grep -Fq -- '--match requires nonempty text' "$log"
echo 'PASS empty and unmatched filters fail'

refused "$log" "$log" "$cli" localnet "$project" --test "reject stale price" --save-evidence
grep -Fq 'Usage: noctium localnet' "$log"
refused "$log" "$log" "$cli" localnet "$project" --save-evidence --test "reject stale price"
grep -Fq 'Usage: noctium localnet' "$log"
refused "$log" "$log" "$cli" report "$project" --output "$work/report.json" --match price
grep -Fq 'Usage: noctium report' "$log"
test ! -e "$work/report.json"
test ! -e "$project/localnet.txt"
test ! -e "$project/keys"
refused "$log" "$log" "$cli" localnet "$project" --test stale
grep -Fq "unknown localnet test" "$log" || { cat "$log"; exit 1; }
for name in "reject stale price" "store the new price" "retry after stale update"; do
  grep -Fq "$name" "$log"
done
echo 'PASS localnet rejects a partial name and lists all tests'
node --input-type=module - "$project" "$work" <<'JS' | tee "$log"
import assert from "node:assert/strict"
import { recordSequence } from "./scripts/project-localnet.ts"
const [, , project, work] = process.argv
const selected = recordSequence(project, project, work, "reject stale price")
assert.equal(selected.length, 2)
assert.equal(selected[0].deployed, "SharedPrice")
assert.equal(selected[1].refused, true)
process.env.NOCTIUM_LOCALNET_TEST = "reject stale price"
const last = recordSequence(project, project, work)
assert.equal(last[0].deployed, "SharedPrice")
assert.equal(last.length, 4)
JS
grep -Fxq 'Localnet test reject stale price (selected by name)' "$log"
grep -Fxq 'Localnet test retry after stale update (last of 3)' "$log"
cat >> "$project/Tests.lean" <<'LEAN'

#eval show IO Unit from do
  for (suite, query, reason) in [(tests, "stale", "unknown"), (tests ++ tests, "reject stale price", "ambiguous")] do
    let .error message := localnetTest suite (some query) | throw (IO.userError "unexpected selection")
    unless message.contains reason && tests.all (fun test => message.contains test.name) do
      throw (IO.userError message)
  try
    Noctium.Testing.run tests "" "" (some "unused") (some "price")
    throw (IO.userError "accepted filtered evidence")
  catch e =>
    unless e.toString.contains "saving evidence requires the full suite" do throw e
  IO.println "PASS unknown and ambiguous names list the suite, filtered evidence refused"
LEAN
LEAN_PATH="$work:$PWD/.lake/build/lib/lean" lean "$project/Tests.lean" | tee "$log"
grep -Fq 'PASS unknown and ambiguous names list the suite, filtered evidence refused' "$log"

cp -R examples/Token "$work/token"
sed 's/fun g => Token.debit/fun g => dbg_trace "generated debit"; Token.debit/' examples/Token/Tests.lean > "$work/token/Tests.lean"
"$cli" test "$work/token" --match "debit once" >"$log" 2>&1
grep -Fq 'PASS unit debit once' "$log"
if grep -Fq 'generated debit' "$log"; then exit 1; fi
"$cli" test "$work/token" --match "bounded debits" >"$log" 2>&1
grep -Fq 'generated debit' "$log"
grep -Fq 'PASS sequences bounded debits (seed 42) source: 4 sequences of length 4' "$log"
refused "$log" "$log" "$cli" test "$work/token" --match accepted
grep -Fq 'Selected 0 of 2 tests' "$log"
grep -Fq '"bounded debits"' "$log"
if grep -Fq 'generated debit' "$log"; then exit 1; fi
node --input-type=module - "$work/token" "$work" <<'JS' | tee "$log"
import assert from "node:assert/strict"
import { recordSequence } from "./scripts/project-localnet.ts"
const [, , project, work] = process.argv
const rows = recordSequence(project, project, work, "bounded debits")
assert.equal(rows[0].deployed, "Token")
assert.equal(rows.length, 5)
JS
grep -Fxq 'Localnet test bounded debits (selected by name)' "$log"
echo 'PASS selected campaigns use the author name and skipped generators stay idle'
