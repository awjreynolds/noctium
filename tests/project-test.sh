#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 || ( $# == 1 && $1 == --without-replay-tests ) ]] || {
  echo 'usage: bash tests/project-test.sh [--without-replay-tests]' >&2
  exit 2
}
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/project-test.XXXXXXXX")
token=
trap '[ -z "$token" ] || kill "$token" 2>/dev/null || :; rm -rf -- "$scratch"' EXIT
project="$scratch/price project"
cp -R examples/SharedPrice "$project"
report="$scratch/report"

author_form() {
  grep -q '^test_interface ' "$1" &&
    ! grep -Eq 'entrypoints\[|\.uint [0-9]|state transition guard failed|circuit constraint failed|Call\.mk|EvalContext|LedgerState' "$1"
}

for source in examples/*/Tests.lean; do
  author_form "$source" || { echo "Use the generated test interface in $source"; exit 1; }
done
cp "$project/Tests.lean" "$scratch/legacy"
printf '\ndef bad := SharedPrice.entrypoints[0]?\n' >>"$scratch/legacy"
if author_form "$scratch/legacy"; then exit 1; fi
echo 'PASS example tests reject direct entrypoint indexing'
for suite in examples/EligibilityEscrow/Tests.lean examples/PrivateClaim/Tests.lean examples/NoctiumPrivateClaim/Tests.lean \
  examples/AggregateSerialization/Tests.lean examples/DirectedDisclosure/Tests.lean examples/PrivateStateCounter/Tests.lean; do
  "$cli" test "${suite%/Tests.lean}.lean" | tee "$report"
  grep -Fq 'PASS compiled circuit replay (' "$report"
done
suite=examples/openzeppelin/ShieldedRoleGate/Tests.lean
refused "$report" "$report" "$cli" test "${suite%/Tests.lean}.lean"
grep -Fq 'protectedAction: operation merkleTreeCheckRoot' "$report"
lake build +proofs.EffectCallLine >"$scratch/comparison" || { cat "$scratch/comparison"; exit 1; }
suite=examples/openzeppelin/ConfidentialToken/Tests.lean
"$cli" test "${suite%/Tests.lean}.lean" >"$scratch/token" 2>&1 &
token=$!
if [[ -z ${1:-} ]]; then
  PYTHONPATH=tests python3 -B -m unittest -v tests/test_guide_asserts.py tests/test_replay_preparation.py tests/test_replay_steps.py \
    tests/test_replay_hash.py tests/test_replay_arguments.py tests/test_replay_wallet.py tests/test_replay_points.py tests/test_replay_metadata.py tests/test_replay_review.py tests/test_replay_identity.py
fi
bash tests/owned.sh
node tests/project-compile.ts
bash tests/project-selection.sh
bash tests/project-skipped-writes.sh

expect_failure() {
  refused "$report" "$report" "$cli" test "$project"
  cat "$report"
  grep -Fq "$1" "$report"
}

"$cli" test "$project" | tee "$report"
grep -Fq 'PASS build' "$report"
grep -Fq 'PASS compiled circuit replay (21 calls). No proof or ledger run.' "$report"
grep -Fq 'SharedPrice.reprice compiled replay: 19 accepted, 2 refused' "$report"
grep -Fq 'SharedPrice.reprice: ' "$report"
grep -Fq 'another call that the source accepts: next (' "$report"
grep -Fq 'This is a sample. It does not prove that a circuit is fully constrained.' "$report"
grep -Fq 'PASS unit reject stale price' "$report"
grep -Fq 'PASS property store the new price' "$report"
grep -Fq 'PASS state machine retry after stale update' "$report"
grep -Fq '3 passed, 0 failed' "$report"

sed 's/^]$/  , unit "empty" (pure ())]/' examples/SharedPrice/Tests.lean >"$project/Tests.lean"
expect_failure 'FAIL unit empty: This test makes no call. Use call or refuse at least once.'
grep -Fq '3 passed, 1 failed' "$report"
cp examples/SharedPrice/Tests.lean "$project/Tests.lean"

sed '/assert current == seen/d' examples/SharedPrice/Contract.lean >"$project/Contract.lean"
expect_failure 'FAIL unit reject stale price: expected refusal: stale price'
grep -Fq 'FAIL state machine retry after stale update: step 2: expected refusal: stale price' "$report"
grep -Fq 'reprice(seen=5, next=9) at ' "$report"
grep -Fq 'Contract.lean:14:3' "$report"
grep -Fxq '  public actions: reprice(seen=5, next=8) -> reprice(seen=5, next=9)' "$report"
grep -Fq '1 passed, 2 failed' "$report"

sed 's/write price := next/write price := seen/' examples/SharedPrice/Contract.lean >"$project/Contract.lean"
expect_failure 'FAIL property store the new price: case 1: expected price 0'
grep -Fq 'step 1: expected price 8' "$report"

sed 's/assert current == seen/assert current == next/' examples/SharedPrice/Contract.lean >"$project/Contract.lean"
expect_failure 'case 1: unexpected refusal: stale price'
grep -Fq 'reprice(seen=5, next=0) at ' "$report"
grep -Fq 'Contract.lean:16:5' "$report"
grep -Fxq '  public actions: reprice(seen=5, next=8)' "$report"

sed 's/seen/observed/g' examples/SharedPrice/Contract.lean >"$project/Contract.lean"
expect_failure 'Invalid argument name `seen`'
grep -Fq 'Tests.lean' "$report"
sed 's/stale price/changed price/g' examples/SharedPrice/Contract.lean >"$project/Contract.lean"
expect_failure 'expected refusal: stale price, actual: changed price'
cp examples/SharedPrice/Contract.lean "$project/"
printf '\ndef broken : Nat := missingDeclaration\n' >>"$project/Contract.lean"
expect_failure 'missingDeclaration'
grep -Fq 'build failed' "$report"
if grep -Fq 'PASS unit' "$report"; then exit 1; fi

cp examples/SharedPrice/Contract.lean "$project/"
printf 'import Noctium.Testing\ndef tests : List Noctium.Testing.Test := []\n' >"$project/Tests.lean"
expect_failure 'empty test suite'
printf '#exit\n' >"$project/Tests.lean"
expect_failure 'exited before completing the suite'
cp tests/NumberedMembers.lean "$project/Contract.lean"
printf 'import Contract\nimport Noctium.Testing\nopen Noctium.Testing\ndef tests := [unit "unused" (pure ())]\n' >"$project/Tests.lean"
expect_failure 'NumberedMembers.exercise: operation numberedInsert'
grep -Fq 'NumberedMembers.exercise: state numberedSet' "$report"
cp examples/SharedPrice/Contract.lean "$project/"
rm "$project/Tests.lean"
expect_failure 'Tests.lean'
"$cli" test examples/Token | tee "$report"
grep -Fq 'PASS sequences bounded debits' "$report"
grep -Fq '2 passed, 0 failed' "$report"
grep -Fq 'PASS compiled circuit replay (8 calls)' "$report"
grep -Fq 'Token.debit compiled replay: 5 accepted, 3 refused' "$report"
"$cli" test examples/Escrow | tee "$report"
grep -Fq '13 passed, 0 failed' "$report"
grep -Fq 'PASS native constructor replay (5 refused)' "$report"
grep -Fq 'PASS compiled circuit replay (18 calls)' "$report"
grep -Fq 'Escrow.release compiled replay: 4 accepted, 5 refused by the circuit, 1 refused before the circuit' "$report"
grep -Fq 'Escrow.refund compiled replay: 4 accepted, 5 refused by the circuit, 1 refused before the circuit' "$report"
"$cli" test examples/Vault | tee "$report"
grep -Fq '6 passed, 0 failed' "$report"
grep -Fq 'Vault.withdraw compiled replay: 3 accepted, 3 refused by the circuit, 3 refused before the circuit' "$report"
"$cli" test examples/Ballot | tee "$report"
grep -Fq '11 passed, 0 failed' "$report"
grep -Fq 'PASS native constructor replay (3 refused)' "$report"
grep -Fq 'PASS compiled circuit replay (37 calls)' "$report"
grep -Fq 'Ballot.vote compiled replay: 15 accepted, 7 refused by the circuit, 1 refused before the circuit' "$report"
grep -Fq 'Ballot.tally compiled replay: 4 accepted, 11 refused by the circuit, 1 refused before the circuit' "$report"
for suite in tests/ReplayCollections tests/ReplayPrivate; do
  "$cli" test "$suite" | tee "$report"
  grep -Fq '1 passed, 0 failed' "$report"
  grep -Fq 'PASS compiled circuit replay (3 calls)' "$report"
done
python3 -B tests/project-pair.py
bash tests/compare-circuits.sh
bash tests/project-compare.sh
wait "$token" || { cat "$scratch/token"; exit 1; }
token=
grep -Fq 'PASS compiled circuit replay (' "$scratch/token" &&
  [[ $(grep -c '^OpenZeppelinPort.*: circuit compared with contract: no. Not compared: the comparison itself contains the name OpenZeppelinPort' "$scratch/token") == 16 ]] || { cat "$scratch/token"; exit 1; }
printf '%s\n' 'Project tests passed for source execution, contract faults and broken projects.'
