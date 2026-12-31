#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/public.XXXXXXXX")"
trap 'rm -rf "$scratch"' EXIT

lake env lean tests/disclosure/PublicEffects.lean
"$cli" check examples/Owned/Contract.lean --public mint > "$scratch/owner"
grep -F 'Contract.lean:28:5  success requires  assert persistentHash32(secret) == expected' "$scratch/owner" | grep -F 'depends on private: secret'
grep -F 'whether the read happened' "$scratch/owner" | grep -F 'when known read balances[to]'
grep -F 'call succeeded' "$scratch/owner" | grep -F 'depends on private: secret'
if grep -F 'Mine.transfer' "$scratch/owner"; then exit 1; fi
profile="$PWD/profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
(
  LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export LEAN_PATH NOCTIUM_USE_LEAN_PATH=1
  cd examples/Owned
  "$cli" check --public --target "$profile" > "$scratch/all"
)
grep -Fx 'Mine.mint' "$scratch/all"
grep -Fx 'Mine.transfer' "$scratch/all"
refused "$scratch/error" "$scratch/error" "$cli" check examples/Owned/Contract.lean --public unknown
grep -F 'no matching public entry' "$scratch/error"
refused "$scratch/error" "$scratch/error" "$cli" compile examples/Owned/Contract.lean --public
grep -F 'only supported by check' "$scratch/error"

"$cli" check examples/NoctiumPrivateClaim.lean --public > "$scratch/claim"
grep -F 'NoctiumPrivateClaim.lean:29:3' "$scratch/claim" | grep -F 'assert disclose(computedRoot) == root' | grep -E 'depends on private: .*sibling1'
grep -F 'insert spent[nullifier]' "$scratch/claim" | grep -F 'key' | grep -F 'depends on private: secret'
"$cli" check tests/disclosure/public-vote.lean --public Poll.vote > "$scratch/vote"
grep -F 'write total := add(before, voteDelta)' "$scratch/vote" | grep -F 'depends on private: choice'
tail -1 "$scratch/vote" | grep -F 'two calls together reveal, what the person making the proof sees, or time and sender.'
"$cli" check tests/disclosure/authorized-event-guard.lean --public > "$scratch/event"
grep -F 'whether the event happened' "$scratch/event" | grep -F 'depends on private: active'
grep -F 'event data' "$scratch/event" | grep -E 'depends on private: .*nullifier'
"$cli" check examples/PrivateStateCounter.lean --public > "$scratch/counter"
grep -F 'PrivateStateCounter.lean:21:3  success requires a value from 0 to 255' "$scratch/counter" | grep -E 'depends on private: .*previous'
grep -F 'PrivateStateCounter.lean:21:3' "$scratch/counter" | grep -F 'depends on private: previous, next'
if grep -E '[$]helper|success requires .*output nextCount' "$scratch/counter"; then exit 1; fi
"$cli" check examples/EligibilityEscrowComposition.lean --public authorize > "$scratch/committed"
grep -F 'argument in call commitment' "$scratch/committed"
grep -F 'success requires  assert registeredBeneficiary == beneficiary' "$scratch/committed" | grep -F 'depends on private: beneficiary'
if grep -E 'public input .*beneficiary' "$scratch/committed"; then exit 1; fi
"$cli" check examples/AggregateSerialization.lean --public reviewPayment > "$scratch/returns"
grep -F 'return approval' "$scratch/returns" | grep -F 'return in call commitment'
if grep -E 'public output|noctium_if_local_|noctium_witness_circuit' "$scratch/returns"; then exit 1; fi
"$cli" check examples/DirectedDisclosure.lean --public > "$scratch/directed"
grep -F 'DirectedDisclosure.lean:15:3  success requires' "$scratch/directed" | grep -F 'nonce must be nonzero"  depends on private: nonce'
grep -F 'DirectedDisclosure.lean:14:3  success requires' "$scratch/directed" | grep -F 'recipient key is the identity"' | grep -v 'depends on private'
"$cli" check examples/openzeppelin/ShieldedRoleGate.lean --public > "$scratch/role"
grep -F 'ShieldedRoleGate.lean:53:3  success requires' "$scratch/role" | grep -F 'depends on private: secret, path'
if grep -E 'path, path|noctium_witness_circuit|[$]helper|memberPath|counterAdjust' "$scratch/role"; then exit 1; fi
test -z "$(sort "$scratch/role" | uniq -d)"
"$cli" check tests/disclosure/public-conditions.lean --public > "$scratch/math"
grep -F '8:3  success requires a value from 0 to 255' "$scratch/math" | grep -F 'depends on private: wide'
grep -F '9:3  success requires  assert 18 <= age' "$scratch/math" | grep -F 'depends on private: age'
grep -F '10:3  success requires  assert limit <= 200' "$scratch/math" | grep -v 'depends on private'
grep -F 'success requires a value from 0 to 255  write result' "$scratch/math" | grep -F 'depends on private: wide'
grep -F 'success requires the first amount to cover the second  write result' "$scratch/math" | grep -F 'depends on private: wide'
grep -F 'success requires the first amount to cover the second  output tag' "$scratch/math" | grep -F 'depends on private: wide'
grep -F 'Deployment and failed transactions on chain' "$scratch/math"
grep -F 'unsalted hashes are guessable' "$scratch/math"
for case in helpers branches readback returns calls frames implicit names; do
  "$cli" check "tests/disclosure/observations/$case.lean" --public > "$scratch/$case"
done
grep -F 'helpers.lean:5:3  success requires a value from 0 to 255  return cast(UInt 8, w)' "$scratch/helpers" | grep -F 'wide' | grep -F 'other'
grep -F 'branches.lean:10:5  success requires the first amount' "$scratch/branches" | grep -F 'depends on private: flag'
grep -F 'branches.lean:12:5  success requires a value' "$scratch/branches" | grep -F 'depends on private: flag, wide'
grep -F 'branches.lean:14:3  success requires a value' "$scratch/branches" | grep -F 'depends on private: wide'
grep -F 'whether the write happened' "$scratch/readback" | grep -F 'when active write total'
grep -F 'write total := disclose(left)  depends on private: left' "$scratch/readback"
grep -F 'write copy := finalAmount' "$scratch/readback" | grep -F 'right, left'
grep -F 'write copy := after' "$scratch/readback" | grep -F 'who, left'
grep -F 'success requires the first amount to cover the second  return difference' "$scratch/returns"
grep -F 'fresh opening, reply of the call' "$scratch/calls"
grep -F 'write total := disclose(receipt.amount)' "$scratch/calls" | grep -F 'reply of the call'
grep -F 'write copy := stored' "$scratch/frames" | grep -F 'depends on private: frame'
grep -F 'names.lean:7:3  success requires a value' "$scratch/names" | grep -F 'depends on private: wide'
for name in position secret x y; do
  grep -Fx "also depends on private: $name (condition not located)" "$scratch/implicit"
done
grep -F 'a private index was in range' "$scratch/implicit"
grep -F 'computed from it, not readable' "$scratch/implicit"
test "$(grep -c 'assert next == cast' "$scratch/counter")" -eq 1
echo 'Public owner, claim, vote, guarded event and wallet checks passed'
