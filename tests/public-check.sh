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
grep -F 'Contract.lean:28:5  success requires  assert eq(persistentHash32(secret), expected)' "$scratch/owner" | grep -F 'depends on private: secret'
grep -F 'guard writeCell' "$scratch/owner" | grep -F 'when add(before, amount)'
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
grep -F 'NoctiumPrivateClaim.lean:29:3  success requires  assert eq(disclose(computedRoot), root)' "$scratch/claim" | grep -F 'depends on private: sibling1'
grep -F 'insert spent[nullifier]' "$scratch/claim" | grep -F 'key' | grep -F 'depends on private: secret'
"$cli" check tests/disclosure/public-vote.lean --public Poll.vote > "$scratch/vote"
grep -F 'write total := add(before, voteDelta)' "$scratch/vote" | grep -F 'depends on private: choice'
tail -1 "$scratch/vote" | grep -F 'two calls together reveal, what the person making the proof sees, or time and sender.'
"$cli" check tests/disclosure/authorized-event-guard.lean --public > "$scratch/event"
grep -F 'guard emitEvent' "$scratch/event" | grep -F 'depends on private: active'
grep -F 'emitEvent' "$scratch/event" | grep -F 'depends on private: nullifier'
"$cli" check examples/PrivateStateCounter.lean --public > "$scratch/counter"
grep -F 'PrivateStateCounter.lean:21:3  success requires' "$scratch/counter" | grep -F 'depends on private: previous'
if grep -F '$helper' "$scratch/counter"; then exit 1; fi
"$cli" check examples/EligibilityEscrowComposition.lean --public authorize > "$scratch/committed"
grep -F 'argument commitment beneficiary' "$scratch/committed"
grep -F 'success requires  assert eq(registeredBeneficiary, beneficiary)' "$scratch/committed" | grep -F 'depends on private: beneficiary'
if grep -F 'public input beneficiary' "$scratch/committed"; then exit 1; fi
"$cli" check examples/AggregateSerialization.lean --public reviewPayment > "$scratch/returns"
grep -F 'return commitment approval' "$scratch/returns"
echo 'Public owner, claim, vote, guarded event and wallet checks passed'
