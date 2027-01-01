#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/noctium-dev-env.sh
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
scratch=$(mktemp -d)
trap 'rm -rf -- "${scratch:?}"' EXIT
line='circuit compared with contract:'
yes='yes, in our model of Midnight, for this entry and this circuit file'
premise="$yes, if Midnight gives the block time in Unix seconds at the place that our model assumes"

cat >"$scratch/Vault.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit withdrawInputs where
  public account : UInt 8
  public amount : UInt 16
end
noctium_contract Vault where
  cell total : UInt 32
  map balances : UInt 8 => UInt 16
  entry store uses withdrawInputs where
    write total := amount
  end
  entry withdraw uses withdrawInputs where
    read balances[account] as held
    read total as sum
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
    when amount <= held write total := sum - amount
  end
end
LEAN
lake build +proofs.EffectCallLine >"$scratch/build.out" || {
  cat "$scratch/build.out" >&2
  exit 1
}
compiled() {
  "$cli" compile "$1" --target "$profile" --emit ledger --emit witness \
    "${@:3}" --output "$2" >/dev/null
}
sed 's/write total := amount/write total := account/' "$scratch/Vault.lean" \
  >"$scratch/Changed.lean"
compiled "$scratch/Vault.lean" "$scratch/fresh"
compiled "$scratch/Changed.lean" "$scratch/old"
compiled examples/Escrow/Contract.lean "$scratch/escrow" --emit standalone
cp -R "$scratch/fresh" "$scratch/circuit"
cp -R "$scratch/fresh" "$scratch/plan"
changed() {
  local name
  name=$(jq -er ".contracts[0].entrypoints[0].$2" "$scratch/old/noctium.json")
  cp "$scratch/old/$name" "$scratch/$1/$name"
}
changed circuit nativeCircuitFile
changed plan nativePlanFile
edit() {
  jq "${@:3}" "$2" "$scratch/$1/noctium.json" >"$scratch/edited.json"
  mv "$scratch/edited.json" "$scratch/$1/noctium.json"
}
digest() {
  local file
  file=$(jq -er ".contracts[0].entrypoints[0].$2File" "$scratch/$1/noctium.json")
  shasum -a 256 "$scratch/$1/$file" | cut -d' ' -f1
}
digests() {
  edit "$1" '.contracts[0].entrypoints[0] |=
    (.nativeCircuitSha256 = $circuit | .nativePlanSha256 = $plan)' \
    --arg circuit "$(digest "$1" nativeCircuit)" --arg plan "$(digest "$1" nativePlan)"
}
digests circuit
digests plan
for folder in circuit plan; do
  status=0
  diff -rq "$scratch/fresh" "$scratch/$folder" >/dev/null || status=$?
  [[ $status == 1 ]]
done
{
  printf 'import proofs.EffectCallLine '
  cat "$scratch/Vault.lean"
  for folder in fresh circuit plan; do
    printf '#eval IO.println "%s"\n#compare_circuits "%s"\n' "$folder" "$scratch/$folder"
  done
} >"$scratch/faults.lean"
lake env lean -D Elab.async=false "$scratch/faults.lean" >"$scratch/faults.out"
{
  printf 'import proofs.EffectCallLine '
  cat examples/Escrow/Contract.lean
  printf '#compare_circuits "%s"\n' "$scratch/escrow"
} >"$scratch/escrow.lean"
lake env lean -D Elab.async=false "$scratch/escrow.lean" >"$scratch/escrow.out"
cat >"$scratch/expected" <<TEXT
Escrow.release: $line $premise
Escrow.refund: $line $premise
TEXT
diff "$scratch/expected" "$scratch/escrow.out"
echo 'PASS the premise about the block time is named'

pausable=tests/compact/usual/Pausable/Contract.lean
compiled "$pausable" "$scratch/pausable" --emit standalone
{
  printf 'import proofs.EffectCallLine '
  cat "$pausable"
  printf '#compare_circuits "%s"\n' "$scratch/pausable"
} >"$scratch/pausable.lean"
lake env lean -D Elab.async=false "$scratch/pausable.lean" >"$scratch/pausable.out"
cat >"$scratch/expected" <<TEXT
Pausable.balanceOf: $line $yes
Pausable.pause: $line $yes
TEXT
diff "$scratch/expected" "$scratch/pausable.out"
echo 'PASS both Pausable entries match their circuits'

grep '^Vault.withdraw' "$scratch/faults.out" | head -1 >"$scratch/withdraw.out"
cat >"$scratch/expected" <<TEXT
Vault.withdraw: $line $yes
TEXT
diff "$scratch/expected" "$scratch/withdraw.out"
echo 'PASS both guarded subtractions match the contract'

grep '^Vault.store' "$scratch/faults.out" >"$scratch/set.out"
cat >"$scratch/expected" <<TEXT
Vault.store: $line $yes
Vault.store: $line no. line 11, \`write total\`: the circuit file sends another instruction to the ledger
Vault.store: $line no. line 10, \`entry store\`: the ledger plan file is not the plan that the compiler writes for this contract
TEXT
diff "$scratch/expected" "$scratch/set.out"
echo 'PASS a stale circuit file and a changed ledger plan give no yes'

cat >"$scratch/Pair.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit choice where
  public account : UInt 8
end
noctium_contract Pair where
  cell total : UInt 8
  entry first uses choice where
    write total := account
  end
  entry second uses choice where
    write total := 7
  end
end
noctium_contract Alarm where
  sealed cell deadline : UInt 64
  cell total : UInt 8
  constructor(d : UInt 64) where
    initialize deadline := d
  end
  entry guarded uses choice where
    read deadline as limit
    blockTimeAtOrAfter(limit) as late
    when late write total := account
  end
  entry before uses choice where
    read deadline as limit
    blockTimeBefore(limit) as unused
    write total := account
  end
  entry atOrAfter uses choice where
    read deadline as limit
    blockTimeAtOrAfter(limit) as unused
    write total := account
  end
  entry after uses choice where
    read deadline as limit
    blockTimeAfter(limit) as unused
    write total := account
  end
  entry atOrBefore uses choice where
    read deadline as limit
    blockTimeAtOrBefore(limit) as unused
    write total := account
  end
end
LEAN
compiled "$scratch/Pair.lean" "$scratch/built"
compiled "$scratch/Pair.lean" "$scratch/listed" --emit standalone
cases=()
reasons=()
fault() {
  cp -R "$scratch/${3-built}" "$scratch/$1"
  cases+=("$1")
  reasons+=("$2")
}
other='is not the file of this build, its SHA-256 differs from noctium.json'

fault plan-field "the file Pair.first.impact.json $other"
jq '.circuit.file = "choice.zkir"' "$scratch/built/Pair.first.impact.json" \
  >"$scratch/plan-field/Pair.first.impact.json"
fault prior 'noctium.json names prior.zkir in the place of Pair.first.zkir'
mv "$scratch/prior/Pair.first.zkir" "$scratch/prior/prior.zkir"
cp "$scratch/built/Pair.second.zkir" "$scratch/prior/Pair.first.zkir"
edit prior '.contracts[0].entrypoints[0].nativeCircuitFile = "prior.zkir"'
fault contract-missing 'noctium.json does not list the contract Alarm'
edit contract-missing 'del(.contracts[1])'
fault contract-twice 'noctium.json lists the contract Alarm 2 times'
edit contract-twice '.contracts += [.contracts[1]]'
fault contract-other 'noctium.json lists the contract Other, and the source does not have it'
edit contract-other '.contracts += [.contracts[1] | .name = "Other"]'
fault entry-missing 'noctium.json does not list the entry Pair.second'
edit entry-missing 'del(.contracts[0].entrypoints[1])'
fault entry-twice 'noctium.json lists the entry Pair.second 2 times'
edit entry-twice '.contracts[0].entrypoints += [.contracts[0].entrypoints[1]]'
fault entry-renamed 'noctium.json lists the entry Pair.other, and the source does not have it'
edit entry-renamed '.contracts[0].entrypoints += [.contracts[0].entrypoints[1] | .name = "other"]'
fault absent 'the file Pair.second.zkir is absent'
rm "$scratch/absent/Pair.second.zkir"
fault renamed 'the file Pair.second.impact.json is absent'
mv "$scratch/renamed/Pair.second.impact.json" "$scratch/renamed/other.json"
fault exchanged "the file Pair.second.zkir $other"
cp "$scratch/built/Pair.first.zkir" "$scratch/exchanged/Pair.second.zkir"
fault file-twice 'noctium.json lists the file Pair.first.zkir 2 times'
edit file-twice '.artifacts += [.artifacts[0]]'
fault file-missing 'noctium.json does not list the file Pair.first.zkir'
edit file-missing '.artifacts |= map(select(.file != "Pair.first.zkir"))'
fault no-manifest 'the file noctium.json is absent'
rm "$scratch/no-manifest/noctium.json"
fault bad-manifest 'noctium.json is not readable'
echo '{' >"$scratch/bad-manifest/noctium.json"
fault standalone-absent 'the file choice.zkir is absent' listed
rm "$scratch/standalone-absent/choice.zkir"
fault standalone-missing 'noctium.json does not list the file choice.zkir' listed
edit standalone-missing '.artifacts |= map(select(.role != "standalone"))'

cp -R "$scratch/built" "$scratch/stale-field"
cp "$scratch/plan-field/Pair.first.impact.json" "$scratch/stale-field/Pair.first.impact.json"
digests stale-field

pair_yes="Pair.first: $line $yes
Pair.second: $line $yes"
unused='no later statement uses the result of this time comparison'
alarm() {
  cat <<TEXT
Alarm.guarded: $line $premise
Alarm.before: $line no. line 28, \`blockTimeBefore(limit)\`: $unused
Alarm.atOrAfter: $line no. line 33, \`blockTimeAtOrAfter(limit)\`: $unused
Alarm.after: $line no. line 38, \`blockTimeAfter(limit)\`: $unused
Alarm.atOrBefore: $line no. line 43, \`blockTimeAtOrBefore(limit)\`: $unused
TEXT
}
entries=(Pair.first Pair.second Alarm.guarded Alarm.before Alarm.atOrAfter Alarm.after Alarm.atOrBefore)
{
  printf 'import proofs.EffectCallLine '
  cat "$scratch/Pair.lean"
  printf '#compare_circuits "%s"\n' "$scratch/built" "$scratch/listed" "$scratch/stale-field"
  printf '#compare_circuits "%s"\n' "${cases[@]/#/$scratch/}"
} >"$scratch/all.lean"
{
  echo "$pair_yes"
  alarm
  echo "$pair_yes"
  alarm
  echo "Pair.first: $line no. line 8, \`entry first\`: the ledger plan file is not the plan that the compiler writes for this contract"
  echo "Pair.second: $line $yes"
  alarm
  for reason in "${reasons[@]}"; do
    for entry in "${entries[@]}"; do echo "$entry: $line no. Not compared: $reason"; done
  done
} >"$scratch/expected"
lake env lean -D Elab.async=false "$scratch/all.lean" >"$scratch/all.out"
diff "$scratch/expected" "$scratch/all.out"
echo 'PASS an unused time test has the name that the source gives it'
echo "PASS ${#reasons[@]} faults in the files of a build give a reason for every entry"

printf 'import proofs.EffectCallLine\n#compare_circuits "%s"\n' "$scratch/built" \
  >"$scratch/empty.lean"
refused "$scratch/empty.out" "$scratch/empty.out" lake env lean "$scratch/empty.lean"
grep -Fq 'the source declares no contract' "$scratch/empty.out"
echo 'PASS a source without a contract is an error'
