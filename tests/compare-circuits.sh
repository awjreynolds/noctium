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
premise='yes, if Midnight gives the block time in Unix seconds at the place that our model assumes'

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

grep '^Vault.withdraw' "$scratch/faults.out" | head -1 >"$scratch/withdraw.out"
cat >"$scratch/expected" <<TEXT
Vault.withdraw: $line no. line 18, \`write total\`: the circuit computes \`amount\` for \`sum - amount\` again after line 17, and the comparison follows only the first copy
TEXT
diff "$scratch/expected" "$scratch/withdraw.out"
echo 'PASS a refusal names the line and the operation'

grep '^Vault.store' "$scratch/faults.out" >"$scratch/set.out"
cat >"$scratch/expected" <<TEXT
Vault.store: $line yes
Vault.store: $line no. line 11, \`write total\`: the circuit file sends another instruction to the ledger
Vault.store: $line no. line 10, \`entry store\`: the ledger plan file is not the plan that the compiler writes for this contract
TEXT
diff "$scratch/expected" "$scratch/set.out"
echo 'PASS a stale circuit file and a changed ledger plan give no yes'

sed 's/entry store/entry put/' "$scratch/Vault.lean" >"$scratch/Renamed.lean"
sed '/entry store/,/^  end$/d' "$scratch/Vault.lean" >"$scratch/Shorter.lean"
other() {
  {
    printf 'import proofs.EffectCallLine '
    cat "$scratch/$1.lean"
    printf '#compare_circuits "%s"\n' "$scratch/fresh"
  } >"$scratch/other.lean"
  refused "$scratch/other.out" "$scratch/other.out" \
    lake env lean -D Elab.async=false "$scratch/other.lean"
  grep -Fq "$2" "$scratch/other.out"
}
other Renamed 'Vault.put: the compiler wrote store in its place'
other Shorter 'Vault: the compiler wrote 2 entrypoints'
echo 'PASS files of another list of entries are refused'
