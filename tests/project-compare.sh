#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/noctium-dev-env.sh
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
scratch=$(mktemp -d)
trap 'rm -rf -- "${scratch:?}"' EXIT
line='circuit compared with contract:'
yes='yes, in our model of Midnight, for this entry and this circuit file'
premise="$yes, if Midnight gives the block time in Unix seconds at the place that our model assumes"

says() {
  grep -Fxq -- "$2" "$1" || {
    cat "$1" >&2
    echo "missing line: $2" >&2
    return 1
  }
}

cp -R examples/Escrow "$scratch/Escrow"
mkdir "$scratch/Vault" "$scratch/tools"
cat >"$scratch/Vault/Contract.lean" <<'LEAN'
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
cat >"$scratch/Vault/Tests.lean" <<'LEAN'
import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Vault
def tests : List Test := [
  unit "set the total" do
    let _ ← call (← Vault.deploy) (Vault.store (account := 1) (amount := 7))
]
LEAN

lake build +proofs.EffectCallLine >"$scratch/build.out" || {
  cat "$scratch/build.out" >&2
  exit 1
}
real_lake=$(command -v lake)
real_lean=$(command -v lean)
cat >"$scratch/tools/lake" <<SHELL
#!/usr/bin/env bash
printf '%s\n' "\$*" >>"$scratch/starts"
exec "$real_lake" "\$@"
SHELL
cat >"$scratch/tools/lean" <<SHELL
#!/usr/bin/env bash
if [[ \${!#} == */Tests.lean ]]; then printf '%s\n' "\$@" >"$scratch/test-args"; fi
exec "$real_lean" "\$@"
SHELL
chmod +x "$scratch/tools/lake" "$scratch/tools/lean"
PATH="$scratch/tools:$PATH" "$cli" check "$scratch/Vault/Contract.lean"
diff - "$scratch/starts" <<'TEXT'
--no-build -J query noctiumFrontend
TEXT
echo 'PASS check starts Lake once for a current library'
: >"$scratch/starts"
PATH="$scratch/tools:$PATH" "$cli" test "$scratch/Vault" >"$scratch/vault.out" || {
  cat "$scratch/vault.out"
  exit 1
}
diff - "$scratch/starts" <<'TEXT'
--no-build -J query noctiumFrontend
--no-build build +proofs.EffectCallLine
TEXT
echo 'PASS test starts Lake once for the frontend and once for the comparison'
grep -q '^--load-dynlib=' "$scratch/test-args"
says "$scratch/vault.out" "Vault.store: $line $yes"
says "$scratch/vault.out" "Vault.withdraw: $line no. line 18, \`write total\`: the circuit computes \
\`amount\` for \`sum - amount\` again after line 17, and the comparison follows only the first copy"

"$cli" test "$scratch/Escrow" >"$scratch/escrow.out"
says "$scratch/escrow.out" "Escrow.release: $line $premise"
says "$scratch/escrow.out" "Escrow.refund: $line $premise"
echo 'PASS noctium test compares the circuits of a project outside the repository'

cat >"$scratch/tools/lake" <<SHELL
#!/usr/bin/env bash
[[ \$1 == --no-build ]] && exit 1
exec "$real_lake" "\$@"
SHELL
chmod +x "$scratch/tools/lake"
PATH="$scratch/tools:$PATH" "$cli" test "$scratch/Vault" >"$scratch/unbuilt.out"
refused "$scratch/native.out" "$scratch/native.err" grep '^--load-dynlib=' "$scratch/test-args"
for entry in store withdraw; do
  says "$scratch/unbuilt.out" "Vault.$entry: $line no. Not compared: the comparison is not built. \
Run lake build +proofs.EffectCallLine in the checkout."
done
refused "$scratch/yes.out" "$scratch/yes.err" grep -F "$line yes" "$scratch/unbuilt.out"
echo 'PASS an unbuilt comparison gives no yes'

mkdir "$scratch/Alarm" "$scratch/faults"
cat >"$scratch/Alarm/Contract.lean" <<'LEAN'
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
end
LEAN
cat >"$scratch/Alarm/Tests.lean" <<'LEAN'
import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Pair
def tests : List Test := [
  unit "write the total" do
    let _ ← call (← Pair.deploy) (Pair.first (account := 1))
]
LEAN
cat >"$scratch/faults/lean" <<SHELL
#!/usr/bin/env bash
set -euo pipefail
[[ \${!#} == --stdin ]] || exec "$real_lean" "\$@"
request=\$(cat)
files=\$(sed -n 's/^#compare_circuits "\(.*\)" in Contract\$/\1/p' <<<"\$request")
copy=\$(mktemp -d "$scratch/copy.XXXXXXXX")
cp -R "\$files/." "\$copy"
FILES=\$copy bash -euc "\$FAULT"
"$real_lean" "\$@" <<<"\${request//"\$files"/\$copy}" | bash -euc "\${ANSWER:-cat}"
SHELL
chmod +x "$scratch/faults/lean"
with_fault() {
  local name=$1
  FAULT=$2 ANSWER=${3-} PATH="$scratch/faults:$PATH" "$cli" test "$scratch/Alarm" \
    >"$scratch/$name.out" 2>"$scratch/$name.err"
}
edit() {
  printf 'jq %q "$FILES/noctium.json" >"$FILES/new.json"; mv "$FILES/new.json" "$FILES/noctium.json"' "$1"
}
with_fault fresh ':' &
with_fault prior "mv \"\$FILES/Pair.first.zkir\" \"\$FILES/prior.zkir\"
cp \"\$FILES/Pair.second.zkir\" \"\$FILES/Pair.first.zkir\"
$(edit '.contracts[0].entrypoints[0].nativeCircuitFile = "prior.zkir"')" &
with_fault missing "$(edit 'del(.contracts[1])')" &
wait
with_fault twice "$(edit '.contracts += [.contracts[1]]')" &
with_fault plan 'printf " " >>"$FILES/Pair.first.impact.json"' &
with_fault absent 'rm "$FILES/Alarm.guarded.zkir"' &
wait
unused='no later statement uses the result of this time comparison'
grep -F "$line" "$scratch/fresh.out" >"$scratch/lines.out"
diff - "$scratch/lines.out" <<TEXT
Pair.first: $line $yes
Pair.second: $line $yes
Alarm.guarded: $line $premise
Alarm.before: $line no. line 28, \`blockTimeBefore(limit)\`: $unused
Alarm.atOrAfter: $line no. line 33, \`blockTimeAtOrAfter(limit)\`: $unused
TEXT
echo 'PASS each time test has the name that the source gives it'
all_refused() {
  grep -F "$line" "$scratch/$1.out" >"$scratch/lines.out"
  for entry in Pair.first Pair.second Alarm.guarded Alarm.before Alarm.atOrAfter; do
    echo "$entry: $line no. Not compared: $2"
  done | diff - "$scratch/lines.out"
}
all_refused prior 'noctium.json names prior.zkir in the place of Pair.first.zkir'
all_refused missing 'noctium.json does not list the contract Alarm'
all_refused twice 'noctium.json lists the contract Alarm 2 times'
all_refused plan 'the file Pair.first.impact.json is not the file of this build, its SHA-256 differs from noctium.json'
all_refused absent 'the file Alarm.guarded.zkir is absent'
echo 'PASS files of another build give every entry the same reason and no yes'

no_answer() {
  refused "$scratch/$1.out" "$scratch/$1.err" with_answer "$1" "$2"
  grep -Fq "the comparison gave no answer: $3" "$scratch/$1.err"
  refused "$scratch/none.out" "$scratch/none.err" grep -F "$line" "$scratch/$1.out"
}
with_answer() {
  FAULT=: ANSWER=$2 PATH="$scratch/faults:$PATH" "$cli" test "$scratch/Alarm"
}
no_answer silent 'grep -v "^Alarm.guarded"' "Alarm.guarded: $line 0 answers instead of one"
no_answer double 'sed p' "Pair.first: $line 2 answers instead of one"
no_answer crash 'cat >/dev/null; echo "error: planted"; exit 1' 'Lean exit 1: error: planted'
no_answer unknown 'sed "s/: yes/: maybe/"' "Pair.first: $line the answer is neither yes nor no"
echo 'PASS a missing, second or unreadable answer fails the command'
