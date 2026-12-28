#!/bin/bash
set -euo pipefail
[[ $# == 1 && ! -e $1 && ! -L $1 ]] || { echo 'usage: prepare-owned.sh NEW_DIRECTORY' >&2; exit 2; }
source_dir=$(cd "$(dirname "$0")/../../examples/Owned" && pwd -P)
mkdir "$1"
cd "$1"
noctium new Owned
cd Owned
cp "$source_dir/Contract.lean" .
sed 's/^def tests :/def offlineTests :/' "$source_dir/Tests.lean" > Tests.lean
cat >> Tests.lean <<'LEAN'

def tests : List Test := offlineTests ++ [
  unit "local mint, transfer and wrong spender" do
    let a ← call (← start) (mint 1 2 40)
    let b ← call a (send 2 2 3 15)
    checkBooks b 25 15
    let c ← refuse b "wrong spender" (send 3 2 3 15)
    checkBooks c 25 15
]
LEAN
noctium test | tee ../test.log
grep -F 'PASS unit local mint, transfer and wrong spender' ../test.log
grep -F 'PASS compiled circuit replay (16 calls)' ../test.log
grep -F 'Mine.mint compiled replay: 7 accepted, 2 refused' ../test.log
grep -F 'Mine.transfer compiled replay: 3 accepted, 4 refused' ../test.log
noctium authority . locked
printf 'From %s run noctium localnet . --save-evidence\n' "$PWD"
