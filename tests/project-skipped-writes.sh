#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/skipped-writes.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
cat >"$scratch/Contract.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit payment where
  public amount : UInt 16
end
noctium_contract Vault where
  cell total : UInt 16
  map balances : UInt 8 => UInt 16
  constructor() where
    initialize total := 6
  end
  entry withdraw uses payment where
    read total as held
    when amount <= held insert balances[1] := held - amount
    when amount <= held write total := held - amount
  end
  entry checked uses payment where
    read total as held
    assert amount <= held, "overdrawn"
    when amount <= held write total := held - amount
  end
  entry choose uses payment where
    read total as held
    if amount <= held then {
      write total := held - amount
    } else {
      write total := 0
    }
  end
  entry lateCheck uses payment where
    read total as held
    when amount <= held write total := amount
    assert amount <= held, "overdrawn"
  end
  entry nested uses payment where
    read total as held
    if amount <= held then {
      when amount < held write total := amount
    } else {
      when amount <= held write total := 0
    }
  end
end
LEAN
cat >"$scratch/Tests.lean" <<'LEAN'
import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Vault
def tests : List Test := [
  unit "withdraw seven from six" do
    let start ← Vault.deploy
    let after ← call start (Vault.withdraw 7)
    unless Vault.total after == some 6 do throw "balance changed"
    discard (call start (Vault.withdraw 6))
    discard (refuse start "overdrawn" (Vault.checked 7))
    discard (call start (Vault.choose 7))
    discard (call start (Vault.choose 6))
    discard (refuse start "overdrawn" (Vault.lateCheck 7))
    discard (call start (Vault.nested 6))
]
LEAN
.lake/build/bin/noctium test "$scratch" | tee "$scratch/report"
grep -Fxq '1 passed, 0 failed' "$scratch/report"
cat >"$scratch/expected" <<'TEXT'
Note: withdraw, line 14 skipped the write to balances because 'when' was false. An 'assert' would refuse this call.
Note: withdraw, line 15 skipped the write to total because 'when' was false. An 'assert' would refuse this call.
Note: nested, line 38 skipped the write to total because 'when' was false. An 'assert' would refuse this call.
TEXT
sed -n '/skipped the write/p' "$scratch/report" >"$scratch/notes"
diff -u "$scratch/expected" "$scratch/notes"
