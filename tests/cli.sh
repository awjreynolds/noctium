#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

expect_failure() {
  refused "$scratch/stdout" "$scratch/stderr" "$@"
}

"$cli" --version

for project in Token Ballot; do
  cp "examples/$project/Contract.lean" "$scratch/$project.lean"
  cat >>"$scratch/$project.lean" <<'LEAN'

run_cmd do
  let count := (← Lean.getEnv).header.moduleNames.size
  if count > 1500 then throwError "frontend loaded {count} modules, expected at most 1500"
LEAN
done
"$cli" check "$scratch/Token.lean"
"$cli" compile "$scratch/Ballot.lean" --output "$scratch/ballot"

"$cli" check examples/PrivateClaim.lean

# The workspace already owns the Noctium namespace. A nested lake env
# would hide this isolated module behind the workspace build directory.
mkdir -p "$scratch/imports/Noctium"
ln -s "$PWD"/.lake/build/lib/lean/Noctium/* "$scratch/imports/Noctium/"
printf 'def isolatedImportProbe : Nat := 1\n' > "$scratch/imports/Noctium/IsolatedImportProbe.lean"
lean --root="$scratch/imports" -o "$scratch/imports/Noctium/IsolatedImportProbe.olean" \
  "$scratch/imports/Noctium/IsolatedImportProbe.lean"
{ printf 'import Noctium.IsolatedImportProbe\n'; cat examples/PrivateClaim.lean; } > "$scratch/isolated.lean"
NOCTIUM_USE_LEAN_PATH=1 LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)" \
  "$cli" check "$scratch/isolated.lean"

"$cli" compile examples/PrivateClaim.lean --output "$scratch/first"
mkdir "$scratch/second"
"$cli" compile examples/PrivateClaim.lean --output "$scratch/second/"
expect_failure "$cli" compile examples/BoundedScalars.lean --output "$scratch/first"
grep -F 'must be a new or empty directory' "$scratch/stderr" > /dev/null
diff -r "$scratch/first" "$scratch/second"
test -f "$scratch/first/claimRelation.zkir"
test -f "$scratch/first/PrivateClaim.claim.zkir"
test -f "$scratch/first/PrivateClaim.claim.impact.json"
test -f "$scratch/first/noctium.json"
python3 - "$scratch/first" <<'PYTHON'
import json
import sys
from pathlib import Path

root = Path(sys.argv[1])
metadata = json.loads((root / "noctium.json").read_text())
checks = metadata["contracts"][0]["entrypoints"][0]["assertionDiagnostics"]
assert [row["message"] for row in checks] == [
    "computedRoot does not match root", "computedNullifier does not match suppliedNullifier",
    "claim root changed", "campaign changed", "nullifier already spent",
]
assert checks[:2] == metadata["circuits"][0]["assertionDiagnostics"]
for artifact in root.glob("*.zkir"):
    assert all(row["message"] not in artifact.read_text() for row in checks)
print("PASS circuit and ledger diagnostics stay outside ZKIR")
PYTHON
grep -F '"deployable": false' "$scratch/first/noctium.json" > /dev/null
grep -F '"ledger": "10.1.0.0-rc.2"' "$scratch/first/noctium.json" > /dev/null
grep -F '"nativeCircuitFile": "PrivateClaim.claim.zkir"' "$scratch/first/noctium.json" > /dev/null
grep -F '"nativeCircuitQualified": false' "$scratch/first/noctium.json" > /dev/null
grep -F '"nativePlanFile": "PrivateClaim.claim.impact.json"' "$scratch/first/noctium.json" > /dev/null
lake env lean --run tests/Impact.lean --zkir > "$scratch/reference.zkir"
node --input-type=module - "$scratch/first/PrivateClaim.claim.zkir" "$scratch/reference.zkir" <<'JS'
import { readFileSync } from 'node:fs';
import { deepStrictEqual } from 'node:assert';
const [generated, reference] = process.argv.slice(2).map(path => JSON.parse(readFileSync(path, 'utf8')));
deepStrictEqual(generated, reference, 'Lean source entrypoint differs from the native reference fixture');
deepStrictEqual(generated.do_communications_commitment, true);
JS
node --input-type=module - "$scratch/first/PrivateClaim.claim.impact.json" <<'JS'
import { readFileSync } from 'node:fs';
import { deepStrictEqual, ok } from 'node:assert';
const plan = JSON.parse(readFileSync(process.argv[2], 'utf8'));
deepStrictEqual(plan.schemaVersion, 2);
deepStrictEqual(plan.circuit.sharedBindings, []);
deepStrictEqual(plan.contractName, 'PrivateClaim');
deepStrictEqual(plan.entrypoint, 'claim');
deepStrictEqual(plan.nativeCircuitFile, 'PrivateClaim.claim.zkir');
deepStrictEqual(plan.operations[0], { op: 'push', storage: false, alignment: 'field', expression: { tag: 'reference', name: 'root' } });
deepStrictEqual(plan.circuit.inputs.find(value => value.name === 'secret').visibility, 'private');
deepStrictEqual(plan.circuit.outputs[0].expression, { tag: 'reference', name: 'suppliedNullifier' });
ok(plan.circuit.constraints.length > 0);
deepStrictEqual(plan.reads.map(value => value.name), ['root', 'campaign', 'suppliedNullifier', 'storedRoot', 'storedCampaign', '_noctium_absence_5']);
JS

cat > "$scratch/incomplete-command.lean" <<'LEAN'
import Lean
private def loaded : Except String Nat := .error "not loaded"
open Lean Elab Command in
elab "incomplete_command" : command => match loaded with | .ok _ => pure ()
incomplete_command
LEAN
crash_status=0
"$cli" check "$scratch/incomplete-command.lean" > "$scratch/stdout" 2> "$scratch/stderr" || crash_status=$?
[[ $crash_status == 1 ]]
grep -F 'noctium: error: Lean stopped with exit code' "$scratch/stderr" > /dev/null
grep -F 'Check the Lean toolchain and system resource logs.' "$scratch/stderr" > /dev/null

cat > "$scratch/later-error.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit valid where
  public value : Native
  output result : Native := value
end
noctium_circuit invalid where
  private secret : Native
  assert secret, "secret must hold"
end
LEAN
expect_failure "$cli" compile "$scratch/later-error.lean" --output "$scratch/later-output"
grep -F 'Noctium expression type mismatch' "$scratch/stdout" > /dev/null
test ! -e "$scratch/later-output"

cat > "$scratch/early-exit.lean" <<'LEAN'
import Noctium.Frontend
run_cmd liftM (IO.Process.exit 0 : IO Unit)
LEAN
expect_failure "$cli" compile "$scratch/early-exit.lean" --output "$scratch/early-output"
grep -F 'Lean exited before producing Noctium artifacts' "$scratch/stderr" > /dev/null
test ! -e "$scratch/early-output"
test -z "$(find "$scratch" -maxdepth 1 -type d -name '.noctium-*' -print)"

cat > "$scratch/traversal.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit «../escape» where
  public value : Native
  output result : Native := value
end
LEAN
expect_failure "$cli" compile "$scratch/traversal.lean" --output "$scratch/traversal-output"
grep -F 'not a safe artifact filename' "$scratch/stdout" > /dev/null
test ! -e "$scratch/traversal-output"
test ! -e "$scratch/escape.zkir"

cat > "$scratch/entry-traversal.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit relation where
  public value : Native
  output result : Native := value
end
noctium_contract SafeContract where
  entry «../escape» uses relation where
  end
end
LEAN
expect_failure "$cli" compile "$scratch/entry-traversal.lean" --output "$scratch/entry-traversal-output"
grep -F 'not a safe artifact filename' "$scratch/stdout" > /dev/null
test ! -e "$scratch/entry-traversal-output"

cat > "$scratch/collision.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
namespace Collision
noctium_circuit claim where
  public value : Native
  output result : Native := value
end
end Collision
noctium_contract Collision where
  entry claim uses Collision.claim where
  end
end
LEAN
expect_failure "$cli" compile "$scratch/collision.lean" --output "$scratch/collision-output"
grep -F "generated artifact filenames collide: 'Collision.claim.zkir' (ledger and standalone)" "$scratch/stdout" > /dev/null
test ! -e "$scratch/collision-output"

cat > "$scratch/letter-case.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit claim where
  public amount : UInt 16
end
noctium_circuit Claim where
  public deadline : UInt 16
end
LEAN
expect_failure "$cli" compile "$scratch/letter-case.lean" --output "$scratch/letter-case-output"
grep -F "generated artifact filenames differ only in letter case: 'Claim.zkir' and 'claim.zkir'" "$scratch/stdout" > /dev/null
test ! -e "$scratch/letter-case-output"

sed 's/noctium_contract Collision where/noctium_contract CollisionOther where/' \
  "$scratch/collision.lean" > "$scratch/collision-control.lean"
"$cli" compile "$scratch/collision-control.lean" --output "$scratch/collision-control-output"
test -f "$scratch/collision-control-output/Collision.claim.zkir"
test -f "$scratch/collision-control-output/CollisionOther.claim.zkir"

mkdir -p "$scratch/imports"
cat > "$scratch/imports/ImportedCircuitLibrary.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
namespace ImportedCircuitLibrary
noctium_circuit claimRelation where
  public value : Native
  output result : Native := value
end
noctium_circuit unusedRelation where
  public value : Native
  output result : Native := value
end
end ImportedCircuitLibrary
LEAN
# Compile the imported source into a separate Lean module, as normal import
# resolution requires. The Noctium CLI then consumes one registered circuit.
lake env lean --root="$scratch/imports" -o "$scratch/imports/ImportedCircuitLibrary.olean" \
  "$scratch/imports/ImportedCircuitLibrary.lean"

cat > "$scratch/imported.lean" <<'LEAN'
import ImportedCircuitLibrary
import Noctium.Frontend
open scoped Noctium
noctium_contract ImportedCircuitContract where
  cell total : Native
  entry claim uses ImportedCircuitLibrary.claimRelation where
    write total := result
  end
end
LEAN
env LEAN_PATH="$scratch/imports:$PWD/.lake/build/lib/lean" \
  "$cli" compile "$scratch/imported.lean" --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --output "$scratch/imported-output"
test -f "$scratch/imported-output/ImportedCircuitLibrary.claimRelation.zkir"
test -f "$scratch/imported-output/ImportedCircuitContract.claim.impact.json"
test ! -e "$scratch/imported-output/ImportedCircuitLibrary.unusedRelation.zkir"
{
  cat "$scratch/imports/ImportedCircuitLibrary.lean"
  sed -n '/^noctium_contract /,$p' "$scratch/imported.lean"
} > "$scratch/combined.lean"
"$cli" compile "$scratch/combined.lean" --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --output "$scratch/combined-output"
cmp "$scratch/imported-output/ImportedCircuitContract.claim.zkir" \
  "$scratch/combined-output/ImportedCircuitContract.claim.zkir"
node - "$scratch/imported-output/noctium.json" <<'JS'
const fs = require('node:fs');
const manifest = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
if (manifest.circuits.length !== 1 ||
    manifest.circuits[0].name !== 'ImportedCircuitLibrary.claimRelation') {
  throw new Error('compiler did not emit only the explicitly selected imported circuit');
}
const [contract] = manifest.contracts;
if (contract.name !== 'ImportedCircuitContract' ||
    contract.entrypoints[0].circuit !== 'ImportedCircuitLibrary.claimRelation') {
  throw new Error('imported circuit identity changed in the compiled contract');
}
if (contract.entrypoints[0].nativeCircuitQualified !== false || manifest.deployable !== false) {
  throw new Error('imported source proof provenance was overstated');
}
JS

cat > "$scratch/unresolved-imported.lean" <<'LEAN'
import ImportedCircuitLibrary
import Noctium.Frontend
open scoped Noctium
noctium_contract UnresolvedImportedCircuitContract where
  entry claim uses ImportedCircuitLibrary.missingRelation where
  end
end
LEAN
expect_failure env LEAN_PATH="$scratch/imports:$PWD/.lake/build/lib/lean" \
  "$cli" compile "$scratch/unresolved-imported.lean" --output "$scratch/unresolved-imported-output"
grep -F 'entrypoint requires a registered Noctium circuit' "$scratch/stdout" > /dev/null
test ! -e "$scratch/unresolved-imported-output"

cat > "$scratch/empty.lean" <<'LEAN'
import Noctium.Frontend
LEAN
expect_failure "$cli" check "$scratch/empty.lean"
expect_failure "$cli" check "$scratch/missing.lean"
expect_failure "$cli" check examples/PrivateClaim.lean --target "$scratch/missing.json"
expect_failure "$cli" check examples/PrivateClaim.lean --adapter compact
expect_failure "$cli" compile examples/PrivateClaim.lean --adapter unknown
expect_failure "$cli" compile examples/PrivateClaim.lean --adapter compact --output "$scratch/removed-adapter"
grep -F "unexpected argument '--adapter'" "$scratch/stderr" > /dev/null
test ! -e "$scratch/removed-adapter"
test -z "$(find "$scratch/first" -type f -name '*.compact' -print)"
echo "CLI conformance checks passed"
