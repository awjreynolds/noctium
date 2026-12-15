#!/usr/bin/env bash
# Recheck four source-history shapes with the exact upstream mint processor.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
test -f "${NOCTIUM_MINT_PROOF_SRS:?set the official K15 SRS path}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-processor.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
python3 -B - "$scratch" <<'PY'
from pathlib import Path
import sys

scratch = Path(sys.argv[1])
seen = set()
visiting = set()
local_order = []
lake_roots = {'Noctium.Cli', 'Noctium.Compiler', 'Noctium.Frontend', 'Noctium.Semantics'}

def visit(module):
    if module in seen:
        return
    if module in visiting:
        raise SystemExit(f'cyclic mint proof import: {module}')
    if module in ('Lean', 'Init') or module.startswith(('Lean.', 'Init.')):
        return
    if not module.startswith(('Noctium.', 'proofs.', 'examples.')):
        raise SystemExit(f'unreviewed mint proof import: {module}')
    source = Path(module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise SystemExit(f'missing mint proof source: {source}')
    if module.startswith('Noctium.') and not module.startswith('Noctium.Verification.'):
        lake_roots.add(module)
        seen.add(module)
        return  # Lake builds the complete core dependency graph.
    visiting.add(module)
    for line in source.read_text().splitlines():
        if line.startswith('import '):
            for dependency in line.split()[1:]:
                visit(dependency)
    visiting.remove(module)
    seen.add(module)
    if module.startswith('Noctium.Verification.'):
        lake_roots.add(module)
    else:
        local_order.append(str(source))

visit('proofs.ConfidentialTokenMintHistoryExamples')
visit('proofs.ConfidentialTokenMintProcessorSound')
visit('proofs.ConfidentialTokenMintRustImpactRefinement')
assert len([p for p in local_order if p.startswith('examples/')]) == 1
assert len([p for p in local_order if p.startswith('proofs/')]) == 38
assert len([m for m in lake_roots if m.startswith('Noctium.Verification.')]) == 11
(scratch / 'lake-roots').write_text('\n'.join(sorted(lake_roots)) + '\n')
(scratch / 'local-order').write_text('\n'.join(local_order) + '\n')
print(f'mint source closure: {len(lake_roots)} Lake roots, {len(local_order)} isolated modules')
PY
lake_roots=()
while IFS= read -r module; do lake_roots+=("$module"); done < "$scratch/lake-roots"
lake build "${lake_roots[@]}"
mkdir "$scratch/artifacts"
mkdir "$scratch/cases"
lake env lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"
python3 -B scripts/proofs/check-confidential-token-mint.py \
  --artifacts "$scratch/artifacts"
mkdir -p "$scratch/oleans"
# Rebuild the full source example and proof import closure inside the owned
# package root. Lean resolves imports from this root before shared caches.
base_lean_path=$(lake env printenv LEAN_PATH)
isolated_lean() {
  lake env env LEAN_PATH="$scratch/oleans:$base_lean_path" lean "$@"
}
while IFS= read -r source; do
  target="$scratch/oleans/${source%.lean}.olean"
  test ! -e "$target" && test ! -L "$target"
  mkdir -p "$(dirname "$target")"
  shasum -a 256 "$source"
  isolated_lean -o "$target" "$source"
  test -s "$target" && test ! -L "$target"
done < "$scratch/local-order"
cat > "$scratch/Controls.lean" <<'EOF'
import proofs.ConfidentialTokenMintProcessorWhole
import proofs.ConfidentialTokenMintRustImpactRefinement
import Lean

open Lean
run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement.rustImpactStep_refines,
    ``OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement.rustImpactRows_refines,
    ``OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement.rustImpactRows_refines_checked_preimage,
    ``OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement.rustImpactRows_refines_mint_checked_output]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unapproved axiom {axiomName} in {root}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected mint ZKIR path")
  OpenZeppelinPort.ConfidentialTokenMintRelation.run path
  OpenZeppelinPort.ConfidentialTokenMintProcessorTyped.runCoverage path
  OpenZeppelinPort.ConfidentialTokenMintProcessorWhole.runProjectionControls path
EOF
isolated_lean --run "$scratch/Controls.lean" \
  "$scratch/artifacts/OpenZeppelinPort.ConfidentialToken.mint.zkir"
NOCTIUM_MINT_ARTIFACTS="$scratch/artifacts" \
  NOCTIUM_MINT_CASE_DIR="$scratch/cases" \
  NOCTIUM_MINT_SOURCE_SHA256="$(shasum -a 256 examples/openzeppelin/ConfidentialToken.lean | cut -d ' ' -f 1)" \
  python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_upstream_history_matrix -- --ignored --exact --nocapture
if [[ "$PWD" == */build/worktrees/* ]]; then
  cache_root=$(cd ../../.. && pwd)
else
  cache_root=$PWD
fi
if [[ -d "$cache_root/build/toolchains/cargo" && -d "$cache_root/build/toolchains/rustup" ]]; then
  export CARGO_HOME="$cache_root/build/toolchains/cargo"
  export RUSTUP_HOME="$cache_root/build/toolchains/rustup"
  export PATH="$CARGO_HOME/bin:$PATH"
  export CARGO_NET_OFFLINE=true
fi
export CARGO_TARGET_DIR="$cache_root/runtime/target"
cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked --offline \
  --no-default-features --features zkir-321 --example mint_processor_oracle
python3 -B - "$CARGO_TARGET_DIR/debug/examples/mint_processor_oracle" <<'PY'
import hashlib
import json
import subprocess
import sys

sidecar = sys.argv[1]
def call(request):
    raw = json.dumps(request, sort_keys=True, separators=(',', ':'))
    result = subprocess.run([sidecar], input=raw, text=True, capture_output=True)
    if result.returncode:
        return None
    response = json.loads(result.stdout)
    assert result.stdout == json.dumps(response, sort_keys=True, separators=(',', ':'))
    return response

one = '01' + '00' * 31
zero = '00' * 32
generator = {'x': 'e56fd518a3fe2d515f37be7f655c3104eef572b1e37ed35ea31c123a67c4a53e',
             'y': 'cb550cd538ea0cc1138480408e6eaab9b36c613f0dd3f7784fdb6eea837b1357'}
assert call({'op': 'mulGenerator', 'scalar': one}) == generator
assert call({'op': 'fromCoordinates', **generator}) == generator
assert call({'op': 'valid', **generator}) == {'valid': True}
assert call({'op': 'encode', 'scalar': one}) == {'native': one}
assert call({'op': 'hash', 'bytes': one}) == {'bytes': hashlib.sha256(bytes.fromhex(one)).hexdigest()}
assert call({'op': 'fromCoordinates', 'x': zero, 'y': zero}) is None
assert call({'op': 'valid', 'x': 'bad', 'y': zero}) is None
assert call({'op': 'hash', 'bytes': '00', 'extra': 1}) is None
print('mint sidecar: pinned generator, epoch hash, encoding and malformed requests passed')
PY
isolated_lean --run scripts/proofs/ConfidentialTokenMintProcessorAgreement.lean \
  "$CARGO_TARGET_DIR/debug/examples/mint_processor_oracle" \
  "$scratch/artifacts/OpenZeppelinPort.ConfidentialToken.mint.zkir" \
  "$scratch/cases/mint-0-0.json" "$scratch/cases/mint-0-1.json" \
  "$scratch/cases/mint-1-0.json" "$scratch/cases/mint-1-1.json"
python3 -B - "$scratch" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

scratch = Path(sys.argv[1])
source = hashlib.sha256(Path('examples/openzeppelin/ConfidentialToken.lean').read_bytes()).hexdigest()
artifact = hashlib.sha256((scratch / 'artifacts/OpenZeppelinPort.ConfidentialToken.mint.zkir').read_bytes()).hexdigest()
files = sorted((scratch / 'cases').glob('mint-*.json'))
assert len(files) == 4, 'expected four fresh history cases'
seen = set()
receipt = hashlib.sha256()
for path in files:
    raw = path.read_bytes()
    case = json.loads(raw)
    assert raw == json.dumps(case, sort_keys=True, separators=(',', ':')).encode(), 'noncanonical case JSON'
    assert case['sourceSha256'] == source and case['artifactSha256'] == artifact
    flags = (case['memoPresent'], case['epochPresent'])
    assert flags not in seen
    seen.add(flags)
    assert case['schema'] == 1 and case['verified'] is True
    assert len(case['headerInputs']) == 3
    assert len(case['impactSkips']) == len(case['proofSkips']) == 75
    assert case['impactSkips'] == case['proofSkips']
    assert len(case['statementFromImpact']) == len(case['proofPublicFields']) == 300
    assert case['statementFromImpact'] == case['proofPublicFields']
    assert case['activeTape'] == [field for group in case['activeGroups'] for field in group]
    for name in ('headerInputs', 'publicTape', 'privateTape', 'activeTape', 'proofPublicFields'):
        assert all(len(field) == 64 for field in case[name]), name
    receipt.update(raw)
print('mint processor cases: four verified; source=' + source +
      '; artifact=' + artifact + '; caseDigest=' + receipt.hexdigest() +
      '; public/private/active lengths=' +
      ','.join(f"{len(json.loads(path.read_bytes())['publicTape'])}/"
               f"{len(json.loads(path.read_bytes())['privateTape'])}/"
               f"{len(json.loads(path.read_bytes())['activeTape'])}" for path in files))
PY
