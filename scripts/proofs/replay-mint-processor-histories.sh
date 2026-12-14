#!/usr/bin/env bash
# Recheck four source-history shapes with the exact upstream mint processor.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
test -f "${NOCTIUM_MINT_PROOF_SRS:?set the official K15 SRS path}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-processor.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics
lake env lean proofs/ConfidentialTokenMintHistoryExamples.lean
mkdir "$scratch/artifacts"
mkdir "$scratch/cases"
lake env lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"
python3 -B scripts/proofs/check-confidential-token-mint.py \
  --artifacts "$scratch/artifacts"
lake env lean -o .lake/build/lib/lean/proofs/ConfidentialTokenMintProcessorScalar.olean \
  proofs/ConfidentialTokenMintProcessorScalar.lean
lake env lean -o .lake/build/lib/lean/proofs/ConfidentialTokenMintProcessorTyped.olean \
  proofs/ConfidentialTokenMintProcessorTyped.lean
lake env lean proofs/ConfidentialTokenMintProcessorStepSound.lean
cat > "$scratch/Coverage.lean" <<'EOF'
import proofs.ConfidentialTokenMintProcessorTyped

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected mint ZKIR path")
  OpenZeppelinPort.ConfidentialTokenMintProcessorTyped.runCoverage path
EOF
lake env lean --run "$scratch/Coverage.lean" \
  "$scratch/artifacts/OpenZeppelinPort.ConfidentialToken.mint.zkir"
NOCTIUM_MINT_ARTIFACTS="$scratch/artifacts" \
  NOCTIUM_MINT_CASE_DIR="$scratch/cases" \
  NOCTIUM_MINT_SOURCE_SHA256="$(shasum -a 256 examples/openzeppelin/ConfidentialToken.lean | cut -d ' ' -f 1)" \
  python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_upstream_history_matrix -- --ignored --exact --nocapture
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
