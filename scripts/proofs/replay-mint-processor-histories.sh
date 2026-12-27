#!/usr/bin/env bash
# Recheck four source-history shapes with the exact upstream mint processor.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
test -f "${NOCTIUM_MINT_PROOF_SRS:?set the official K15 SRS path}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-processor.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
source scripts/proofs/mint-source-closure.sh proofs.ConfidentialTokenMintHistoryExamples \
  proofs.ConfidentialTokenMintProcessorReplay proofs.ConfidentialTokenMintRustImpactRefinement \
  proofs.ConfidentialTokenMintProcessorCases proofs.BoundedScalarsProcessorReuse
test "$(grep -c '^examples/' "$scratch/local-order")" = 2
test "$(grep -c '^proofs/' "$scratch/local-order")" = 64
grep -Fxq 'proofs/ConfidentialTokenPlanState.lean' "$scratch/local-order"
# The Bytes32 chunk proof uses source_low31 from the balance construction.
grep -Fxq 'proofs/ConfidentialTokenMintBalanceConstruction.lean' "$scratch/local-order"
test "$(grep -c '^Noctium\.Verification\.' "$scratch/lake-roots")" = 13

# The paired source replay checks both modes. Exercise the opt-in compiler
# output through all four upstream proof histories using the same byte pins.
# Reuse the shared compiler built by mint-source-closure for 48 lowerings.
check_token_rewrites() {
  local lib=.lake/build/lib/libnoctium_Noctium
  case "$(uname -s)" in
    Darwin) set -- "--load-dynlib=$lib.dylib" ;;
    Linux) set -- "--load-dynlib=$lib.so" ;;
  esac
  isolated_lean "$@" --run scripts/proofs/ConfidentialTokenRewriteChecks.lean
}
check_token_rewrites
mkdir "$scratch/cases"
isolated_lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --dedup-range-checks --emit ledger --emit witness --output "$scratch/artifacts"
python3 -B scripts/proofs/check-confidential-token-mint.py --artifacts "$scratch/artifacts"
# Mint has one comparison. Exercise both real replacements in BoundedScalars.
emit_scalars() {
  local mode=$1
  shift
  isolated_lean --run NoctiumMain.lean compile examples/BoundedScalars.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger "$@" --output "$scratch/$mode"
}
emit_scalars baseline
emit_scalars optimized --dedup-range-checks
cat > "$scratch/Controls.lean" <<'EOF'
import proofs.ConfidentialTokenMintProcessorWhole
import proofs.BoundedScalarsProcessorReuse
import proofs.ConfidentialTokenMintProcessorReplay
import proofs.ConfidentialTokenMintInputCursors
import proofs.ConfidentialTokenMintBitProcessor
import proofs.ConfidentialTokenMintRustScalar
import proofs.ConfidentialTokenMintProcessorCases
import proofs.ConfidentialTokenMintRustImpactRefinement
import Lean

open Lean
run_cmd do
  let roots := [
    ``Noctium.Backend.RangeDedup.run_push,
    ``Noctium.Backend.RangeDedup.removeDuplicateAssertions_push,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.range_preserves_array,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.assertions_preserve_array,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.passes_preserve,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.lowerings_preserve,
    ``Noctium.Backend.RangeDedup.reuseComparisons_push,
    ``Noctium.BoundedScalarsProcessorReuse.execution_preserved,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.checkComparisons_sound,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.reuse_preserves_array,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.emitted_copy,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.duplicate_step,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.reuse_preserves_run,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.emitted_pair_preserves_run,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.missing_source_rejected,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorComparison.occupied_destination_rejected,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorReplay.runFinished_replays_partial_impact,
    ``OpenZeppelinPort.ConfidentialTokenMintInputCursors.exact_transcripts,
    ``OpenZeppelinPort.ConfidentialTokenMintByteBits.byteBits_eq,
    ``OpenZeppelinPort.ConfidentialTokenMintRustBits.resolve_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintRustBits.rebuild_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintBitProcessor.finished_eq,
    ``OpenZeppelinPort.ConfidentialTokenMintRustScalar.checked_finished_eq,
    ``OpenZeppelinPort.ConfidentialTokenMintJubjubConversion.padded_value,
    ``OpenZeppelinPort.ConfidentialTokenMintJubjubConversion.round_trip,
    ``OpenZeppelinPort.ConfidentialTokenMintJubjubConversion.mint_amount_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintRustDigest.hashBytes_eq,
    ``OpenZeppelinPort.ConfidentialTokenMintRustDigest.digest_roundtrip,
    ``OpenZeppelinPort.ConfidentialTokenMintRustDigest.outputs_injective,
    ``OpenZeppelinPort.ConfidentialTokenMintRustDigest.hashBytes_injective,
    ``OpenZeppelinPort.ConfidentialTokenMintRustScalar.insert_finished,
    ``OpenZeppelinPort.ConfidentialTokenMintRustPoint.accepted_finished,
    ``OpenZeppelinPort.ConfidentialTokenMintRustPoint.admission,
    ``OpenZeppelinPort.ConfidentialTokenMintRustPoint.aliased_outputs,
    ``OpenZeppelinPort.ConfidentialTokenMintRustWrites.finished_ok,
    ``OpenZeppelinPort.ConfidentialTokenMintTaggedMemory.packed_finished,
    ``OpenZeppelinPort.ConfidentialTokenMintDecoderWidths.instruction,
    ``OpenZeppelinPort.ConfidentialTokenMintDecoderSSA.decoded_valid,
    ``OpenZeppelinPort.ConfidentialTokenMintWireStep.preserve,
    ``OpenZeppelinPort.ConfidentialTokenMintDecoderSSA.decoded_packed,
    ``OpenZeppelinPort.ConfidentialTokenMintOracleStep.fieldStep_extends,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorAgreement.consistent_extends,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorAgreement.qualified_laws,
    ``OpenZeppelinPort.ConfidentialTokenMintVMReverse.agreement,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorAgreement.collected_state_eq,
    ``OpenZeppelinPort.ConfidentialTokenMintRustScalar.occupied_output,
    ``OpenZeppelinPort.ConfidentialTokenMintRustScalar.missing_unselected_operand,
    ``OpenZeppelinPort.ConfidentialTokenMintInputCursors.exact_input_cursors,
    ``OpenZeppelinPort.ConfidentialTokenMintPartialImpact.partial_consumed_fields,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorReplay.mixed_partial_replay,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorReplay.initial_memory_rejected,
    ``OpenZeppelinPort.ConfidentialTokenMintProcessorReplay.missing_active_wire_rejected,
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
  let [path, baseline, optimized] := args | throw (IO.userError "expected mint and scalar ZKIR paths")
  Noctium.BoundedScalarsProcessorReuse.replay baseline optimized
  OpenZeppelinPort.ConfidentialTokenMintRelation.run path
  OpenZeppelinPort.ConfidentialTokenMintProcessorTyped.runCoverage path
  OpenZeppelinPort.ConfidentialTokenMintProcessorWhole.runProjectionControls path
EOF
isolated_lean --run "$scratch/Controls.lean" \
  "$scratch/artifacts/OpenZeppelinPort.ConfidentialToken.mint.zkir" \
  "$scratch/baseline/BoundedScalars.apply.zkir" "$scratch/optimized/BoundedScalars.apply.zkir"
NOCTIUM_MINT_ARTIFACTS="$scratch/artifacts" \
  NOCTIUM_MINT_CASE_DIR="$scratch/cases" \
  NOCTIUM_MINT_SOURCE_SHA256="$(shasum -a 256 examples/openzeppelin/ConfidentialToken.lean | cut -d ' ' -f 1)" \
  python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_upstream_history_matrix -- --ignored --exact --nocapture | tee "$scratch/matrix.log"
grep -Fxq "test confidential_token_mint_upstream_history_matrix ... ok" "$scratch/matrix.log"
cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked --offline \
  --example mint_processor_oracle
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
