#!/usr/bin/env bash
# Source-first caller proof and fresh-artifact native composition replay.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-caller-native.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
source scripts/noctium-dev-env.sh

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
        raise SystemExit(f'cyclic caller-native import: {module}')
    if module in ('Lean', 'Init') or module.startswith(('Lean.', 'Init.')):
        return
    if not module.startswith(('Noctium.', 'proofs.', 'examples.')):
        raise SystemExit(f'unreviewed caller-native import: {module}')
    source = Path(module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise SystemExit(f'missing caller-native proof source: {source}')
    if module.startswith('Noctium.') and not module.startswith('Noctium.Verification.'):
        lake_roots.add(module)
        seen.add(module)
        return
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

visit('proofs.ConfidentialTokenMintCallerNative')
assert 'proofs/ConfidentialTokenMintCallerNative.lean' in local_order
(scratch / 'lake-roots').write_text('\n'.join(sorted(lake_roots)) + '\n')
(scratch / 'local-order').write_text('\n'.join(local_order) + '\n')
print(f'caller-native source closure: {len(lake_roots)} Lake roots, '
      f'{len(local_order)} isolated modules')
PY

lake_roots=()
while IFS= read -r module; do lake_roots+=("$module"); done < "$scratch/lake-roots"
if ! lake build "${lake_roots[@]}" >"$scratch/lake-build.log" 2>&1; then
  cat "$scratch/lake-build.log" >&2
  exit 1
fi
tail -n 1 "$scratch/lake-build.log"
mkdir -p "$scratch/oleans"
base_lean_path=$(lake env printenv LEAN_PATH)
isolated_lean() {
  lake env env LEAN_PATH="$scratch/oleans:$base_lean_path" lean "$@"
}
while IFS= read -r source; do
  target="$scratch/oleans/${source%.lean}.olean"
  test ! -e "$target" && test ! -L "$target"
  mkdir -p "$(dirname "$target")"
  shasum -a 256 "$source"
  if ! isolated_lean -o "$target" "$source" >"$target.log" 2>&1; then
    cat "$target.log" >&2
    exit 1
  fi
  test -s "$target" && test ! -L "$target"
done < "$scratch/local-order"

cat > "$scratch/Axioms.lean" <<'EOF'
import Lean
import proofs.ConfidentialTokenMintCallerNative

open Lean

run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_lowering_succeeds,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_plan_lowered,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_plan_is_checked,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.accepted_production_wrapper_plan_is_compiler_plan,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_source_claim_effect,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_plan_claim_operation,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.compiler_native_operations_claim_row,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.production_plan_json_operations,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.source_claim_prepared_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.wrong_target_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.wrong_selector_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.wrong_commitment_visible_tuple,
    ``OpenZeppelinPort.ConfidentialTokenMintCallerNative.source_pair_rejects_swapped_caller_callee]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unapproved axiom {axiomName} in {root}"
EOF
if ! isolated_lean "$scratch/Axioms.lean" >"$scratch/axioms.log" 2>&1; then
  cat "$scratch/axioms.log" >&2
  exit 1
fi
cat "$scratch/axioms.log"

target=profiles/midnight-ledger-9-zkir-3.2.1-target.json
artifacts="$scratch/artifacts"
mkdir -p "$artifacts" .lake/build/lib/lean/examples/openzeppelin
lake build noctium
lake env lean -o .lake/build/lib/lean/examples/openzeppelin/ConfidentialToken.olean \
  examples/openzeppelin/ConfidentialToken.lean
.lake/build/bin/noctium compile examples/openzeppelin/ConfidentialToken.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/callee"
.lake/build/bin/noctium compile examples/openzeppelin/ConfidentialTokenComposition.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/caller"

shasum -a 256 \
  "$artifacts/caller/OpenZeppelinPort.TokenMinter.claimMint.impact.json" \
  "$artifacts/callee/OpenZeppelinPort.ConfidentialToken.mint.impact.json"
NOCTIUM_MINT_BINDING_ARTIFACTS="$artifacts" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
    --no-default-features --features zkir-321 --test confidential_token \
    confidential_token_mint_binds_recipient_and_amount_across_calls \
    -- --ignored --exact --nocapture

echo 'mint caller-native replay passed: source-first proof, standard axioms, exact native plans and composition mutations'
