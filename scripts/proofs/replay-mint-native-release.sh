#!/usr/bin/env bash
# Source-first replay of the accepted mint native-release theorem.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/mint-native-release.XXXXXX")
cleanup() {
  if [[ "${NOCTIUM_KEEP_MINT_NATIVE_RELEASE_SCRATCH:-0}" == 1 ]]; then
    printf 'retained mint native-release scratch: %s\n' "$scratch" >&2
  else
    rm -rf -- "$scratch"
  fi
}
trap cleanup EXIT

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
        raise SystemExit(f'cyclic native-release import: {module}')
    if module in ('Lean', 'Init') or module.startswith(('Lean.', 'Init.')):
        return
    if not module.startswith(('Noctium.', 'proofs.', 'examples.')):
        raise SystemExit(f'unreviewed native-release import: {module}')
    source = Path(module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise SystemExit(f'missing native-release proof source: {source}')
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

visit('proofs.ConfidentialTokenMintNativeRelease')
assert 'proofs/ConfidentialTokenMintNativeRelease.lean' in local_order
(scratch / 'lake-roots').write_text('\n'.join(sorted(lake_roots)) + '\n')
(scratch / 'local-order').write_text('\n'.join(local_order) + '\n')
print(f'mint native-release source closure: {len(lake_roots)} Lake roots, '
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

cat > "$scratch/Controls.lean" <<'EOF'
import proofs.ConfidentialTokenMintNativeRelease
import Lean

open Lean
run_cmd do
  let roots := [
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.success_signal_is_authorized,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.source_success,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.checked_fields_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.decoded_native_groups_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.controlOutput_decodes_policy,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.public_presence_field_mutation_changes_policy,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.source_policy_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.accepted_observe_exact,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.two_run,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.two_run_iff,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.changed_authorized_release_rejected,
    ``OpenZeppelinPort.ConfidentialTokenMintNativeRelease.private_value_overflow_changes_success_signal,
    ``OpenZeppelinPort.ConfidentialTokenMintFailureRelease.refusal_hides_reason]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    logInfo m!"{root} axioms: {axioms}"
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unapproved axiom {axiomName} in {root}"
EOF
isolated_lean "$scratch/Controls.lean"

echo 'mint native-release replay passed: source-first closure, exact checked fields, policy, two-run controls and axiom scan'
