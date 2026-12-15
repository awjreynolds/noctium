# Sourced by the mint replay scripts after creating private scratch.
# The caller owns the EXIT trap and uses isolated_lean for its axiom scan.
# Emission needs an up-to-date shared compiler. Theorem-only runs skip it.
lake_roots=()
if [[ ${1:-} == --proof-only ]]; then
  shift
else
  lake_roots+=(Noctium:shared)
fi
python3 -B - "$scratch" "$@" <<'PY'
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
        raise SystemExit(f'cyclic mint import: {module}')
    if module in ('Lean', 'Init') or module.startswith(('Lean.', 'Init.')):
        return
    if not module.startswith(('Noctium.', 'proofs.', 'examples.')):
        raise SystemExit(f'unreviewed mint import: {module}')
    source = Path(module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise SystemExit(f'missing mint proof source: {source}')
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

for root in sys.argv[2:]:
    visit(root)
    if root.replace('.', '/') + '.lean' not in local_order:
        raise SystemExit(f'expected a local mint proof root: {root}')
(scratch / 'lake-roots').write_text('\n'.join(sorted(lake_roots)) + '\n')
(scratch / 'local-order').write_text('\n'.join(local_order) + '\n')
print(f'mint source closure: {len(lake_roots)} Lake roots, '
      f'{len(local_order)} isolated modules')
PY

while IFS= read -r module; do lake_roots+=("$module"); done < "$scratch/lake-roots"
if ! lake build "${lake_roots[@]}" >"$scratch/lake-build.log" 2>&1; then
  cat "$scratch/lake-build.log" >&2
  exit 1
fi
tail -n 1 "$scratch/lake-build.log"
mkdir -p "$scratch/oleans"
# Resolve the project environment once for the complete closure.
base_lean_path=$(lake env printenv LEAN_PATH)
isolated_lean() {
  LEAN_PATH="$scratch/oleans:$base_lean_path" lean "$@"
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
