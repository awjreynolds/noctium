# Sourced by the mint replay scripts after creating private scratch.
# The caller owns the EXIT trap and uses isolated_lean for its axiom scan.
# Emission needs an up-to-date shared compiler. Theorem-only runs skip it.
case ${NOCTIUM_PROOF_JOBS-1} in
  1|2|3|4) ;;
  *) echo 'NOCTIUM_PROOF_JOBS must be 1, 2, 3 or 4' >&2; exit 2 ;;
esac
lake_roots=()
if [[ ${1:-} == --proof-only ]]; then
  shift
else
  lake_roots+=(Noctium:shared)
fi
sync_elab=0
if [[ ${1:-} == --sync-elab ]]; then
  sync_elab=1
  shift
fi
python3 -B - "$scratch" "$@" <<'PY' || exit 1
import hashlib
import json
from pathlib import Path
import sys

scratch = Path(sys.argv[1])
seen = set()
visiting = set()
dependencies = {}
digests = {}
lake_roots = {'Noctium.Cli', 'Noctium.Compiler', 'Noctium.Frontend', 'Noctium.Semantics'}

def visit(module):
    if module in seen:
        return
    if module in visiting:
        raise SystemExit(f'cyclic mint import: {module}')
    if module in ('Lean', 'Init') or module.startswith(('Lean.', 'Init.')):
        return
    if module == 'Noctium':
        lake_roots.add(module)
        seen.add(module)
        return
    if (not module.startswith(('Noctium.', 'proofs.', 'examples.'))
            or not all(module.split('.')) or '/' in module):
        raise SystemExit(f'unreviewed mint import: {module}')
    source = Path(module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise SystemExit(f'missing mint proof source: {source}')
    content = source.read_bytes()
    digests[str(source)] = hashlib.sha256(content).hexdigest()
    if module.startswith('Noctium.') and not module.startswith('Noctium.Verification.'):
        lake_roots.add(module)
        seen.add(module)
        return
    visiting.add(module)
    imports = []
    for line in content.decode().splitlines():
        fields = line.partition('--')[0].split()
        if fields[:1] in (['public'], ['private']):
            fields = fields[1:]
        if fields[:1] == ['import']:
            for dependency in fields[1:]:
                visit(dependency)
                if dependency.startswith(('examples.', 'proofs.')):
                    imports.append(dependency.replace('.', '/') + '.lean')
    visiting.remove(module)
    seen.add(module)
    if module.startswith('Noctium.Verification.'):
        lake_roots.add(module)
    else:
        dependencies[str(source)] = imports

if not sys.argv[2:]:
    raise SystemExit('expected at least one local mint proof root')
for root in sorted(lake_roots):
    visit(root)
for root in sys.argv[2:]:
    visit(root)
    if root.replace('.', '/') + '.lean' not in dependencies:
        raise SystemExit(f'expected a local mint proof root: {root}')
(scratch / 'lake-roots').write_text('\n'.join(sorted(lake_roots)) + '\n')
(scratch / 'local-order').write_text('\n'.join(dependencies) + '\n')
(scratch / 'local-inputs.json').write_text(json.dumps([dependencies, digests]))
print(f'mint source closure: {len(lake_roots)} Lake roots, '
      f'{len(dependencies)} isolated modules')
PY

while IFS= read -r module; do lake_roots+=("$module"); done < "$scratch/lake-roots"
if ! lake build "${lake_roots[@]}" >"$scratch/lake-build.log" 2>&1; then
  cat "$scratch/lake-build.log" >&2
  exit 1
fi
tail -n 1 "$scratch/lake-build.log"
# Require a fresh root so Lean cannot find stale modules ahead of the Lake path.
mkdir "$scratch/oleans" || exit 1
# Resolve the project environment once for the complete closure.
base_lean_path=$(lake env printenv LEAN_PATH)
isolated_lean() {
  LEAN_PATH="$scratch/oleans:$base_lean_path" lean "$@"
}
LEAN_PATH="$scratch/oleans:$base_lean_path" \
  python3 -B - "$scratch" "${NOCTIUM_PROOF_JOBS-1}" "$sync_elab" <<'PY' || exit 1
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
from pathlib import Path
import signal
import subprocess
import sys

scratch = Path(sys.argv[1])
jobs = int(sys.argv[2])
lean_flags = ['-D', 'Elab.async=false'] if sys.argv[3] == '1' else []
dependencies, digests = json.loads((scratch / 'local-inputs.json').read_text())
targets = {src: (scratch / 'oleans' / src).with_suffix('.olean') for src in dependencies}

def verify_source(src):
    if hashlib.sha256(Path(src).read_bytes()).hexdigest() != digests[src]:
        raise SystemExit(f'proof source changed during replay: {src}')

def verify_output(src):
    target = targets[src]
    if target.is_symlink() or not target.is_file() or not target.stat().st_size:
        raise SystemExit(f'invalid isolated Lean output: {target}')

def compile_module(src):
    verify_source(src)
    for dep in dependencies[src]:
        verify_source(dep)
        verify_output(dep)
    target = targets[src]
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists() or target.is_symlink():
        raise SystemExit(f'pre-existing isolated Lean output: {target}')
    log = target.with_suffix('.olean.log')
    with log.open('xb') as diagnostics:
        result = subprocess.run(['lean', *lean_flags, '-o', target, src], stdout=diagnostics,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.buffer.write(log.read_bytes())
        raise SystemExit(f'Lean failed for {src} ({result.returncode})')
    verify_source(src)
    verify_output(src)

def stop(signum, frame):
    raise SystemExit(128 + signum)

# Pool shutdown waits for every launched Lean process before the shell removes
# scratch, including when the parent receives a termination signal.
signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)
for src in digests:
    verify_source(src)
pending = dict(dependencies)
completed = set()
running = {}
with ThreadPoolExecutor(max_workers=jobs) as pool:
    while pending or running:
        # Dict order preserves depth-first compilation with the default one job.
        for src in list(pending):
            if len(running) == jobs:
                break
            if completed.issuperset(pending[src]):
                running[pool.submit(compile_module, src)] = src
                del pending[src]
        if not running:
            raise SystemExit('unresolved local proof dependencies')
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for future in finished:
            future.result()
            completed.add(running.pop(future))

# Recheck even modules that finished early and report in stable source order.
for src in digests:
    verify_source(src)
for src in dependencies:
    verify_output(src)
    print(f'{digests[src]}  {src}')
PY
