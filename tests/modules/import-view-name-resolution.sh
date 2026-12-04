#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."
scratch=${1:?pass an empty output directory under build/experiments}
test ! -e "$scratch"
mkdir -p "$scratch/base" "$scratch/changed" "$scratch/duplicate"
scratch=$(cd "$scratch" && pwd)
shared="$(dirname "$(git rev-parse --git-common-dir)")/.lake/build/lib/lean"
test -d "$shared/Noctium"
lean_lib="$(lean --print-prefix)/lib/lean"
lean --version | grep -F 'Lean (version 4.35.0,' >/dev/null

for variant in base changed; do
  input="$scratch/$variant"
  cp tests/modules/ImportViewLeft.lean tests/modules/ImportViewRight.lean \
    tests/modules/ImportViewNameResolution.lean "$input/"
  if [ "$variant" = changed ]; then
    sed 's/(\.native 3)/(\.native 4)/' "$scratch/base/ImportViewLeft.lean" \
      > "$input/ImportViewLeft.lean"
  fi
  for library in ImportViewLeft ImportViewRight; do
    LEAN_PATH="$shared:$lean_lib" lean --root="$input" \
      -o "$input/$library.olean" "$input/$library.lean"
  done
  LEAN_PATH="$input:$shared:$lean_lib" lean "$input/ImportViewNameResolution.lean"
  LEAN_PATH="$input:$shared:$lean_lib" lean --run NoctiumMain.lean compile \
    "$input/ImportViewNameResolution.lean" \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --output "$input/native"
done

python3 - "$scratch" <<'PY'
from pathlib import Path
import sys

root = Path(sys.argv[1])
source = (root / 'base/ImportViewLeft.lean').read_text()
old = '  exports := [{name := "offset", target := .localMember 0}]}'
assert old in source
duplicate = source.replace(old, '  exports := [{name := "offset", target := .localMember 0},\n'
                                '    {name := "offset", target := .localMember 0}]}')
(root / 'duplicate/ImportViewLeft.lean').write_text(duplicate)
for name in ['ImportViewRight.lean', 'ImportViewNameResolution.lean']:
    (root / 'duplicate' / name).write_bytes((root / 'base' / name).read_bytes())
PY

duplicate="$scratch/duplicate"
for library in ImportViewLeft ImportViewRight; do
  LEAN_PATH="$shared:$lean_lib" lean --root="$duplicate" \
    -o "$duplicate/$library.olean" "$duplicate/$library.lean"
done
if LEAN_PATH="$duplicate:$shared:$lean_lib" lean --run NoctiumMain.lean compile \
    "$duplicate/ImportViewNameResolution.lean" \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --output "$duplicate/native" > "$duplicate/error.txt" 2>&1; then
  echo 'duplicate module export unexpectedly compiled' >&2
  exit 1
fi
grep -F 'duplicate Noctium module export name' "$duplicate/error.txt" >/dev/null
test ! -e "$duplicate/native"

python3 - "$scratch" <<'PY'
import hashlib, json, pathlib, sys

root = pathlib.Path(sys.argv[1])
report = {}
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
for variant, increments in [('base', ('3', '5')), ('changed', ('4', '5'))]:
    path = root / variant
    native = path / 'native'
    manifest = json.loads((native / 'noctium.json').read_text())
    assert manifest['deployable'] is False
    assert len(manifest['circuits']) == 2
    assert len(manifest['contracts']) == 1
    entries = manifest['contracts'][0]['entrypoints']
    assert [entry['name'] for entry in entries] == ['chooseLeft', 'chooseRight']
    assert all(entry['nativeCircuitQualified'] is False for entry in entries)
    assert len({entry['circuit'] for entry in entries}) == 2
    assert len({entry['nativeCircuitFile'] for entry in entries}) == 2
    circuits = {circuit['name'].rsplit('.', 1)[-1]: circuit for circuit in manifest['circuits']}
    bound = {}
    for name, increment in zip(['chooseLeft', 'chooseRight'], increments):
        entry = next(entry for entry in entries if entry['name'] == name)
        circuit = circuits[entry['circuit']]
        assert circuit['inputs'] == [{'visibility': 'public', 'type': 'Native', 'name': 'value'}]
        assert [output['name'] for output in circuit['outputs']] == ['result']
        assert circuit['outputs'][0]['expression']['body']['right']['value'] == increment
        sidecar = json.loads((native / (circuit['name'] + '.specialization.json')).read_text())
        assert sidecar['sourceExport'] == 'offset'
        assert len(sidecar['declarations']) == 1
        assert (sidecar['declarations'][0]['sourceScope'], sidecar['declarations'][0]['sourceOrdinal']) == ('0', '0')
        bound[name] = {
            'circuit': entry['circuit'],
            'entryZkirSha256': sha(native / entry['nativeCircuitFile']),
            'sourceExport': sidecar['sourceExport'],
            'sourceScope': sidecar['declarations'][0]['sourceScope'],
            'sourceOrdinal': sidecar['declarations'][0]['sourceOrdinal'],
        }
    report[variant] = {
        'leftSourceSha256': sha(path / 'ImportViewLeft.lean'),
        'rightSourceSha256': sha(path / 'ImportViewRight.lean'),
        'bound': bound,
    }
assert report['base']['bound']['chooseLeft']['circuit'] != report['base']['bound']['chooseRight']['circuit']
assert report['base']['leftSourceSha256'] != report['changed']['leftSourceSha256']
assert report['base']['rightSourceSha256'] == report['changed']['rightSourceSha256']
assert report['base']['bound']['chooseLeft']['entryZkirSha256'] != report['changed']['bound']['chooseLeft']['entryZkirSha256']
assert report['base']['bound']['chooseRight']['entryZkirSha256'] == report['changed']['bound']['chooseRight']['entryZkirSha256']
(root / 'identity.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
PY
