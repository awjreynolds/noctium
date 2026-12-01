#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."
scratch=${1:?pass an empty output directory under build/experiments}
test ! -e "$scratch"
mkdir -p "$scratch/base" "$scratch/changed"
scratch=$(cd "$scratch" && pwd)
shared="$(dirname "$(git rev-parse --git-common-dir)")/.lake/build/lib/lean"
test -d "$shared/Noctium"

cp tests/modules/SelectedCircuitLibrary.lean "$scratch/base/SelectedCircuitLibrary.lean"
cp tests/modules/SelectedCircuitConsumer.lean "$scratch/base/SelectedCircuitConsumer.lean"
sed 's/(\.native 3)/(\.native 4)/' "$scratch/base/SelectedCircuitLibrary.lean" \
  > "$scratch/changed/SelectedCircuitLibrary.lean"
cp "$scratch/base/SelectedCircuitConsumer.lean" "$scratch/changed/SelectedCircuitConsumer.lean"

for variant in base changed; do
  input="$scratch/$variant"
  LEAN_PATH="$shared" lake env lean --root="$input" \
    -o "$input/SelectedCircuitLibrary.olean" "$input/SelectedCircuitLibrary.lean"
  LEAN_PATH="$input:$shared" lake env lean "$input/SelectedCircuitConsumer.lean"
  LEAN_PATH="$input:$shared" lake env lean --run NoctiumMain.lean compile \
    "$input/SelectedCircuitConsumer.lean" \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --output "$input/native"
done

sed 's/sourceName := "selected"/sourceName := "hidden"/' \
  "$scratch/base/SelectedCircuitConsumer.lean" > "$scratch/base/HiddenConsumer.lean"
if LEAN_PATH="$scratch/base:$shared" lake env lean --run NoctiumMain.lean compile \
    "$scratch/base/HiddenConsumer.lean" \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --output "$scratch/base/hidden-native" > "$scratch/base/hidden-error.txt" 2>&1; then
  echo 'private circuit resolved through selected view' >&2
  exit 1
fi
grep -F "does not export 'hidden'" "$scratch/base/hidden-error.txt" >/dev/null
test ! -e "$scratch/base/hidden-native"

python3 - "$scratch" <<'PY'
import hashlib, json, pathlib, sys
root = pathlib.Path(sys.argv[1])
report = {}
for variant, increment in [('base', '3'), ('changed', '4')]:
    path = root / variant
    native = path / 'native'
    manifest = json.loads((native / 'noctium.json').read_text())
    assert manifest['deployable'] is False
    assert len(manifest['circuits']) == 1
    assert len(manifest['contracts']) == 1
    entry = manifest['contracts'][0]['entrypoints']
    assert len(entry) == 1 and entry[0]['name'] == 'run'
    assert entry[0]['nativeCircuitQualified'] is False
    selected = manifest['circuits'][0]
    assert selected['inputs'] == [{'visibility': 'public', 'type': 'Native', 'name': 'value'}]
    assert [item['name'] for item in selected['outputs']] == ['result']
    assert selected['outputs'][0]['expression']['body']['right']['value'] == increment
    sidecar = next(native.glob('*.specialization.json'))
    identity = json.loads(sidecar.read_text())
    assert identity['sourceExport'] == 'selected'
    assert len(identity['declarations']) == 1
    declaration = identity['declarations'][0]
    assert (declaration['sourceScope'], declaration['sourceOrdinal']) == ('0', '0')
    sha = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
    report[variant] = {
        'sourceSha256': sha(path / 'SelectedCircuitLibrary.lean'),
        'entryZkirSha256': sha(native / 'ImportedCircuitVisibilityContract.run.zkir'),
        'circuit': selected['name'],
        'sourceExport': identity['sourceExport'],
        'sourceScope': declaration['sourceScope'],
        'sourceOrdinal': declaration['sourceOrdinal'],
        'nativeCircuitQualified': entry[0]['nativeCircuitQualified'],
    }
assert report['base']['sourceSha256'] != report['changed']['sourceSha256']
assert report['base']['entryZkirSha256'] != report['changed']['entryZkirSha256']
for key in ['circuit', 'sourceExport', 'sourceScope', 'sourceOrdinal']:
    assert report['base'][key] == report['changed'][key]
(root / 'identity.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
PY
