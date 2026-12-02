#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."
scratch=${1:?pass an empty output directory under build/experiments}
test ! -e "$scratch"
mkdir -p "$scratch/base" "$scratch/changed"
scratch=$(cd "$scratch" && pwd)
shared="$(dirname "$(git rev-parse --git-common-dir)")/.lake/build/lib/lean"
test -d "$shared/Noctium"
lean_lib="$(lean --print-prefix)/lib/lean"
lean --version | grep -F 'Lean (version 4.35.0,' >/dev/null

for variant in base changed; do
  input="$scratch/$variant"
  cp tests/modules/NativeAliasWrapperLibrary.lean \
    tests/modules/NativeAliasWrapperConsumer.lean "$input/"
  if [ "$variant" = changed ]; then
    sed 's/(\.curve \.add \[\.ref "left", \.ref "right"\])/(.ref "left")/' \
      "$scratch/base/NativeAliasWrapperLibrary.lean" \
      > "$input/NativeAliasWrapperLibrary.lean"
    cmp -s "$scratch/base/NativeAliasWrapperLibrary.lean" \
      "$input/NativeAliasWrapperLibrary.lean" && {
        echo 'bound result mutation did not change source' >&2
        exit 1
      }
  fi
  LEAN_PATH="$shared:$lean_lib" lean --root="$input" \
    -o "$input/NativeAliasWrapperLibrary.olean" \
    "$input/NativeAliasWrapperLibrary.lean"
  LEAN_PATH="$input:$shared:$lean_lib" lean "$input/NativeAliasWrapperConsumer.lean"
  LEAN_PATH="$input:$shared:$lean_lib" lean --run NoctiumMain.lean compile \
    "$input/NativeAliasWrapperConsumer.lean" \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --output "$input/native"
done

python3 - "$scratch" <<'PY'
import hashlib, json, pathlib, sys

root = pathlib.Path(sys.argv[1])
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
report = {}
for variant in ['base', 'changed']:
    path = root / variant
    native = path / 'native'
    manifest = json.loads((native / 'noctium.json').read_text())
    assert manifest['deployable'] is False
    assert len(manifest['circuits']) == 1
    assert len(manifest['contracts']) == 1
    entries = manifest['contracts'][0]['entrypoints']
    assert len(entries) == 1 and entries[0]['name'] == 'run'
    entry = entries[0]
    assert entry['nativeCircuitQualified'] is False
    circuit = manifest['circuits'][0]
    assert circuit['inputs'] == [
        {'visibility': 'public', 'type': 'JubjubPoint', 'name': 'left'},
        {'visibility': 'public', 'type': 'JubjubPoint', 'name': 'right'},
    ]
    assert [(item['name'], item['type']) for item in circuit['outputs']] == [('result', 'JubjubPoint')]
    sidecar = json.loads(next(native.glob('*.specialization.json')).read_text())
    assert sidecar['sourceExport'] == 'addPoints'
    assert len(sidecar['declarations']) == 1
    assert (sidecar['declarations'][0]['sourceScope'], sidecar['declarations'][0]['sourceOrdinal']) == ('0', '0')
    report[variant] = {
        'librarySourceSha256': sha(path / 'NativeAliasWrapperLibrary.lean'),
        'entryZkirSha256': sha(native / entry['nativeCircuitFile']),
        'circuit': entry['circuit'],
        'sourceExport': sidecar['sourceExport'],
        'sourceScope': sidecar['declarations'][0]['sourceScope'],
        'sourceOrdinal': sidecar['declarations'][0]['sourceOrdinal'],
    }
assert report['base']['librarySourceSha256'] != report['changed']['librarySourceSha256']
assert report['base']['entryZkirSha256'] != report['changed']['entryZkirSha256']
for key in ['circuit', 'sourceExport', 'sourceScope', 'sourceOrdinal']:
    assert report['base'][key] == report['changed'][key]
(root / 'identity.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
PY
