#!/usr/bin/env bash
set -euo pipefail
umask 077

usage() {
  cat >&2 <<'USAGE'
usage: bash scripts/zkir/prepare-private-claim-proof.sh \
  [--output-dir EXPERIMENT_NAME [--ephemeral]] \
  [--trusted-manifest-sha256 SHA256]

By default, prepare and verify a K9 PrivateClaim proof fixture in temporary
build/experiments scratch, print its identities, and remove the scratch.
An ephemeral named directory is for a parent replay wrapper to consume and
remove with its own EXIT trap. Persistent retention requires an independent
caller-supplied manifest pin approved outside this generator.
USAGE
}

output_name=
trusted_manifest_sha=
ephemeral=false
while (($#)); do
  case "$1" in
    --output-dir)
      (($# >= 2)) || { usage; exit 2; }
      [[ -z $output_name ]] || { echo 'duplicate --output-dir' >&2; exit 2; }
      output_name=$2
      shift 2
      ;;
    --trusted-manifest-sha256)
      (($# >= 2)) || { usage; exit 2; }
      [[ -z $trusted_manifest_sha ]] || { echo 'duplicate --trusted-manifest-sha256' >&2; exit 2; }
      trusted_manifest_sha=$2
      shift 2
      ;;
    --ephemeral)
      [[ $ephemeral == false ]] || { echo 'duplicate --ephemeral' >&2; exit 2; }
      ephemeral=true
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      usage
      exit 2
      ;;
  esac
done

script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
worktree_root=$(cd "$script_dir/../.." && pwd)
# This supplies the common Cargo/Lake caches for worktrees. The script builds
# only the focused Lean compiler targets and uses the already-cached ZKIR and
# bundle tools. It does not build Android or use Cargo.
source "$worktree_root/scripts/noctium-dev-env.sh"
cd "$worktree_root"

fail() {
  printf 'PrivateClaim K9 fixture: %s\n' "$1" >&2
  exit 1
}

[[ -z $trusted_manifest_sha || $trusted_manifest_sha =~ ^[0-9a-f]{64}$ ]] ||
  fail 'trusted manifest digest must be 64 lowercase hexadecimal characters'
if [[ -n $output_name ]]; then
  [[ $output_name =~ ^[A-Za-z0-9._-]+$ && $output_name != . && $output_name != .. ]] ||
    fail '--output-dir must be one simple experiment name'
  if [[ -z $trusted_manifest_sha && $ephemeral == false ]]; then
    fail 'persistent retention requires --trusted-manifest-sha256 from an independent review'
  fi
elif [[ $ephemeral == true ]]; then
  fail '--ephemeral requires --output-dir'
fi

checkout=$NOCTIUM_CHECKOUT
experiments="$checkout/build/experiments"
zkir_dir="$checkout/build/experiments/1608-zkir"
zkir="$zkir_dir/bin/zkir"
zkir_build="$zkir_dir/build-manifest.json"
source_bundle="$zkir_dir/bundle"
ledger_params="$source_bundle/parameters/ledger.params"
key_parameters="$checkout/build/experiments/mint-whole/funded/params/bls_midnight_2p9"
bundle_assembler="$checkout/runtime/target/debug/noctium-bundle"
target_profile="$worktree_root/profiles/midnight-ledger-9-zkir-3.2.1-target.json"
claim_config_tool="$worktree_root/scripts/zkir/claim-config.mjs"

source_sha=060fc202fc93997c65bf68f144d9aa4047a1fa1e80692444e6cd0bb5ac550201
profile_sha=02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093
plan_sha=24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c
circuit_sha=8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e
srs_sha=b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd
zkir_revision=7a51b3385bbf4bce3604df87a7c70867c9ab43c0
zkir_binary_sha=79af7ed59269715ffdba3f356c986c8b89dda813607ca1d6c9d16997dffe81bc

for path in \
  "$zkir" "$zkir_build" "$source_bundle/manifest.json" \
  "$ledger_params" "$key_parameters" "$bundle_assembler" \
  "$worktree_root/examples/PrivateClaim.lean" "$target_profile" \
  "$worktree_root/runtime/include/noctium_runtime.h" "$claim_config_tool"; do
  [[ -f $path ]] || fail "required cached input is missing: $path"
done
[[ -x $zkir ]] || fail 'cached 3.2.1 ZKIR CLI is not executable'
[[ -x $bundle_assembler ]] || fail 'cached noctium-bundle is not executable'

sha256() {
  shasum -a 256 "$1" | awk '{print $1}'
}

check_sha() {
  local path=$1 expected=$2 label=$3 actual
  actual=$(sha256 "$path") || fail "cannot hash $label"
  [[ $actual == "$expected" ]] || fail "$label SHA-256 mismatch"
}

check_sha "$worktree_root/examples/PrivateClaim.lean" "$source_sha" 'PrivateClaim source'
check_sha "$target_profile" "$profile_sha" '3.2.1 target profile'
check_sha "$key_parameters" "$srs_sha" 'official K9 proof parameters'
check_sha "$zkir" "$zkir_binary_sha" 'cached ZKIR executable'

for command in lake lean git python3 node npm; do
  command -v "$command" >/dev/null 2>&1 || fail "required command is unavailable: $command"
done
compiler_changes=$(git status --porcelain --untracked-files=all -- \
  Noctium NoctiumMain.lean Main.lean lakefile.lean lean-toolchain)
[[ -z $compiler_changes ]] || fail 'compiler sources or toolchain are modified; refuse an unpinned build'
compiler_revision=$(git rev-parse HEAD)
[[ $compiler_revision =~ ^[0-9a-f]{40}$ ]] || fail 'cannot identify the compiler source revision'

# Validate the shared public source bundle before reusing its ledger parameters.
# Only its public manifest is read here; no key or execution payload is opened.
python3 - "$source_bundle/manifest.json" "$zkir_build" "$zkir" "$ledger_params" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

manifest_path, tool_path, binary_path, ledger_path = map(Path, sys.argv[1:])
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

manifest_bytes = manifest_path.read_bytes()
if digest(manifest_path) != '81ecfc028f1e694aba38a3294900dd41d6d1379e4ec23cf8f3f858950cd000ee':
    raise SystemExit('cached source bundle manifest pin mismatch')
bundle = json.loads(manifest_bytes)
if (bundle.get('kind') != 'noctium-public-entrypoint-bundle'
        or bundle.get('schemaVersion') != 1
        or bundle.get('profile') != 'midnight-ledger-9-zkir-3.2.1'
        or bundle.get('ledgerRevision') != 'a2b30128ca4b660b73a068e29b56b48ede8c9a74'
        or bundle.get('zkirRevision') != '7a51b3385bbf4bce3604df87a7c70867c9ab43c0'):
    raise SystemExit('cached source bundle does not match the pinned profile')
entries = bundle.get('entries')
if not isinstance(entries, list):
    raise SystemExit('cached source bundle manifest has no entries')
by_role = {entry.get('role'): entry for entry in entries if isinstance(entry, dict)}
for role, path, expected in (
    ('profile', 'profile/target.json', '02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093'),
    ('ledgerParameters', 'parameters/ledger.params', '6b7cd98fb0b10d884db5b357877c7c26bf17f28a726918321a619913e90f7679'),
    ('toolchain', 'provenance/native-zkir.json', '1daefaf0afe09c8f8d61b90e28817f77c72dedc973e7d9b9b5d34af22c6bad26'),
):
    entry = by_role.get(role)
    if not isinstance(entry, dict) or entry.get('path') != path or entry.get('sha256') != expected:
        raise SystemExit(f'cached source bundle {role} identity mismatch')
if digest(ledger_path) != by_role['ledgerParameters']['sha256']:
    raise SystemExit('cached public ledger parameters differ from their manifest')

tool = json.loads(tool_path.read_text())
if (tool.get('requestedVersion') != '3.2.1'
        or tool.get('releaseLabel') != '3.2.1'
        or tool.get('revision') != '7a51b3385bbf4bce3604df87a7c70867c9ab43c0'
        or tool.get('rust') != '1.100.0'
        or tool.get('version') != 'midnight-zkir 3.2.0'
        or tool.get('expectedCliVersion') != '3.2.0'
        or tool.get('binarySha256') != '79af7ed59269715ffdba3f356c986c8b89dda813607ca1d6c9d16997dffe81bc'
        or digest(binary_path) != tool.get('binarySha256')):
    raise SystemExit('cached ZKIR executable does not match its 3.2.1 provenance')
PY

[[ -x $experiments ]] || [[ -d $experiments ]] || mkdir -p "$experiments"
output_dir=
if [[ -n $output_name ]]; then
  output_dir="$experiments/$output_name"
  [[ ! -e $output_dir && ! -L $output_dir ]] || fail "output already exists: $output_dir"
fi
scratch=$(mktemp -d "$experiments/.private-claim-k9.XXXXXX")
published_output=false
cleanup() {
  local status=$?
  rm -rf -- "$scratch" || true
  if [[ $status -ne 0 && $published_output == true && -n $output_dir ]]; then
    rm -rf -- "$output_dir" || true
  fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

fixture="$scratch/fixture"
compiled="$scratch/compiled"
mkdir -p "$fixture" "$scratch/key-parameters"
ln -s "$key_parameters" "$scratch/key-parameters/bls_midnight_2p9"

if ! lake build Noctium.Cli Noctium.Compiler Noctium.Frontend \
  >"$scratch/compiler-build.log" 2>&1; then
  tail -n 40 "$scratch/compiler-build.log" >&2
  fail 'focused Lean compiler build failed'
fi
if ! lake env lean --run NoctiumMain.lean compile examples/PrivateClaim.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$compiled" >"$scratch/compiler.log" 2>&1; then
  tail -n 40 "$scratch/compiler.log" >&2
  fail 'cached compiler could not emit the pinned PrivateClaim artifacts'
fi
check_sha "$compiled/PrivateClaim.claim.impact.json" "$plan_sha" 'PrivateClaim Impact plan'
check_sha "$compiled/PrivateClaim.claim.zkir" "$circuit_sha" 'PrivateClaim CALL relation'
[[ -s $compiled/noctium.json ]] || fail 'compiler metadata is missing'

zkir_version=$("$zkir" --version)
[[ $zkir_version == 'midnight-zkir 3.2.0' ]] || fail 'cached ZKIR CLI banner changed'
if ! MIDNIGHT_PP="$scratch/key-parameters" \
  "$zkir" compile "$compiled/PrivateClaim.claim.zkir" \
    "$scratch/claim.prover" "$scratch/claim.verifier" >"$scratch/keygen.log" 2>&1; then
  tail -n 40 "$scratch/keygen.log" >&2
  fail 'K9 key generation failed with the pinned local SRS'
fi
[[ -s $scratch/claim.prover && -s $scratch/claim.verifier ]] ||
  fail 'ZKIR CLI did not produce both keys'

# Install only the locked ledger-v9 dependency from npm's local cache. The
# unrelated ZKIR npm package is removed from a temporary copy of the lockfile.
node_tool="$scratch/node"
mkdir -p "$node_tool"
cp "$claim_config_tool" "$node_tool/claim-config.mjs"
python3 - "$worktree_root/scripts/zkir/package-lock.json" "$node_tool" <<'PY'
import json
from pathlib import Path
import sys

source, destination = Path(sys.argv[1]), Path(sys.argv[2])
lock = json.loads(source.read_text())
packages = lock['packages']
root = packages['']
root['dependencies'].pop('@midnightntwrk/zkir-v3')
packages.pop('node_modules/@midnightntwrk/zkir-v3')
(destination / 'package.json').write_text(json.dumps(root, indent=2) + '\n')
(destination / 'package-lock.json').write_text(json.dumps(lock, indent=2) + '\n')
PY
if ! npm ci --offline --ignore-scripts --no-audit --no-fund \
  --prefix "$node_tool" >"$scratch/npm.log" 2>&1; then
  tail -n 40 "$scratch/npm.log" >&2
  fail 'the pinned ledger-v9 fixture dependency is not available in the local npm cache'
fi
node "$node_tool/claim-config.mjs" "$fixture/synthetic-claim.json" \
  >"$scratch/config-summary.json"
ln -s "$key_parameters" "$fixture/srs"

recipe="$scratch/recipe.json"
python3 - "$worktree_root" "$compiled" "$scratch" "$ledger_params" "$zkir_build" "$compiler_revision" "$recipe" <<'PY'
import json
from pathlib import Path
import sys
root, compiled, scratch, ledger, toolchain = map(Path, sys.argv[1:6])
revision, output = sys.argv[6], Path(sys.argv[7])
files = [
    {'role': 'source', 'name': 'examples/PrivateClaim.lean',
     'input': str(root / 'examples/PrivateClaim.lean')},
    {'role': 'circuit', 'name': 'PrivateClaim.claim.zkir',
     'input': str(compiled / 'PrivateClaim.claim.zkir')},
    {'role': 'plan', 'name': 'PrivateClaim.claim.impact.json',
     'input': str(compiled / 'PrivateClaim.claim.impact.json')},
    {'role': 'metadata', 'name': 'noctium.json', 'input': str(compiled / 'noctium.json')},
    {'role': 'abi', 'name': 'noctium_runtime.h',
     'input': str(root / 'runtime/include/noctium_runtime.h')},
    {'role': 'profile', 'name': 'target.json',
     'input': str(root / 'profiles/midnight-ledger-9-zkir-3.2.1-target.json')},
    {'role': 'ledgerParameters', 'name': 'ledger.params', 'input': str(ledger)},
    {'role': 'proverKey', 'name': 'entrypoint.prover',
     'input': str(scratch / 'claim.prover')},
    {'role': 'verifierKey', 'name': 'entrypoint.verifier',
     'input': str(scratch / 'claim.verifier')},
    {'role': 'toolchain', 'name': 'native-zkir.json', 'input': str(toolchain)},
]
output.write_text(json.dumps({'schemaVersion': 1, 'compilerRevision': revision,
                              'files': files}, indent=2) + '\n')
PY

bundle="$fixture/bundle"
assemble_json=$("$bundle_assembler" assemble "$recipe" "$bundle")
manifest_sha=$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["manifestSha256"])' "$assemble_json")
[[ $manifest_sha =~ ^[0-9a-f]{64}$ ]] || fail 'bundle assembler returned an invalid manifest digest'
if [[ -n $trusted_manifest_sha && $manifest_sha != "$trusted_manifest_sha" ]]; then
  fail 'new bundle digest does not match the independently supplied manifest pin'
fi
verify_json=$("$bundle_assembler" verify "$bundle" "$manifest_sha")
python3 - "$verify_json" "$manifest_sha" <<'PY'
import json
import sys
value = json.loads(sys.argv[1])
if (value.get('status') != 'verified'
        or value.get('manifestSha256') != sys.argv[2]
        or value.get('externalManifestDigestChecked') is not True):
    raise SystemExit('bundle verification did not check the supplied manifest digest')
PY

# This digest is a candidate trust pin unless the caller supplied an external
# pin. Persistent retention requires that external review value.
manifest_pin_source=caller-supplied
if [[ -z $trusted_manifest_sha ]]; then
  trusted_manifest_sha=$manifest_sha
  manifest_pin_source=generated-in-this-run
fi
python3 - "$fixture/target.json" "$trusted_manifest_sha" "$srs_sha" <<'PY'
import json
from pathlib import Path
import sys
output, manifest, srs = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
target = {
    'abiVersion': 1,
    'profile': 'midnight-ledger-9-zkir-3.2.1',
    'trustedManifestSha256': manifest,
    'proofParametersSha256': srs,
    'k': 9,
    'ttl': 2000000000,
}
output.write_text(json.dumps(target, indent=2, sort_keys=True) + '\n')
PY

python3 - "$fixture" "$manifest_sha" "$manifest_pin_source" "$output_dir" \
  "$zkir_build" "$zkir" "$scratch/summary.json" "$ephemeral" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

fixture = Path(sys.argv[1])
manifest = sys.argv[2]
pin_source = sys.argv[3]
output_dir = sys.argv[4]
tool_manifest = Path(sys.argv[5])
tool = Path(sys.argv[6])
summary_path = Path(sys.argv[7])
ephemeral = sys.argv[8] == 'true'
def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

target = json.loads((fixture / 'target.json').read_text())
if (target.get('k') != 9
        or target.get('profile') != 'midnight-ledger-9-zkir-3.2.1'
        or target.get('trustedManifestSha256') != manifest
        or target.get('proofParametersSha256') != 'b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd'):
    raise SystemExit('generated proof descriptor identity mismatch')
config = json.loads((fixture / 'synthetic-claim.json').read_text())
if (config.get('inputs', {}).get('secret') != '42'
        or config.get('inputs', {}).get('campaign') != '9'
        or config.get('state', {}).get('spent') != []):
    raise SystemExit('generated synthetic inputs differ from the public claim fixture')
if stat.S_IMODE((fixture / 'synthetic-claim.json').stat().st_mode) & 0o077:
    raise SystemExit('synthetic invocation fixture is accessible to group or other users')
if (fixture / 'srs').resolve() != Path(os.environ['NOCTIUM_CHECKOUT']) / 'build/experiments/mint-whole/funded/params/bls_midnight_2p9':
    raise SystemExit('fixture SRS does not point to the shared pinned K9 parameters')
manifest_file = fixture / 'bundle/manifest.json'
if digest(manifest_file) != manifest:
    raise SystemExit('generated bundle manifest digest changed after verification')
bundle_manifest = json.loads(manifest_file.read_text())
entries = bundle_manifest.get('entries')
if not isinstance(entries, list):
    raise SystemExit('generated bundle manifest has no entries')
roles = {entry.get('role'): entry for entry in entries if isinstance(entry, dict)}
if (bundle_manifest.get('kind') != 'noctium-public-entrypoint-bundle'
        or bundle_manifest.get('profile') != 'midnight-ledger-9-zkir-3.2.1'
        or bundle_manifest.get('ledgerRevision') != 'a2b30128ca4b660b73a068e29b56b48ede8c9a74'
        or bundle_manifest.get('zkirRevision') != '7a51b3385bbf4bce3604df87a7c70867c9ab43c0'
        or roles.get('source', {}).get('name') != 'examples/PrivateClaim.lean'
        or roles.get('circuit', {}).get('name') != 'PrivateClaim.claim.zkir'
        or roles.get('plan', {}).get('name') != 'PrivateClaim.claim.impact.json'
        or 'witnessBinding' in roles or 'witnessControl' in roles):
    raise SystemExit('generated bundle does not describe the expected PrivateClaim proof-only operation')
plan = json.loads((fixture / 'bundle/plan/entrypoint.impact.json').read_text())
if (plan.get('contractName') != 'PrivateClaim'
        or plan.get('entrypoint') != 'claim'
        or plan.get('nativeCircuitFile') != 'PrivateClaim.claim.zkir'):
    raise SystemExit('generated plan does not identify PrivateClaim.claim')
total = 0
for directory, _, names in os.walk(fixture, followlinks=False):
    for name in names:
        path = Path(directory) / name
        if path.is_symlink():
            continue
        total += path.stat().st_size
tool_meta = json.loads(tool_manifest.read_text())
summary = {
    'status': 'prepared',
    'fixture': output_dir if output_dir else '<temporary, removed on exit>',
    'retained': bool(output_dir) and not ephemeral,
    'ephemeral': ephemeral,
    'manifestPinSource': pin_source,
    'manifestSha256': manifest,
    'source': 'examples/PrivateClaim.lean',
    'operation': 'PrivateClaim.claim',
    'sourceSha256': '060fc202fc93997c65bf68f144d9aa4047a1fa1e80692444e6cd0bb5ac550201',
    'impactSha256': '24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c',
    'circuitSha256': '8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e',
    'profileSha256': '02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093',
    'k': 9,
    'proofParametersSha256': 'b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd',
    'zkirRevision': tool_meta['revision'],
    'zkirBinarySha256': digest(tool),
    'bundleBytes': total,
    'srsStoredAsSymlink': (fixture / 'srs').is_symlink(),
    'proofGenerated': False,
    'transactionSubmitted': False,
    'finalizedStateSha256': None,
    'note': ('A generated-in-this-run digest is only a candidate local pin. '
             'Review it independently before retaining or describing the bundle as externally authenticated.'),
}
summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
PY

if [[ -n $output_dir ]]; then
  python3 - "$fixture" "$output_dir" <<'PY'
import os
from pathlib import Path
import sys

source, destination = map(Path, sys.argv[1:])
if destination.exists() or destination.is_symlink():
    raise SystemExit('output appeared during fixture generation; refusing to replace it')
os.rename(source, destination)
PY
  published_output=true
fi
cat "$scratch/summary.json"
