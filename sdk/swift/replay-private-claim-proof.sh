#!/usr/bin/env bash
set -euo pipefail
umask 077

if (($# != 1)) || [[ ! $1 =~ ^[0-9a-f]{64}$ ]]; then
  echo "usage: bash sdk/swift/replay-private-claim-proof.sh TRUSTED_MANIFEST_SHA256" >&2
  exit 2
fi
trusted_manifest_sha=$1

script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
worktree_root=$(cd "$script_dir/../.." && pwd)
source "$worktree_root/scripts/noctium-dev-env.sh"

build_root="$worktree_root/build"
scratch_root="$worktree_root/build/experiments"
experiments="$NOCTIUM_CHECKOUT/build/experiments"
if [[ -L $build_root || -L $scratch_root || -L $NOCTIUM_CHECKOUT/build || -L $experiments ]]; then
  echo "Refusing symlinked build directory" >&2
  exit 1
fi

mkdir -p "$scratch_root"
scratch=$(mktemp -d "$scratch_root/.swift-private-claim-proof.XXXXXX")
fixture_owned=0
cleanup() {
  local status=$?
  trap - EXIT INT TERM
  if (( fixture_owned )); then
    rm -rf -- "$fixture" || status=1
  fi
  rm -rf -- "$scratch" || status=1
  exit "$status"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
suffix=${scratch##*.}
fixture_name="swift-private-claim-proof-$suffix"
fixture="$experiments/$fixture_name"
if [[ -e $fixture || -L $fixture ]]; then
  echo "PrivateClaim replay fixture already exists: $fixture" >&2
  exit 1
fi

cd "$worktree_root"
if ! bash scripts/zkir/prepare-private-claim-proof.sh --output-dir "$fixture_name" \
  --trusted-manifest-sha256 "$trusted_manifest_sha" --ephemeral; then
  exit 1
fi
fixture_owned=1
if [[ ! -d $fixture || -L $fixture ]]; then
  echo "Generator did not publish the expected fixture directory: $fixture" >&2
  exit 1
fi

bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin

CLANG_MODULE_CACHE_PATH="$scratch/clang-cache" \
SWIFTPM_MODULECACHE_OVERRIDE="$scratch/clang-cache" \
XDG_CACHE_HOME="$scratch/swiftpm-cache" \
NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_FIXTURE="$fixture" \
  swift test --disable-sandbox --package-path "$scratch/package" \
    --scratch-path "$scratch/swift-build" --cache-path "$scratch/swift-cache" \
    --manifest-cache local --filter WitnessSessionTests/testK9PrivateClaimProofOnly \
    >"$scratch/swift-test.log" 2>&1 || {
      cat "$scratch/swift-test.log" >&2
      exit 1
    }
cat "$scratch/swift-test.log"

python3 - "$scratch/swift-test.log" "$trusted_manifest_sha" <<'PY'
import json
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text().splitlines()
test_name = "Test Case '-[NoctiumTests.WitnessSessionTests testK9PrivateClaimProofOnly]'"
if sum(line.startswith(test_name + " started.") for line in log) != 1:
    raise SystemExit("focused Swift K9 proof test was missing or ran more than once")
if sum(line.startswith(test_name + " passed") for line in log) != 1:
    raise SystemExit("focused Swift K9 proof test did not pass")
if any(line.startswith(test_name + " skipped") for line in log):
    raise SystemExit("focused Swift K9 proof test was skipped")

prefix = "NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_ONLY "
records = [json.loads(line.split(prefix, 1)[1]) for line in log if prefix in line]
if len(records) != 1:
    raise SystemExit("Swift K9 proof verification marker was missing or duplicated")
record = records[0]
expected = {
    "status": "proved", "proofVerified": True,
    "operation": "PrivateClaim.claim", "profile": "midnight-ledger-9-zkir-3.2.1", "k": 9,
    "manifestSha256": sys.argv[2],
    "proofParametersSha256": "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    "wrongSecretRejected": True, "funded": False, "submitted": False,
    "transactionSubmitted": False,
}
for key, value in expected.items():
    if type(record.get(key)) is not type(value) or record[key] != value:
        raise SystemExit(f"Swift proof marker has unexpected {key}")
if not isinstance(record.get("publicIntentSha256"), str) or not re.fullmatch(
        r"[0-9a-f]{64}", record["publicIntentSha256"]):
    raise SystemExit("Swift proof marker has no valid public intent digest")
print("Swift K9 PrivateClaim proof-only replay passed without a skipped test.")
PY
