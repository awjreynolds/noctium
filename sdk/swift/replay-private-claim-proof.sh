#!/usr/bin/env bash
set -euo pipefail
umask 077

# Prepare the fixture with sdk/typescript/test/prepare-qualification.py --private-claim.
if (($# != 1)) || [[ ! -f $1/bundle/manifest.json ]]; then
  echo "usage: bash sdk/swift/replay-private-claim-proof.sh PRIVATE_CLAIM_FIXTURE" >&2
  exit 2
fi
fixture=$(cd "$1" && pwd)

cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/.swift-private-claim-proof.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin

CLANG_MODULE_CACHE_PATH="$scratch/clang-cache" \
SWIFTPM_MODULECACHE_OVERRIDE="$scratch/clang-cache" \
XDG_CACHE_HOME="$scratch/swiftpm-cache" \
NOCTIUM_CLAIM_BUNDLE_ROLE=fixture \
NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_FIXTURE="$fixture" \
NOCTIUM_SWIFT_CHAIN_PARAMETERS="$PWD/runtime/tests/fixtures/ledger-parameters/development.params" \
  swift test --disable-sandbox --package-path "$scratch/package" \
    --scratch-path "$scratch/swift-build" --cache-path "$scratch/swift-cache" \
    --manifest-cache local --filter WitnessSessionTests/testK9PrivateClaimProofOnly \
    >"$scratch/swift-test.log" 2>&1 || {
      cat "$scratch/swift-test.log" >&2
      exit 1
    }
cat "$scratch/swift-test.log"

python3 - "$scratch/swift-test.log" <<'PY'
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
    "operation": "PrivateClaim.claim", "profile": "midnight-ledger-10-zkir-4.0.0-rc.2", "k": 9,
    "manifestSha256": "cb0cff22d0bda4f41147f71c46e05f974c8a99c35bbeba2b43361d80afd0625c",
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
