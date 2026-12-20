#!/usr/bin/env bash
# Compare one generated client on Node and headless Chrome using native snapshot replies.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${CHROME:?Set CHROME to the local browser executable}"
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/map-readback.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/imports/tests" "$scratch/imports/proofs"
(
  export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/tests/MapCounter.olean" tests/MapCounter.lean
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKMapCounter.olean" proofs/SDKMapCounter.lean
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKMapCounter.lean
  "$(lake env which leanexport)" proofs.SDKMapCounter -- \
    Noctium.SDKMapCounter.{lookup_mark,two_marks,write_result,two_inserts,count_write,retry_guard} \
    propext Classical.choice Quot.sound > "$scratch/map-counter.ndjson"
  lake env leanchecker --from-export "$scratch/map-counter.ndjson"
)
sdk="$PWD/sdk/typescript"
.lake/build/bin/noctium compile examples/PrivateClaim.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$scratch/claim"
NOCTIUM_SDK_MAP_REPLAY="$scratch" cargo +1.100.0 test --offline --locked \
  --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
  --test sdk_map_lookup -- --include-ignored --color never --format pretty | tee "$scratch/tests.log"
grep -Fxq 'test generated_private_claim_map_readback ... ok' "$scratch/tests.log"
"$sdk/node_modules/.bin/tsc" -p "$sdk/tsconfig.json"
mkdir -p "$scratch/node_modules/@noctium"
ln -s "$sdk" "$scratch/node_modules/@noctium/sdk"
cp "$sdk/test/generated/private-claim-readback.ts" "$scratch/app.ts"
"$sdk/node_modules/.bin/tsc" --strict --skipLibCheck --resolveJsonModule --moduleResolution Bundler \
  --module ESNext --target ES2022 --noEmit "$scratch/app.ts"
"$sdk/node_modules/.bin/esbuild" "$scratch/app.ts" --bundle --platform=browser --outfile="$scratch/read.js"
node "$scratch/read.js" | grep -Fx 'map-readback-passed'
printf '%s' '<!doctype html><body><script src="read.js"></script></body>' > "$scratch/index.html"
PYTHONPATH=sdk/web/tests python3 -B - "$CHROME" "$scratch" <<'PY'
from chrome_profile import chrome_profile
from pathlib import Path
import subprocess
import sys

with chrome_profile("noctium-map-") as profile:
    html = subprocess.check_output([
        sys.argv[1], "--headless", "--disable-background-networking", "--no-first-run",
        "--user-data-dir=" + profile, "--dump-dom", (Path(sys.argv[2]) / "index.html").as_uri(),
    ], text=True, timeout=60)
    if "<body>map-readback-passed</body>" not in html:
        raise SystemExit(f"Chrome did not confirm map readback: {html[:160]!r}")
    print("Chrome verified both PrivateClaim snapshots")
PY
