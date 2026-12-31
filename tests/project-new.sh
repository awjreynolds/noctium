#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/project new.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
project="$scratch/Price"
"$cli" new --help | grep -F 'Usage: noctium new <project>'
for name in 'bad-name' 'lower' 'A.B' 'A B' '7Price'; do
  refused "$scratch/log" "$scratch/log" "$cli" new "$scratch/$name"
  grep -F 'Usage: noctium new <project>' "$scratch/log"
  test ! -e "$scratch/$name"
done
(cd "$scratch" && "$cli" new Price)
cmp scripts/Brief.json "$project/Brief.json"
grep -Fx 'noctium_contract Price where' "$project/Contract.lean"
grep -Fx 'noctium_require_target "midnight-ledger-10-zkir-4.0.0-rc.2"' "$project/Contract.lean"
grep -Fx 'noctium_require_source_api "0.1.0"' "$project/Contract.lean"
grep -Fx '#guard Lean.versionString == "4.35.0"' "$project/Contract.lean"
"$cli" test "$project" | tee "$scratch/log"
grep -Fq '3 passed, 0 failed' "$scratch/log"
grep -Fq "PASS compiled circuit replay (21 calls)" "$scratch/log"
"$cli" compile "$project/Contract.lean" --output "$scratch/bundle"
test -s "$scratch/bundle/noctium.json"
python3 - "$scratch/bundle/Price.reprice.impact.json" <<'PYTHON'
import json
import sys
from pathlib import Path

constructor = json.loads(Path(sys.argv[1]).read_bytes())["constructor"]
assert constructor["parameters"] == []
price, = constructor["initializers"]
assert price["state"] == "price" and price["value"]["expression"]["value"] == "5"
PYTHON
printf 'preserve me\n' > "$project/Tests.lean"
refused "$scratch/log" "$scratch/log" "$cli" new "$project"
grep -F 'project already exists' "$scratch/log"
grep -Fx 'preserve me' "$project/Tests.lean"
sed 's/noctium_require_source_api "0.1.0"/noctium_require_source_api "0.2.0"/' "$project/Contract.lean" >"$scratch/incompatible.lean"
refused "$scratch/log" "$scratch/log" "$cli" check "$scratch/incompatible.lean"
grep -F "requires source API '0.2.0'" "$scratch/log"
echo 'Project creation, compilation, tests, pin rejection and overwrite refusal passed.'
