#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-rewrites.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
compiler=(.lake/build/bin/noctium compile)
if [[ ${1:-} == --from-inventory ]]; then
  [[ $# -ge 2 && $2 == /* && -f $2/sdk-registry.json ]] || exit 2
  inputs=$2
  shift 2
else
  unset LEAN_PATH LEAN_SRC_PATH
  lake build noctium Noctium.Compiler >&2
  inputs=$scratch
  "${compiler[@]}" contracts/WitnessSource.lean --target "$target" --emit ledger --emit witness \
    --emit control --bindings typescript --output "$scratch/first" >&2
  bash scripts/proofs/check-sdk-inventory.sh "$scratch" "$scratch/first" >&2
fi
{
  mkdir "$scratch/WitnessSource" "$scratch/ConstructorPreflight"
  cp -R "$inputs/first" "$scratch/WitnessSource/baseline"
  cp -R "$inputs/ctor" "$scratch/ConstructorPreflight/baseline"
  control=(examples/BoundedScalars.lean --target "$target" --emit ledger)
  "${compiler[@]}" "${control[@]}" --output "$scratch/bs-baseline"
  python3 -B scripts/proofs/check-sdk-rewrite-modes.py "$scratch" "$@"
  cp "$inputs/sdk-registry.json" "$scratch/registry.json"
  python3 -B - "$scratch" <<'PY'
from pathlib import Path
import json
import runpy
import sys

root = Path(sys.argv[1])
registry = (root / "registry.json").read_bytes()
verify = runpy.run_path("scripts/proofs/rebuild-sdk-scalar.py")["verify_inventory"]
files = verify(registry, root / "WitnessSource/baseline", root / "ConstructorPreflight/baseline")
names = [op["operation"] for source in json.loads(registry)["sources"]
         for op in source["operations"] if op["kind"] == "entrypoint"]
(root / "expected-entries").write_text("".join(name + "\n" for name in names))
print(f"Matched {len(files)} pinned SDK files.")
PY
  export LEAN_PATH
  LEAN_PATH="$scratch:$inputs/imports:$(lake env printenv LEAN_PATH)"
  check=(lean -DElab.async=false -DwarningAsError=true)
  "${check[@]}" --run scripts/proofs/SDKRewrites.lean "$scratch"
} >&2
if (( $# )); then
  python3 -B scripts/proofs/check-sdk-rewrite-cost.py "$scratch" "$@"
fi
