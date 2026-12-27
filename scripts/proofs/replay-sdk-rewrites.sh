#!/usr/bin/env bash
# Re-emit the SDK fixtures in both production modes. Optionally measure with
# the native sizer. The scalar replay passes its current scratch as input.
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
  "${compiler[@]}" tests/WitnessSource.lean --target "$target" --emit ledger --emit witness \
    --emit control --bindings typescript --output "$scratch/first" >&2
  bash scripts/proofs/check-sdk-inventory.sh "$scratch" "$scratch/first" >&2
fi
{
  mkdir "$scratch/WitnessSource" "$scratch/ConstructorPreflight"
  cp -R "$inputs/first" "$scratch/WitnessSource/baseline"
  cp -R "$inputs/ctor" "$scratch/ConstructorPreflight/baseline"
  # The five SDK calls are invariant. Exercise the same option on a call
  # with two known substitutions so silently ignoring the flag fails here.
  optimized=(--dedup-range-checks)
  control=(examples/BoundedScalars.lean --target "$target" --emit ledger)
  "${compiler[@]}" "${control[@]}" --output "$scratch/bs-baseline"
  "${compiler[@]}" "${control[@]}" "${optimized[@]}" --output "$scratch/bs-optimized"
  python3 -B scripts/proofs/check-sdk-rewrite-modes.py "$scratch" "$@"
  for name in WitnessSource ConstructorPreflight; do
    args=(--target "$target" --emit ledger --bindings typescript "${optimized[@]}")
    if [[ $name == WitnessSource ]]; then args+=(--emit witness --emit control); fi
    "${compiler[@]}" "tests/$name.lean" "${args[@]}" --output "$scratch/$name/optimized"
  done
  python3 -B scripts/proofs/check-sdk-operation-registry.py "$inputs/lean-registry.json" \
    "$scratch/WitnessSource/optimized" "$scratch/ConstructorPreflight/optimized" > "$scratch/optimized.json"
  cmp "$inputs/sdk-registry.json" "$scratch/optimized.json"
  python3 -B - "$scratch" <<'PY'
from pathlib import Path
import json
import runpy
import sys

root = Path(sys.argv[1])
registry = (root / "optimized.json").read_bytes()
verify = runpy.run_path("scripts/proofs/rebuild-sdk-scalar.py")["verify_inventory"]
before, after = [verify(registry, root / "WitnessSource" / mode, root / "ConstructorPreflight" / mode)
                 for mode in ("baseline", "optimized")]
names = [op["operation"] for source in json.loads(registry)["sources"]
         for op in source["operations"] if op["kind"] == "entrypoint"]
(root / "expected-entries").write_text("".join(name + "\n" for name in names))
if before != after:
    raise ValueError("changed SDK artifact set")
for name in before:
    source, path = name.split("/", 1)
    a, b = (root / source / mode / path for mode in ("baseline", "optimized"))
    if a.samefile(b) or a.read_bytes() != b.read_bytes():
        raise ValueError("reused or changed SDK output: " + name)
print(f"Matched {len(before)} pinned SDK files in both rewrite modes.")
PY
  mkdir -p "$scratch/proofs" "$scratch/examples"
  export LEAN_PATH
  LEAN_PATH="$scratch:$inputs/imports:$(lake env printenv LEAN_PATH)"
  check=(lean -DElab.async=false -DwarningAsError=true)
  "${check[@]}" --run scripts/proofs/SDKRewrites.lean "$scratch"
  "${check[@]}" -o "$scratch/examples/BoundedScalars.olean" examples/BoundedScalars.lean
  "${check[@]}" -o "$scratch/proofs/SDKComparisonCost.olean" proofs/SDKComparisonCost.lean
  "${check[@]}" --run scripts/proofs/SDKComparisonCost.lean "$scratch"
} >&2
if (( $# )); then
  python3 -B scripts/proofs/check-sdk-rewrite-cost.py "$scratch" "$@"
fi
