#!/usr/bin/env bash
set -euo pipefail

if (( $# != 1 )); then
  echo "usage: bash sdk/web/package.sh NEW_WEB_DIRECTORY" >&2
  exit 2
fi
output=$1
if [[ -e "$output" || -L "$output" ]]; then
  echo "Web package destination already exists: $output" >&2
  exit 1
fi
sdk="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$sdk/../.." && pwd)"
source "$repo/scripts/noctium-dev-env.sh"
if [[ $(wasm-bindgen --version) != "wasm-bindgen 0.2.130" ]]; then
  echo "Install wasm-bindgen CLI 0.2.130 to match the locked runtime." >&2
  exit 2
fi
# Use a WebAssembly-capable C toolchain for the pinned BLST dependency.
export CC_wasm32_unknown_unknown="${CC_wasm32_unknown_unknown:-clang}"
export AR_wasm32_unknown_unknown="${AR_wasm32_unknown_unknown:-llvm-ar}"

parent="$(dirname "$output")"
mkdir -p "$parent"
stage="$(mktemp -d "$parent/.noctium-web.XXXXXX")"
trap 'rm -rf "$stage"' EXIT

# Keep local checkout and dependency paths out of WASM panic locations.
# Cargo merges these target flags with the workspace configuration.
remap="$(python3 - "$repo" "${CARGO_HOME:-$HOME/.cargo}" <<'PYTHON'
import json
import sys

flags = [f"--remap-path-prefix={path}={label}"
         for path, label in zip(sys.argv[1:], ("noctium", "cargo"))]
print("target.wasm32-unknown-unknown.rustflags=" + json.dumps(flags, ensure_ascii=False))
PYTHON
)"
wasm="$(cargo +1.100.0 build --config "$remap" --locked --profile wasm --lib --manifest-path "$repo/runtime/web/Cargo.toml" \
  --target wasm32-unknown-unknown \
  --message-format=json-render-diagnostics | python3 -c '
import json
import sys

for line in sys.stdin:
    item = json.loads(line)
    if item.get("reason") != "compiler-artifact" or item["target"]["name"] != "noctium_witness_web":
        continue
    for path in item["filenames"]:
        if path.endswith(".wasm"):
            print(path)
')"
[[ -f "$wasm" ]]
wasm-bindgen --target web --out-name noctium_witness --out-dir "$stage" "$wasm"
cp "$repo/LICENSE" "$stage/"
mkdir "$output"
mv "$stage/"* "$output/"
