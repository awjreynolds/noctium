#!/usr/bin/env bash
# Check the Web SDK's Cargo environment without compiling WebAssembly.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/web-package-cache.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

unset NOCTIUM_CHECKOUT CARGO_TARGET_DIR
export CARGO_HOME="$scratch/mock cargo" RUSTUP_HOME="$scratch/mock rustup"
export PATH="$CARGO_HOME/bin:$PATH"
mkdir -p "$CARGO_HOME/bin"
cat > "$CARGO_HOME/bin/cargo" <<'CARGO'
#!/usr/bin/env bash
set -euo pipefail
[[ "$CARGO_TARGET_DIR" == "$EXPECTED_TARGET" ]]
[[ "$CC_wasm32_unknown_unknown" == "custom-clang" ]]
[[ "$AR_wasm32_unknown_unknown" == "custom-ar" ]]
printf '{"reason":"compiler-artifact","target":{"name":"noctium_witness_web"},"filenames":["%s/mock.wasm"]}\n' "$CARGO_HOME"
CARGO
touch "$CARGO_HOME/mock.wasm"
cat > "$CARGO_HOME/bin/wasm-bindgen" <<'BINDGEN'
#!/usr/bin/env bash
set -euo pipefail
if [[ $1 == --version ]]; then
  echo "wasm-bindgen 0.2.130"
else
  [[ $5 == --out-dir && $7 == "$CARGO_HOME/mock.wasm" ]]
  touch "$6/noctium_witness_bg.wasm"
fi
BINDGEN
chmod +x "$CARGO_HOME/bin/"{cargo,wasm-bindgen}
export CC_wasm32_unknown_unknown=custom-clang AR_wasm32_unknown_unknown=custom-ar

common=$(git rev-parse --path-format=absolute --git-common-dir)
export EXPECTED_TARGET="$(dirname "$common")/runtime/target"
bash sdk/web/package.sh "$scratch/shared"
test -f "$scratch/shared/noctium_witness_bg.wasm"

export CARGO_TARGET_DIR="$scratch/explicit target"
export EXPECTED_TARGET="$CARGO_TARGET_DIR"
bash sdk/web/package.sh "$scratch/isolated"
test -f "$scratch/isolated/noctium_witness_bg.wasm"
