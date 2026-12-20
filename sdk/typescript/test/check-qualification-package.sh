#!/usr/bin/env bash
# The caller owns the new package directory and passes the checked archive to localnet.sh.
set -euo pipefail
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
work=${1:?Pass an absolute directory for the SDK archive}
[[ "$work" == /* && ! -e "$work" && ! -L "$work" ]]
mkdir -m 700 "$work"
: "${NOCTIUM_REPLAY_FIXTURE:?Set the absolute K7 fixture root}"
: "${NOCTIUM_REPLAY_PARAMETERS:?Set the Ledger 9 development parameter cache}"
: "${CHROME:?Set the absolute Chrome executable}"
[[ "$(node -p 'process.versions.node.split(".")[0]')" == 24 ]] || { echo "Requires Node 24" >&2; exit 1; }
[[ -x "$CHROME" && -d "$NOCTIUM_REPLAY_PARAMETERS" && -d "$NOCTIUM_REPLAY_FIXTURE" ]]
lake build noctium
npm ci --prefix sdk/typescript --ignore-scripts --no-audit --no-fund
node --version
npm --version
lake env lean --version
cargo +1.100.0 --version
wasm-bindgen --version
sdk/typescript/node_modules/.bin/tsc --version
sdk/typescript/node_modules/.bin/esbuild --version
"$CHROME" --version
# Resolve the locked native dependencies before the offline constructor tests.
cargo +1.100.0 rustc --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 --crate-type cdylib
tests/typescript-bindings.sh --native-constructor
bash tests/typescript-map-readback.sh
node sdk/typescript/pack.mjs "$work"
package=("$work"/*.tgz)
[[ ${#package[@]} == 1 && -f "${package[0]}" ]]
case "$(uname -s)" in
  Darwin) suffix=dylib ;;
  Linux) suffix=so ;;
  *) echo "Unsupported native platform" >&2; exit 1 ;;
esac
export NOCTIUM_RUNTIME="$CARGO_TARGET_DIR/debug/libnoctium_runtime.$suffix"
sdk/node/tests/proof-replay.sh
sdk/web/tests/proof-replay.sh
sdk/typescript/test/installed.sh "${package[0]}"
sdk/typescript/test/journal.sh "${package[0]}"
