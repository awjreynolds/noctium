#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ $(uname -sm) == "Darwin arm64" ]] || { echo "Only macOS arm64 is packaged. Linux x86_64 is pending." >&2; exit 1; }
out=build/noctium-macos-arm64
[[ ! -e $out ]] || { echo "$out already exists" >&2; exit 1; }
minimum=${NOCTIUM_MIN_FREE_GIB:-60}
[[ $minimum =~ ^[1-9][0-9]{0,3}$ ]] || { echo "NOCTIUM_MIN_FREE_GIB must be a whole number of GiB" >&2; exit 1; }
floor() {
  df -k . | awk -v min="$minimum" 'NR == 2 { exit ($4 < min * 1048576) }' ||
    { echo "Need $minimum GiB free" >&2; exit 1; }
}
floor
MACOSX_DEPLOYMENT_TARGET=$(< scripts/release/macos-target)
export MACOSX_DEPLOYMENT_TARGET
lake build noctium +Noctium Noctium.Verification.Payout Noctium.Verification.EntryTactic \
  Noctium.Verification.EntryAcceptTactic
floor
source scripts/cargo-target.sh "$PWD"
mkdir -p build/install
maps=$(mktemp -d "$PWD/build/install/maps.XXXXXXXX")
trap 'rm -rf "$maps"' EXIT
for name in noctium-replay noctium-bundle native_client; do
  kind=--bin
  program=$CARGO_TARGET_DIR/debug/$name
  if [[ $name == native_client ]]; then
    kind=--example
    program=$CARGO_TARGET_DIR/debug/examples/$name
  fi
  CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 cargo +1.100.0 rustc --manifest-path runtime/Cargo.toml \
    --locked --offline --features localnet "$kind" "$name" -- -C "link-arg=-Wl,-map,$maps/$name.map"
  digest=$(/usr/bin/shasum -a 256 "$program" | cut -d' ' -f1)
  mv "$maps/$name.map" "build/install/$digest.map"
done
rmdir "$maps"
floor
stage=$(mktemp -d build/install/stage.XXXXXXXX)
trap 'rm -rf "$stage"' EXIT
lib=$stage/noctium/.lake/build/lib/lean
mkdir -p "$stage"/{bin,libexec,template,profiles,scripts,sdk/node} "$lib"
node -e 'if (process.versions.node.split(".")[0] !== "24") throw Error("expected Node 24")'
cp -c "$(command -v node)" "$stage/libexec/node"
cp -c "$CARGO_TARGET_DIR"/debug/{noctium-replay,noctium-bundle,examples/native_client} "$stage/libexec/"
cp runtime/include/noctium_native.h midnight-releases.json "$stage/profiles/"
cp scripts/{ProjectAxioms.lean,ProjectImports.lean,project-{report,theorems,deployment,host,build,localnet,session,parameters}.ts,project-{receipts,node,local-node,witnesses}.mjs} "$stage/scripts/"
cp sdk/node/project.mjs "$stage/sdk/node/"
python3 -B scripts/project_pins.py --release > "$stage/profiles/pins.json"
cache=${NOCTIUM_CHECKOUT:-$PWD}/build
jq 'del(.binary)' "$cache/zkir/build-manifest.json" > "$stage/profiles/native-zkir.json"
cp examples/SharedPrice/{Contract,Tests}.lean "$stage/template/"
cp scripts/Brief.json "$stage/template/"
cp profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json "$stage/profiles/"
cp LICENSE "$stage/"
cp -cR "$(lean --print-prefix)" "$stage/toolchain"
cp lake-manifest.json lean-toolchain "$stage/noctium/"
printf 'name = "noctium"\nversion = "0.1.0"\n' > "$stage/noctium/lakefile.toml"
modules() {
  LEAN_PATH="$PWD/.lake/build/lib/lean" lean --stdin <<LEAN
import Lean
$1
run_cmd do
  for name in (← Lean.getEnv).header.moduleNames do
    if name == \`Noctium || name.toString.startsWith "Noctium." then
      IO.println (name.toString.replace "." "/")
LEAN
}
modules "import Noctium
import Noctium.PublicCheck
import Noctium.Cli
import Noctium.Testing.Pair
import Noctium.Verification.Payout
import Noctium.Verification.EntryTactic
import Noctium.Verification.EntryAcceptTactic" > build/install/library
modules "import Noctium.Cli" > build/install/front
grep -Fxq Noctium/Installation build/install/front
grep -Fxq Noctium/Verification/Payout build/install/library
grep -Fxq Noctium/Verification/EntryTactic build/install/library
grep -Fxq Noctium/Verification/EntryAcceptTactic build/install/library
while IFS= read -r module; do
  mkdir -p "$lib/$(dirname "$module")"
  cp -c ".lake/build/lib/lean/$module.olean" "$lib/$module.olean"
done < build/install/library
bash scripts/release/gmp.sh "$stage"
mv "$stage" "$out"
du -sh "$out" "$out"/{bin,noctium,toolchain}
