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
lake build noctium Noctium.Verification.Payout
floor
source scripts/cargo-target.sh "$PWD"
CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked --offline --features localnet --bin noctium-replay --bin noctium-bundle --example native_client
floor
mkdir -p build/install
stage=$(mktemp -d build/install/stage.XXXXXXXX)
trap 'rm -rf "$stage"' EXIT
lib=$stage/noctium/.lake/build/lib/lean
mkdir -p "$stage"/{bin,libexec,template,profiles,scripts} "$lib"
node -e 'if (process.versions.node.split(".")[0] !== "24") throw Error("expected Node 24")'
cp -c "$(command -v node)" "$stage/libexec/node"
cp -c "$CARGO_TARGET_DIR"/debug/{noctium-replay,noctium-bundle,examples/native_client} "$stage/libexec/"
cp runtime/include/noctium_native.h midnight-releases.json "$stage/profiles/"
cp scripts/{ProjectAxioms.lean,ProjectImports.lean,project-{report,host,localnet,parameters}.ts,project-{receipts,node}.mjs} "$stage/scripts/"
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
jq -r '(.importArts | keys[]), (.name | select(. == "Noctium.Verification.Payout"))' \
  .lake/build/ir/{NoctiumMain,Noctium,Noctium/Verification/Payout}.setup.json | LC_ALL=C sort -u | while read -r module; do
  path=${module//.//}.olean
  mkdir -p "$lib/$(dirname "$path")"
  cp -c ".lake/build/lib/lean/$path" "$lib/$path"
done
cp -c .lake/build/lib/lean/Noctium.olean "$lib/"
(
  cd "$stage"
  find LICENSE libexec template profiles noctium scripts toolchain -type f -print0 |
    LC_ALL=C sort -z | xargs -0 /usr/bin/shasum -a 256 > SHA256SUMS
)
digest=$(/usr/bin/shasum -a 256 "$stage/SHA256SUMS" | cut -d' ' -f1)
cat > build/install/InstalledMain.lean <<LEAN
import Noctium.Cli

def main (args : List String) : IO UInt32 := do
  try
    let i ← Noctium.Installation.load "$digest"
    if args.head? == some "parameters" || args.head? == some "prove-one" then
      let child ← IO.Process.spawn {
        cmd := (i.root / "libexec/node").toString
        args := #[(i.root / "scripts/project-parameters.ts").toString] ++ args.toArray
      }
      child.wait
    else
      if args == ["--help"] then
        IO.println "noctium parameters fetch | check | import DIR\nnoctium prove-one DIR (set NOCTIUM_OFFLINE=1 to forbid downloads)"
      Noctium.Cli.run args (some i)
  catch e =>
    IO.eprintln s!"noctium: {e}"
    return 1
LEAN
lake build noctiumInstalled
cp .lake/build/bin/noctiumInstalled "$stage/bin/noctium"
(cd "$stage" && /usr/bin/shasum -a 256 bin/noctium > FRONT.sha256)
mv "$stage" "$out"
du -sh "$out" "$out"/{bin,noctium,toolchain}
