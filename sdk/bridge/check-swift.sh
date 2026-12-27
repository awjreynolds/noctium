#!/usr/bin/env bash
# Check the Swift development transaction bridge against a scripted C client.
# Needs macOS and the Swift toolchain. No Rust build, key, proof or network.
set -euo pipefail
bridge="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$bridge/../.." && pwd)"
sources="$repo/sdk/swift/Sources/Noctium"
mkdir -p "$repo/build/experiments"
work="$(mktemp -d "$repo/build/experiments/swift-bridge.XXXXXX")"
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/CNoctium"
cp "$repo/runtime/include/noctium_control.h" "$repo/runtime/include/noctium_native.h" \
  "$bridge/fake_client.h" "$work/CNoctium/"
sed 's/^    export \*/    header "fake_client.h"\
    export */' "$repo/sdk/swift/CNoctium.modulemap" > "$work/CNoctium/module.modulemap"
bash "$bridge/build-fake.sh" "$work"
swiftc -swift-version 6 -warnings-as-errors -D NOCTIUM_LOCALNET -I "$work/CNoctium" \
  "$sources"/{DevelopmentTransaction,NativeWitness,WitnessSession}.swift "$bridge/main.swift" \
  "$work/fake_client.o" "$work/unused.o" -framework Security -o "$work/check"
"$work/check" "$bridge/refusals.json"
