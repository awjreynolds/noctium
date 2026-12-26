#!/usr/bin/env bash
# Exercise target selection, package contents and failed publication without building device archives.
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 -B - runtime/Cargo.lock <<'PY'
from pathlib import Path
import sys
import tomllib

packages = tomllib.loads(Path(sys.argv[1]).read_text())["package"]
versions = {name: [tuple(map(int, package["version"].split("."))) for package in packages
                   if package["name"] == name] for name in ("sysinfo", "libc")}
if any(version[:2] == (0, 39) for version in versions["sysinfo"]) and any(
        version >= (0, 2, 190) for version in versions["libc"]):
    sys.exit("sysinfo 0.39 does not compile for iOS with libc 0.2.190 or later. Lock libc 0.2.189: "
             "cargo update -p libc --precise 0.2.189")
PY
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/swift-targets.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export CARGO_HOME="$scratch/mock cargo" RUSTUP_HOME="$scratch/rustup"
export PATH="$CARGO_HOME/bin:$PATH"
export CARGO_TARGET_DIR="$scratch/shared target"
mkdir -p "$CARGO_HOME/bin"
cat > "$CARGO_HOME/bin/cargo" <<'PY'
#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
target = sys.argv[sys.argv.index("--target") + 1]
assert sys.argv[sys.argv.index("--crate-type") + 1] == "staticlib"
root = Path(os.environ["CARGO_TARGET_DIR"])
lib = root / target / "libnoctium_runtime.a"
lib.parent.mkdir(parents=True, exist_ok=True)
lib.write_text(os.environ.get("ARCHIVE_TEXT", ""))
with (root / "calls").open("a") as f:
    print(target, file=f)
print(json.dumps(dict(reason="compiler-artifact", target=dict(name="noctium_runtime"),
                      filenames=[str(lib)])))
PY
cat > "$CARGO_HOME/bin/xcodebuild" <<'PY'
#!/usr/bin/env python3
import os, plistlib, shutil, sys
from pathlib import Path
out = Path(sys.argv[sys.argv.index("-output") + 1])
rows = []
for i, arg in enumerate(sys.argv):
    if arg != "-library":
        continue
    src = Path(sys.argv[i+1])
    platform = src.parent.name
    library = out / platform / src.name
    library.parent.mkdir(parents=True)
    shutil.copyfile(src, library)
    row = dict(SupportedArchitectures=["arm64"], LibraryIdentifier=platform,
               SupportedPlatform="macos" if platform.endswith("darwin") else "ios",
               LibraryPath=src.name)
    if platform.endswith("-sim") and not os.environ.get("DROP_VARIANT"):
        row["SupportedPlatformVariant"] = "simulator"
    rows.append(row)
(out / "Info.plist").write_bytes(plistlib.dumps(dict(AvailableLibraries=rows)))
PY
chmod +x "$CARGO_HOME/bin/"{cargo,xcodebuild}
mac=aarch64-apple-darwin
sim=aarch64-apple-ios-sim
if bash sdk/swift/package.sh "$scratch/duplicate" "$mac" "$sim" "$mac" 2>"$scratch/error"; then
  exit 1
fi
grep -q 'duplicate Swift SDK target' "$scratch/error"
test ! -e "$CARGO_TARGET_DIR/calls"
test ! -e "$scratch/duplicate"
bash sdk/swift/package.sh "$scratch/success" "$mac" "$sim"
printf '%s\n' "$mac" "$sim" | cmp - "$CARGO_TARGET_DIR/calls"
test -f "$scratch/success/CNoctium.xcframework/Info.plist"
if DROP_VARIANT=1 bash sdk/swift/package.sh "$scratch/wrong" "$sim" 2>"$scratch/error"; then
  exit 1
fi
grep -q 'Expected Swift SDK platforms' "$scratch/error"
test ! -e "$scratch/wrong"

# The replays add the lost-reply tests to their own copy. The package itself never holds a test switch.
test -z "$(find "$scratch/success" -name 'SubmitLoss*' -print -quit)"
if ARCHIVE_TEXT=noctium_test_discard_submit_reply \
  bash sdk/swift/package.sh "$scratch/switched" "$mac" 2>"$scratch/error"; then
  exit 1
fi
grep -q 'Test switch discard_submit in Swift package file CNoctium.xcframework' "$scratch/error"
test ! -e "$scratch/switched"
refused() {
  if python3 -B sdk/swift/check-package.py "$scratch/changed" 2>"$scratch/error"; then
    exit 1
  fi
  grep -q "$1" "$scratch/error"
}
source=Sources/Noctium/WitnessSession.swift
while IFS='|' read -r file text message; do
  cp -R "$scratch/success" "$scratch/changed"
  printf '%s\n' "$text" >> "$scratch/changed/$file"
  refused "$message"
  rm -rf -- "$scratch/changed"
done <<ROWS
$source|func discardSubmitReply() {}|Test switch discardSubmit in Swift package file $source
$source|#if NOCTIUM_TEST_OTHER|Test switch #if NOCTIUM_TEST_OTHER in Swift package file $source
$source|#if os(macOS) && NOCTIUM_DEBUG|Test switch #if os(macOS) && NOCTIUM_DEBUG in Swift package file $source
Package.swift|// NOCTIUM_TEST_OTHER|Test switch NOCTIUM_TEST_OTHER in Swift package file Package.swift
notes|extra|Unexpected Swift package contents: notes
ROWS
cp -R "$scratch/success" "$scratch/changed"
cp sdk/swift/SubmitLoss/SubmitLossTests.swift "$scratch/changed/Tests/NoctiumTests/"
refused 'Test switch .* in Swift package file Tests/NoctiumTests/SubmitLossTests.swift'
test -z "$(find "$scratch" -name '.noctium-swift.*' -print -quit)"
echo "Swift package targets checked"
