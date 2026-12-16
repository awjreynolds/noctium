#!/usr/bin/env bash
# Exercise target selection and failed publication without building device archives.
set -euo pipefail
cd "$(dirname "$0")/../.."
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
lib.touch()
with (root / "calls").open("a") as f:
    print(target, file=f)
print(json.dumps(dict(reason="compiler-artifact", target=dict(name="noctium_runtime"),
                      filenames=[str(lib)])))
PY
cat > "$CARGO_HOME/bin/xcodebuild" <<'PY'
#!/usr/bin/env python3
import os, plistlib, sys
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
    library.touch()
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
test -z "$(find "$scratch" -name '.noctium-swift.*' -print -quit)"
