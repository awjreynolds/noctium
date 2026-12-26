#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cli="$PWD/.lake/build/bin/noctium"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

"$cli" compile examples/PrivateStateCounter.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --output "$scratch/generated"
for fixture in runtime/tests/fixtures/private-authoring/321/*; do
  test -f "$fixture" || continue
  cmp "$fixture" "$scratch/generated/${fixture##*/}"
done

profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
"$cli" compile examples/PrivateStateCounter.lean --target "$profile" \
  --emit ledger --emit witness --output "$scratch/ledger"
test ! -e "$scratch/generated/bindings"
test ! -e "$scratch/ledger/bindings"
"$cli" compile examples/PrivateStateCounter.lean --target "$profile" \
  --emit ledger --emit witness --bindings rust --output "$scratch/rust"
binding=bindings/rust/NoctiumExamples.PrivateStateCounter.advance.rs
cmp "runtime/tests/fixtures/private-authoring/321/$binding" "$scratch/rust/$binding"
if "$cli" compile examples/PrivateStateCounter.lean --target "$profile" \
  --emit ledger --output "$scratch/missing-witness" > "$scratch/error" 2>&1; then
  echo "expected a hosted ledger entrypoint to require its witness artifacts" >&2
  exit 1
fi
grep -F 'requires --emit witness' "$scratch/error" > /dev/null
test ! -e "$scratch/missing-witness"
if "$cli" compile examples/PrivateStateCounter.lean --bindings kotlin \
  --output "$scratch/unsupported-host" > "$scratch/error" 2>&1; then
  echo "expected an unsupported binding target to fail" >&2
  exit 1
fi
grep -F "unsupported binding target 'kotlin'" "$scratch/error" > /dev/null
test ! -e "$scratch/unsupported-host"

python3 - "$scratch/generated" "$scratch/ledger" "$scratch/rust" "$binding" <<'PY'
import hashlib
import json
import re
import sys
from pathlib import Path

full, selected, rust = map(Path, sys.argv[1:4])
rust_binding = sys.argv[4]
entry = "NoctiumExamples.PrivateStateCounter.advance"
expected = {
    entry + ".zkir": "ledger",
    entry + ".impact.json": "ledger",
    entry + ".witness.json": "witness",
    entry + ".witness.control.json": "witness",
}
assert {path.name for path in selected.iterdir()} == set(expected) | {"noctium.json"}
meta = json.loads((selected / "noctium.json").read_text())
assert meta["circuits"] == []
assert {row["file"]: row["role"] for row in meta["artifacts"]} == expected
for name in expected:
    if name.endswith(".impact.json"):
        plan = json.loads((selected / name).read_text())
        original = json.loads((full / name).read_text())
        entrypoint = meta["contracts"][0]["entrypoints"][0]
        assert entrypoint["nativePlanFile"] == name
        assert entrypoint["nativePlanSha256"] == hashlib.sha256((selected / name).read_bytes()).hexdigest()
        del original["circuit"]["file"]
        assert plan == original
    else:
        assert (selected / name).read_bytes() == (full / name).read_bytes()
    assert (selected / name).read_bytes() == (rust / name).read_bytes()
rust_meta = json.loads((rust / "noctium.json").read_text())
assert {str(path.relative_to(rust)) for path in rust.rglob("*") if path.is_file()} == set(expected) | {"noctium.json", rust_binding}
assert {row["file"]: row["role"] for row in rust_meta["artifacts"]} == {**expected, rust_binding: "rustBinding"}


# Every selection writes one metadata format, with the state layout that the Rust hosts read.
layout = Path("runtime/src/state_layout.rs").read_text()
layout = {"name": re.search(r'pub const NAME: &str = "([^"]+)";', layout)[1],
          "version": int(re.search(r"pub const VERSION: u64 = (\d+);", layout)[1])}
every_role = ["ledger", "standalone", "witness", "control", "specialization", "observations"]
for directory, roles in [(full, every_role), (selected, ["ledger", "witness"]),
                         (rust, ["ledger", "witness", "rustBinding"])]:
    meta = json.loads((directory / "noctium.json").read_text())
    assert (meta["schemaVersion"], meta["stateLayout"], meta["roles"]) == (4, layout, roles)
    files = {str(path.relative_to(directory)) for path in directory.rglob("*") if path.is_file()}
    assert {row["file"] for row in meta["artifacts"]} == files - {"noctium.json"}
    assert bool(meta["circuits"]) == ("standalone" in roles)
    [entrypoint] = meta["contracts"][0]["entrypoints"]
    for kind in ("Plan", "Circuit"):
        recorded = entrypoint[f"native{kind}Sha256"]
        file = directory / entrypoint[f"native{kind}File"]
        assert recorded == hashlib.sha256(file.read_bytes()).hexdigest(), kind
PY

cat > "$scratch/private-release.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
def ordinaryLeanUnit : Unit := ()
noctium_witness noop() : Unit
noctium_witness_circuit unitCall where
  witness noop()
end
noctium_private_state Wallet where
  cell saved : UInt 8
end
noctium_witness_circuit leak where
  read private Wallet.saved as previous
  output leaked : UInt 8 := previous
end
LEAN
if "$cli" compile "$scratch/private-release.lean" --output "$scratch/rejected" > "$scratch/error" 2>&1; then
  echo "private state reached a public output without disclose" >&2
  exit 1
fi
grep -F "public output" "$scratch/error" > /dev/null
test ! -e "$scratch/rejected"

sed 's/:= previous/:= disclose(previous)/' "$scratch/private-release.lean" > "$scratch/approved-release.lean"
"$cli" compile "$scratch/approved-release.lean" --output "$scratch/approved"
python3 - "$scratch/generated/NoctiumExamples.advance.observations.json" "$scratch/approved/leak.observations.json" "$scratch/generated" <<'PY'
import json
import sys
from pathlib import Path

with open(sys.argv[1]) as stream:
    counter = json.load(stream)
assert counter["privateReads"] == ["noctium/NoctiumExamples.Wallet/saved"]
assert counter["privateStages"] == ["noctium/NoctiumExamples.Wallet/saved"]
assert counter["witnessNames"] == ["NoctiumExamples.nextValue"]
assert len(counter["authoredProves"]) == 2
assert not counter["explicitReleases"]
assert any("cast" in condition for condition in counter["generatedValidity"])
with open(sys.argv[2]) as stream:
    release = json.load(stream)
assert release["explicitReleases"] == ["previous"]
root = Path(sys.argv[3])
with (root / "NoctiumExamples.PrivateStateCounter.advance.witness.json").open() as stream:
    bound = json.load(stream)
assert bound["ledgerInputs"] == [{"name":"current", "type":"UIntRange<256>", "visibility":"public"}]
assert all(value["name"] != "current" for value in bound["circuitInputs"])
with (root / "NoctiumExamples.advance.witness.json").open() as stream:
    standalone = json.load(stream)
assert "ledgerInputs" not in standalone
PY
echo "readable private state source checks passed"
