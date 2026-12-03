# Rebuild the two-parent record Map bundles

The [funded receipt](two-parent-record-map-funded-localnet-receipt.json) pins the
source, four plan and relation pairs, proof parameters and finalized calls.
The following commands rebuild the bundle inputs offline. They do not use a
node or signer.

From the repository root, use Lean 4.35.0 and Rust 1.100.0. Set
`NOCTIUM_NATIVE_ZKIR` to the receipt's pinned binary, `NOCTIUM_PROOF_PARAMS` to
the local Ledger 9 proof parameter cache, and `NOCTIUM_BUNDLE` to the matching
`noctium-bundle` executable. Use the pinned Compact control in the receipt to
check the corresponding source behavior. In the receipt's recorded commands,
`NOCTIUM_REPO_ROOT` denotes the shared checkout and `NOCTIUM_DEV_NODE` denotes
the owned loopback node required by the opt-in funded test.

The default recipe uses the repository's path-free ZKIR build metadata. Its
manifest hashes differ from the historical bundle hashes because the original
metadata recorded a local binary path. To reproduce the historical hashes,
set `NOCTIUM_HISTORICAL_ZKIR_METADATA` to a local file containing the exact
original public metadata. The recipe checks its SHA-256 before use. Neither
mode uses a binary path from the metadata.

```sh
set -eu
: "${NOCTIUM_NATIVE_ZKIR:?set the pinned ZKIR executable}"
: "${NOCTIUM_PROOF_PARAMS:?set the pinned proof parameter directory}"
: "${NOCTIUM_BUNDLE:?set the noctium-bundle executable}"
export NOCTIUM_NATIVE_ZKIR NOCTIUM_PROOF_PARAMS NOCTIUM_HISTORICAL_ZKIR_METADATA
export NOCTIUM_WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/noctium-two-parent-map.XXXXXX")"
mkdir -p "$NOCTIUM_WORK_DIR/keys" "$NOCTIUM_WORK_DIR/bundles"
receipt=docs/development/two-parent-record-map-funded-localnet-receipt.json
export NOCTIUM_MAP_RECEIPT="$receipt"

lake build noctium Noctium:shared
lake exe noctium compile tests/TwoParentRecordMap.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output "$NOCTIUM_WORK_DIR/compiled"

python3 - <<'PY'
import hashlib
import json
import os
from pathlib import Path

repo = Path.cwd()
work = Path(os.environ["NOCTIUM_WORK_DIR"])
receipt = json.loads(Path(os.environ["NOCTIUM_MAP_RECEIPT"]).read_text())
source = repo / "tests/TwoParentRecordMap.lean"
profile = repo / "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
abi = repo / "runtime/include/noctium_runtime.h"
ledger_parameters = repo / "tests/deployment57-public/ledger.params"
proof_parameters = Path(os.environ["NOCTIUM_PROOF_PARAMS"])
historical = os.environ.get("NOCTIUM_HISTORICAL_ZKIR_METADATA")
metadata = repo / "tests/fixtures/caller-artifact/native-zkir.json"

def check(path, expected):
    with path.open("rb") as data:
        observed = hashlib.file_digest(data, "sha256").hexdigest()
    if observed != expected:
        raise SystemExit(f"SHA-256 mismatch: {path}")

if historical:
    metadata = Path(historical).resolve()
    check(metadata, "57f2421c17b36c61de021e0a786ab8b5ab48891aec4220a22989fbbb61b7984b")

for path, field in (
    (source, "sourceSha256"),
    (profile, "profileSha256"),
    (abi, "abiSha256"),
    (ledger_parameters, "ledgerParametersSha256"),
):
    check(path, receipt[field])
check(Path(os.environ["NOCTIUM_NATIVE_ZKIR"]), receipt["toolchain"]["nativeZkirBinarySha256"])
for degree in (8, 9):
    check(proof_parameters / f"bls_midnight_2p{degree}", receipt["proofParameterSha256"][f"k{degree}"])

for entry, expected in receipt["artifactSha256"].items():
    plan = work / "compiled" / f"TwoParentRecordMap.{entry}.impact.json"
    relation = work / "compiled" / f"TwoParentRecordMap.{entry}.zkir"
    check(plan, expected["plan"])
    check(relation, expected["relation"])
    files = [
        ("source", "tests/TwoParentRecordMap.lean", source),
        ("circuit", relation.name, relation),
        ("plan", plan.name, plan),
        ("metadata", "noctium.json", work / "compiled/noctium.json"),
        ("abi", "noctium_runtime.h", abi),
        ("profile", "target.json", profile),
        ("ledgerParameters", "ledger.params", ledger_parameters),
        ("proverKey", "entrypoint.prover", work / "keys" / f"{entry}.prover"),
        ("verifierKey", "entrypoint.verifier", work / "keys" / f"{entry}.verifier"),
        ("toolchain", "native-zkir.json", metadata),
    ]
    recipe = {
        "schemaVersion": 1,
        "compilerRevision": receipt["compilerRevision"],
        "files": [
            {"role": role, "name": name, "input": str(path)}
            for role, name, path in files
        ],
    }
    with (work / f"{entry}-recipe.json").open("x") as out:
        json.dump(recipe, out, indent=2)
PY

for entry in setup defaultMemo upsert inspect; do
  MIDNIGHT_PP="$NOCTIUM_PROOF_PARAMS" "$NOCTIUM_NATIVE_ZKIR" compile \
    "$NOCTIUM_WORK_DIR/compiled/TwoParentRecordMap.$entry.zkir" \
    "$NOCTIUM_WORK_DIR/keys/$entry.prover" "$NOCTIUM_WORK_DIR/keys/$entry.verifier"
  bundle="$NOCTIUM_WORK_DIR/bundles/$entry"
  "$NOCTIUM_BUNDLE" assemble "$NOCTIUM_WORK_DIR/$entry-recipe.json" "$bundle"
  if [ -n "${NOCTIUM_HISTORICAL_ZKIR_METADATA:-}" ]; then
    pin=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["bundleManifestSha256"][sys.argv[2]])' "$receipt" "$entry")
    "$NOCTIUM_BUNDLE" verify "$bundle" "$pin"
  else
    "$NOCTIUM_BUNDLE" verify "$bundle"
  fi
done
```

The portable output is a new local bundle set. The historical replay succeeds
only when all four resulting manifest hashes match the funded receipt. Keep
the generated directory for the replay, then remove it when finished.
