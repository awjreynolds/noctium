# Fieldless enum identities through the C aggregate codec

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

Issue [#1979](https://github.com/awjreynolds/noctium/issues/1979) checks the
compiler-emitted `NamedEnumMembers.RecipientKind` and
`OtherModule.RecipientKind` schemas through the standalone C aggregate API.
Both schemas contain the ordered fieldless variants `ShieldedUser`,
`UnshieldedUser`, and `Contract`. The canonical WireV1 fingerprints preserve
their distinct qualified IDs. Compact provides the logical ordinal reference:
`ShieldedUser = 0` and `Contract = 2`.

The C++ smoke encodes and decodes both schemas using the public header. It
checks the exact one-leaf Native slot, verifies that decoding keeps the schema's
module ID, and rejects each schema's wire under the other schema. It also
rejects a value with the wrong nominal ID and a wire whose ordinal is 3. Every
rejection returns `NOCTIUM_INVALID_ARGUMENT` and clears the output token to 0.

## Reproduce

Run from the repository root with Compact 0.36.1 (`7fa3a117c`), Compact Runtime
0.21.0, Lean 4.35.0, Rust 1.100.0, Ledger 9.1.0.1, ZKIR 3.2.1, Python 3, Node,
and Clang installed. Set `COMPACTC_0361` to the pinned compiler path and
`COMPACT_RUNTIME_0210` to the pinned runtime package directory. The Rust and
Lake caches use the shared checkout. Generated artifacts and the smoke binary
stay in a scratch directory and are removed at exit.

```bash
set -euo pipefail
NOCTIUM_SHARED_ROOT="${NOCTIUM_SHARED_ROOT:-$(git rev-parse --show-toplevel | sed 's#/build/worktrees/.*##')}"
export CARGO_HOME="${CARGO_HOME:-$NOCTIUM_SHARED_ROOT/build/toolchains/cargo}"
export RUSTUP_HOME="${RUSTUP_HOME:-$NOCTIUM_SHARED_ROOT/build/toolchains/rustup}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$(git rev-parse --show-toplevel)/runtime/target}"
export PATH="$CARGO_HOME/bin:$PATH"
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$NOCTIUM_SHARED_ROOT/.lake/artifact-cache}"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
: "${COMPACTC_0361:?set COMPACTC_0361 to Compact 0.36.1}"
: "${COMPACT_RUNTIME_0210:?set COMPACT_RUNTIME_0210 to Compact Runtime 0.21.0}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/1979-fieldless-enum.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

"$COMPACTC_0361" --version
node tests/compact/named-enum-members.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake env lean --version
rustc +1.100.0 --version
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean tests/NamedEnumMembers.lean
lake env lean --run NoctiumMain.lean compile tests/NamedEnumMembers.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/native"

python3 - "$scratch/native" "$scratch" <<'PY'
import json
import pathlib
import sys

native, output = map(pathlib.Path, sys.argv[1:])
members = ["ShieldedUser", "UnshieldedUser", "Contract"]

def fingerprint(type_id):
    return (f"NoctiumCompositeTypeV1;e{len(type_id)}:{type_id}"
            f"NoctiumCompositeLayoutV1;0;1;E{len(type_id)}:{type_id}3;"
            "V12:ShieldedUser0;V14:UnshieldedUser0;V8:Contract0;")

def schemas(stem):
    control = json.loads((native / f"{stem}.witness.control.json").read_text())
    return [item["schema"] for item in json.loads(control["binding"])["types"]]

def enum_schema(stem, type_id):
    found = [schema for schema in schemas(stem)
             if schema["layout"].get("kind") == "enum"
             and schema["layout"].get("id") == type_id]
    assert len(found) == 1, (stem, type_id, len(found))
    schema = found[0]
    variants = schema["layout"]["variants"]
    assert [item["name"] for item in variants] == members
    assert all(item["fields"] == [] for item in variants)
    assert schema["counts"]["leaves"] == 1
    assert schema["typeFingerprint"] == fingerprint(type_id)
    return schema

named_id = "NamedEnumMembers.RecipientKind"
other_id = "OtherModule.RecipientKind"
named = enum_schema("NamedEnumMembers.describe", named_id)
assert named == enum_schema("NamedEnumMembers.compareModules", named_id)
other = enum_schema("NamedEnumMembers.compareModules", other_id)
assert named["typeFingerprint"] != other["typeFingerprint"]
for name, schema in (("named-enum-members", named), ("other-module-recipient-kind", other)):
    (output / f"{name}.schema.json").write_text(
        json.dumps(schema, separators=(",", ":")) + "\n")
print("Extracted two distinct compiler-emitted enum schemas with matching members")
PY

cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --lib
libdir="$CARGO_TARGET_DIR/debug"
clang++ -std=c++17 -Wall -Wextra -Werror \
  runtime/tests/named_enum_aggregate_cpp_smoke.cpp -Iruntime/include \
  -L "$libdir" -lnoctium_runtime "-Wl,-rpath,$libdir" \
  -o "$scratch/named-enum-aggregate-smoke"
"$scratch/named-enum-aggregate-smoke" \
  "$scratch/named-enum-members.schema.json" \
  "$scratch/other-module-recipient-kind.schema.json"
python3 scripts/check-compact-capability-register.py
python3 scripts/check-branding.py
git diff --check
shasum -a 256 \
  tests/NamedEnumMembers.lean \
  tests/compact/NamedEnumMembers.compact \
  tests/compact/named-enum-members.mjs \
  runtime/tests/named_enum_aggregate_cpp_smoke.cpp \
  "$scratch/native/NamedEnumMembers.describe.witness.control.json" \
  "$scratch/native/NamedEnumMembers.describe.impact.json" \
  "$scratch/native/NamedEnumMembers.describe.zkir" \
  "$scratch/native/NamedEnumMembers.compareModules.witness.control.json" \
  "$scratch/native/NamedEnumMembers.compareModules.impact.json" \
  "$scratch/native/NamedEnumMembers.compareModules.zkir" \
  "$scratch/named-enum-members.schema.json" \
  "$scratch/other-module-recipient-kind.schema.json"
```

Compact reports `[false, 2]` for `ShieldedUser = 0` and `[true, 2]` for
`Contract = 2`. The C++ smoke reports
`Compiler-emitted fieldless enum C aggregate roundtrip and rejection checks passed`.
The schema extraction checks both full canonical fingerprints and all three
ordered fieldless variants. For each valid C encoding, the single Native field
slot is exactly 32 little-endian bytes with the ordinal in the first byte and
31 zero bytes after it.

At the tested source revision, the compiler-emitted fingerprints are:

```text
NamedEnumMembers.RecipientKind:
NoctiumCompositeTypeV1;e30:NamedEnumMembers.RecipientKindNoctiumCompositeLayoutV1;0;1;E30:NamedEnumMembers.RecipientKind3;V12:ShieldedUser0;V14:UnshieldedUser0;V8:Contract0;

OtherModule.RecipientKind:
NoctiumCompositeTypeV1;e25:OtherModule.RecipientKindNoctiumCompositeLayoutV1;0;1;E25:OtherModule.RecipientKind3;V12:ShieldedUser0;V14:UnshieldedUser0;V8:Contract0;
```

Source SHA-256 values at this tested revision:

| File | SHA-256 |
| --- | --- |
| `tests/NamedEnumMembers.lean` | `74d3d80247226072a56ad3bebb783ec3234225b410a50836d7f78de3b61481a6` |
| `tests/compact/NamedEnumMembers.compact` | `4cfe48638bc30d8170154a4b4f7e2b28f4da9b77669067776c52f8abf2e04f68` |
| `tests/compact/named-enum-members.mjs` | `721f0dd00a48218c9f83f10e8073a4fcceb740dc1c9a18239bdf018974c4a338` |
| `runtime/tests/named_enum_aggregate_cpp_smoke.cpp` | `f8b5ac5bc1037af0045e7616fc4eb486c07a509e63085d724bc19d52bfcadd6d` |

Fresh selected artifact SHA-256 values:

| Artifact | SHA-256 |
| --- | --- |
| `NamedEnumMembers.describe.witness.control.json` | `07b8ffdb4412d310b49fc20481be7af69b442040190a348d54e6c8b7e95bf710` |
| `NamedEnumMembers.describe.impact.json` | `1eb05062408f9a137ac189df145367454d5b3a931792160c6d08c1fa1f0773b3` |
| `NamedEnumMembers.describe.zkir` | `047c064f9383c1276a8ba3fee0b4da6ce2e098bc5d327157be95af2b846b544c` |
| `NamedEnumMembers.compareModules.witness.control.json` | `366f86897d28b6c51355176c970b2449a0343a120e9a2cf5a652cbb767ec1723` |
| `NamedEnumMembers.compareModules.impact.json` | `251f1d25422ae222f49687cf81f9f90be268935fc8a3852d404bd9a70004d770` |
| `NamedEnumMembers.compareModules.zkir` | `152f9f74ce36f3cabae5b39f87d13a75c56463b3103cd13d285fe1f668efc4cd` |
| `named-enum-members.schema.json` | `4e34b74068e641edbc40cd574822d4b0068622938d90363d00ec086fe1c43a83` |
| `other-module-recipient-kind.schema.json` | `aadeee5acf74012c3a58a02e8785d9b40deaa5b4ead3c5cbdc127e9010c9fe42` |
