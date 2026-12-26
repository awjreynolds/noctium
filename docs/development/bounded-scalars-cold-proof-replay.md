# Cold offline replay of BoundedScalars.apply

The replay uses the optimized relation from Noctium revision
`a275680540164310e554aea9ccc4f93ffdfe93ad`, which added the
[offline proof test](https://github.com/awjreynolds/noctium/blob/a275680540164310e554aea9ccc4f93ffdfe93ad/docs/development/bounded-scalars-proof-binding.md).
It uses the Ledger 9.1.0.1 and ZKIR 3.2.1 target profile. The lockfile pins
`midnight-ledger-v9` 1.0.1 at `a2b30128ca4b660b73a068e29b56b48ede8c9a74`
and the `zkir-321` backend to `midnight-zkir` 3.2.0 at
`7a51b3385bbf4bce3604df87a7c70867c9ab43c0`.

## Current source audit

The [Ledger 10 audit](../../tests/bounded-scalars-audit-evidence.json) records a separate run.
The two builders below used Ledger 9. Their results apply only to the earlier inputs.

| Ledger 10 input | SHA-256 |
| --- | --- |
| Target profile | `3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871` |
| Schema-3 manifest | `a2c25877f5fb681c5984fc4cd8067129e7696acee0837fc792ad8a366a17c8c6` |
| ZKIR | `8aeb08d81940acc480c24f1fc0bb7a091217b4f4c93fdcf15852016a8005093f` |
| Impact | `dfd99dc9af831a8dc7bbf1bd3d5a9298b590e625684c3db9551c973fb979f410` |

## Builders

| Builder | Environment | Dependency preparation | Network isolation |
| --- | --- | --- | --- |
| macOS | ARM64, macOS 26.7.3 (25G342), Xcode 27.2 (27B52), Python 3.15.1 | Installed Lean and Rust toolchains, prepopulated Cargo dependency cache | `sandbox-exec` with `(deny network*)` |
| Linux | ARM64, Debian 12 with glibc 2.36, GCC 12.2.0 and Python 3.11.2, Docker Desktop kernel 6.10.14-linuxkit | Official Linux Lean release and a separate Cargo dependency cache populated with `cargo fetch --locked` | Container with `--network none` |

Both used Lean 4.35.0 (`eb6cafb`) and Rust 1.100.0 (`0ef1bc386`).
The Linux builder used Docker's official
`rust:1.100.0-bookworm` image pinned to
`sha256:75d26c23c24cc6ea1cdabf0714a6bff8fd7bf3248716043fd7ae86dac7f41b94`.
The Linux Lean archive `lean-4.35.0-linux_aarch64.tar.zst` had SHA-256
`c8f0f8a3920e839718b1343e6781fd80a3e9b1024fbcd7078eb30f54e806b028`.
The builders ran on one physical host with separate operating systems,
toolchain binaries, and build directories.

## Reproduce

Prepare the pinned tools, locked Cargo dependencies, and official
`midnight-srs-2p7` for ZKIR 3.2.1 before disabling networking. On each builder, unpack a
fresh `git archive a275680540164310e554aea9ccc4f93ffdfe93ad` into a new
source directory. Use a fresh `.lake/` build, a nonexistent Cargo target
path, and a nonexistent artifact output path on each builder. Keep the
preparation and builds specific to each environment.

Run the following from the extracted source in the isolated environment.
Set `scratch` to an existing directory outside the source tree and `srs`
to the absolute path of the downloaded parameters.

```sh
set -eu
profile=profiles/midnight-ledger-9-zkir-3.2.1-target.json
profile_sha=02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093
srs_sha=e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d
export CARGO_TARGET_DIR="$scratch/target"
test ! -e .lake
test ! -e "$CARGO_TARGET_DIR"
test ! -e "$scratch/artifacts"
printf '%s  %s\n' "$srs_sha" "$srs" | shasum -a 256 --check
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean --run NoctiumMain.lean compile examples/BoundedScalars.lean \
  --target "$profile" --emit ledger --output "$scratch/artifacts"
python3 scripts/proofs/check-source-operation-artifacts.py \
  --artifacts "$scratch/artifacts" --profile "$profile" \
  --profile-sha256 "$profile_sha" --contract BoundedScalars --entrypoint apply
NOCTIUM_BOUNDED_SCALARS_PROOF_DIR="$scratch/artifacts" \
NOCTIUM_BOUNDED_SCALARS_PROOF_SRS="$srs" \
  cargo test --jobs 1 --offline --locked --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 \
    --test bounded_scalars_proof_binding -- --ignored --nocapture \
    --exact bounded_scalars_apply_generates_and_binds_a_native_proof
```

Save the proof test output from each run. Compare the single JSON record
from each successful test, including its operation, revision, and outcome fields.
Change one verifier-key digest digit in a private copy of the Linux record
and require the comparison to report only the changed field.

```sh
python3 - mac.log linux.log <<'PY'
import json
import sys
from pathlib import Path


def evidence(path):
    log = Path(path).read_text()
    records = [
        json.loads(line)
        for line in log.splitlines()
        if line.startswith("{") and '"statementSha256"' in line
    ]
    if len(records) != 1 or "test result: ok. 1 passed; 0 failed" not in log:
        raise SystemExit(f"{path}: expected one successful proof and one evidence record")
    return records[0]


def differences(left, right):
    return sorted(
        field for field in left.keys() | right.keys()
        if field not in left or field not in right or left[field] != right[field]
    )


mac, linux = map(evidence, sys.argv[1:])
fields = differences(mac, linux)
if fields:
    raise SystemExit(f"Record mismatch in {', '.join(fields)}")

key = linux["verifierKeySha256"]
changed = {**linux, "verifierKeySha256": ("0" if key[0] != "0" else "1") + key[1:]}
if differences(mac, changed) != ["verifierKeySha256"]:
    raise SystemExit("Changed-key control failed")
print(f"Matched {len(mac)} fields. Changed-key record rejected.")
print(json.dumps(mac, indent=2, sort_keys=True))
PY
```

## Results

Each builder generated a fresh proof using OS randomness. The verifier accepted
the ordered statement with expected value 510. Each builder rejected the same
proof against the statement prepared with expected value 509 and against the
statement with only the first Impact push changed to 509. Both runs measured
`k = 7` on ZKIR 3.2.1 and checked the digest and encoding of the official SRS.

All 15 fields of the two deterministic records matched. The comparison rejected
the record with a changed verifier-key digest. The Linux Rust build retried
with one Cargo job after the first process received SIGKILL. The retry used
the same pinned inputs, offline environment, and target directory created for
the cold build.

| Input or output | Shared SHA-256 |
| --- | --- |
| Source | `e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e` |
| Target profile | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` |
| Schema-3 manifest | `3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208` |
| ZKIR | `42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364` |
| Impact | `e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c` |
| Measured SRS | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Native tagged verifier key | `d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326` |
| Ordered native tagged public statement | `de2581236f18a02a86d50e51fe3c3aee11f25d6a184cd4de8006c121dc5e7d54` |

Key installation, host verification, and finalized ledger execution are tracked
in [#101](https://github.com/awjreynolds/noctium/issues/101).
