#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Build every library module before checking standalone test imports.
python3 - <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import platform
import subprocess
import tempfile

modules = sorted(".".join(path.with_suffix("").parts) for path in Path("Noctium").rglob("*.lean"))
subprocess.run(["lake", "build", "Noctium", "noctium", *modules], check=True)

# These sources must fail elaboration for the stated reason.
rejections = {
    "BalancedUintProductInvalid": "unsigned type exceeds target maximum",
    "ComputedByteWindowInvalid": "byte slice bounds must satisfy",
    "Curve25519ScalarArithmeticMixed": "foreignAdd requires matching curve and role",
    "EmptyLoopReturnInvalid": "unexpected token 'return'; expected 'end'",
    "EndVectorSliceInvalid": "slice requires start ≤ stop ≤ sequence length",
    "EnumOrdinalBoundaryInvalid": "wire codec requires a byte length from 2 through 1024",
    "FixedByteSliceEmptyInvalid": "byte slice bounds must satisfy",
    "FixedBytesCodecPaddingInvalid": "deserialize requires at least 33 bytes",
    "GenericSpecializationReversedInvalid": "finite range start exceeds its stop",
    "HelperShadowInvalid": "helper 'measure' is hidden by a value binding",
    "NamedFoldOverloadsInvalid": "no compatible helper overload 'step'",
    "NamedMapOverloadsInvalid": "no compatible helper overload 'selected'",
    "NativeBytesConcatInvalid": "Noctium expression type mismatch",
    "NestedGenericForwardingInvalid": "specialization kind mismatch for 'U'",
    "NominalUIntEqualityInvalid": "eq nominal UInt operands must have the same nominal type",
    "OrdinaryTupleInputsInvalid": "tuple index 2 is out of bounds",
    "ReadableConditionalFieldInvalid": "mixed Field and UInt conditional arms require an explicit Field cast",
    "TwoByteUintCodecInvalid": "serialize requires a byte length from 2 through 1024",
    "TypedHelperOverloadsInvalid": "ambiguous helper overload 'selected'",
    "TypedOctetCastInvalid": "packBytes element requires an unsigned type within UInt8",
    "Utf8ByteDestinationTooNarrow": "Noctium expression type mismatch",
    "Utf8ByteLiteralTooNarrow": "byte string literal exceeds its declared length 1",
    "ZeroOnlyUintMultiplyInvalid": "unsigned type exceeds target maximum",
    "ZeroWidthByteToField": "fromBytesChecked requires at least one byte",
    "ZeroWidthFieldToByte": "toBytes requires a byte width from 1 through 1024",
}

sources = set(Path("tests").glob("*.lean"))
sources.remove(Path("tests/UInt128LedgerReadBoundArtifacts.lean"))  # Generated below.
for stem in rejections:
    if Path("tests", stem + ".lean") not in sources:
        raise SystemExit(f"Missing rejection fixture: {stem}")

Path("build/experiments").mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir="build/experiments") as scratch:
    root = Path(scratch).resolve()
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    os.environ["LEAN_PATH"] = str(root) + os.pathsep + lake_path

    # Reuse the shared compiler already built for noctium. Interpreting large
    # witness loops and signature codecs repeats the lowering work in Lean's VM.
    lean = ["lean"]
    suffix = {"Darwin": "dylib", "Linux": "so"}.get(platform.system())
    library = Path(f".lake/build/lib/libnoctium_Noctium.{suffix}")
    if suffix and library.is_file():
        lean.append(f"--load-dynlib={library.resolve()}")

    # Compile dependencies before their standalone consumers. Control fixtures
    # use bare imports, so their sibling modules need tests/ as the Lean root.
    def build(source, base=Path(".")):
        output = root / source.relative_to(base).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([*lean, f"--root={base}", "-o", output, source], check=True)
        sources.discard(source)

    for name in ("examples/PrivateClaim", "proofs/PrivateClaim", "proofs/PrivateClaimVerification",
                 "examples/OpaqueUploadContinuation", "tests/PagedOpaqueBridge"):
        build(Path(name + ".lean"))
    siblings = {Path("tests", line.split()[1] + ".lean") for source in sources
                for line in source.read_text().splitlines()
                if line.startswith("import ") and len(line.split()) == 2}
    for source in sorted(siblings & sources):
        build(source, Path("tests"))

    def check(source):
        print(f"Checking {source}", flush=True)
        expected = rejections.get(source.stem)
        if not expected:
            subprocess.run([*lean, source], check=True)
            return
        result = subprocess.run([*lean, source], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        count = 2 if source.stem == "ReadableConditionalFieldInvalid" else 1
        errors = [line for line in result.stdout.splitlines() if "error:" in line]
        if result.returncode != 1 or sum(expected in line for line in errors) != count:
            raise SystemExit(f"{source}: expected {count} rejection(s) containing {expected!r}\n{result.stdout}")

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(check, sorted(sources)))

PY

lake build Noctium.Verification.UInt128ReadBound
mkdir -p .lake/build/lib/lean/tests build/experiments
lake env lean -o .lake/build/lib/lean/tests/UInt128BoundProbe.olean tests/UInt128BoundProbe.lean
artifact_dir="$(mktemp -d build/experiments/uint128-ledger-read.XXXXXX)"
trap 'rm -rf "$artifact_dir"' EXIT
.lake/build/bin/noctium compile tests/UInt128BoundProbe.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output "$artifact_dir/strict"
.lake/build/bin/noctium compile tests/UInt128BoundProbe.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --ledger-read-bound UInt128BoundProbe.readSupply --output "$artifact_dir/optimized"
NOCTIUM_UINT128_READ_BOUND_ARTIFACT_DIR="$artifact_dir" \
  lake env lean tests/UInt128LedgerReadBoundArtifacts.lean

lake exe noctium check examples/PrivateClaim.lean
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch" "$artifact_dir"' EXIT
lake exe noctium compile examples/PrivateClaim.lean --output "$scratch/claim"
bash scripts/proofs/check-private-claim.sh
bash tests/component-disclosure-cli.sh
