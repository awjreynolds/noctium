#!/usr/bin/env bash
# Local #93 replay. The pinned compiler toolchain and native sizer are trusted.
set -euo pipefail
prove=0
if [[ ${1:-} == --with-proofs ]]; then prove=1; shift; fi
bundle=
if [[ ${1:-} == --bundle-dir ]]; then
  if [[ "$prove" != 1 || -z ${2:-} || -e "$2" ]]; then
    echo "bundle export requires --with-proofs and a new output directory" >&2
    exit 2
  fi
  bundle=$2
  if [[ $bundle != /* ]]; then bundle="$PWD/$bundle"; fi
  shift 2
fi
if (( $# > 1 )); then
  echo "usage: $0 [--with-proofs [--bundle-dir PATH]] [PUBLISHED_ZKIR_V4]" >&2
  exit 2
fi
if [[ -n $bundle && -z ${NOCTIUM_ZKIR_BUILD_DIR:-} ]]; then
  echo "bundle export requires NOCTIUM_ZKIR_BUILD_DIR, because a bundle records how its zkir was built" >&2
  exit 2
fi
program=
if (( $# )); then program="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
program=${program:-"$NOCTIUM_CHECKOUT/build/published/zkir-v4"}
python3 -B -c 'import runpy, sys; from pathlib import Path
runpy.run_path("scripts/zkir/published_tool.py")["published_program"](Path(sys.argv[1]))' "$program"
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/guarded-comparison.XXXXXX")"
journal_pid=
cleanup() {
  if [[ -n "$journal_pid" ]]; then
    wait "$journal_pid" || true
  fi
  rm -rf -- "$scratch"
}
trap cleanup EXIT
source_file=tests/GuardedWitness.lean
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
certificate=scripts/proofs/GuardedWitnessComparison.lean
unset LEAN_PATH LEAN_SRC_PATH
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification.NativeRelationJson \
  Noctium.Verification.ImpactScheduleComparison Noctium.Witness.Semantics \
  Noctium.Witness.HostCasCorrelation >&2
LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
mkdir -p "$scratch/imports/tests" "$scratch/imports/proofs" "$scratch/imports/scripts/proofs"
# The journal proof has no dependencies on the guarded compiler fixtures.
lean -D Elab.async=false -D warningAsError=true -o "$scratch/imports/proofs/JournalLifecycle.olean" \
  proofs/JournalLifecycle.lean >&2 &
journal_pid=$!
lean -D Elab.async=false -D warningAsError=true -o "$scratch/imports/proofs/GuardedWitnessRelation.olean" \
  proofs/GuardedWitnessRelation.lean >&2
module="$scratch/imports/tests/GuardedWitness.olean"
lean -D Elab.async=false -o "$module" "$source_file" >&2
for proof in GuardedWitnessSource GuardedWitnessImpact GuardedWitnessOperation GuardedWitnessControl \
    GuardedWitnessDisclosure; do
  lean -D Elab.async=false -D warningAsError=true -o "$scratch/imports/proofs/$proof.olean" \
    "proofs/$proof.lean" >&2
done
wait "$journal_pid"
journal_pid=
lean -D Elab.async=false -D warningAsError=true -o "$scratch/imports/proofs/GuardedWitnessJournal.olean" \
  proofs/GuardedWitnessJournal.lean >&2
lean -D Elab.async=false -D warningAsError=true -o "$scratch/imports/scripts/proofs/GuardedWitnessRecorder.olean" \
  scripts/proofs/GuardedWitnessRecorder.lean >&2
lean --deps "$certificate" | grep -Fx "$module" >&2

emit() {
  local mode=$1
  shift
  lean --run NoctiumMain.lean compile "$source_file" --target "$profile" \
    --emit ledger --emit witness "$@" --output "$scratch/$mode" >&2
}
emit baseline
if [[ -n "${NOCTIUM_PIN_REVIEW:-}" && -n "${bundle:-}" ]]; then
  python3 -B scripts/proofs/pin_review.py guarded "$scratch/baseline"
fi
emit optimized --dedup-range-checks
lean -D Elab.async=false -D warningAsError=true --run "$certificate" "$scratch" >&2

unset LEAN_PATH
case_name=guarded_witness_comparison_replays_both_modes
NOCTIUM_GUARDED_COMPARISON_DIR="$scratch" \
  cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
    --test guarded_witness "$case_name" \
    -- --exact --ignored --color never --format pretty | tee "$scratch/native.log" >&2
grep -Fxq "test $case_name ... ok" "$scratch/native.log"

case_name=control::completed_invocation_tests::guarded_journal::guarded_journal_retries
NOCTIUM_GUARDED_COMPARISON_DIR="$scratch" \
  cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
    --lib "$case_name" \
    -- --exact --ignored --color never --format pretty | tee "$scratch/journal.log" >&2
grep -Fxq "test $case_name ... ok" "$scratch/journal.log"

if (( prove )); then
  case_name=guarded_witness_proves_both_branches
  NOCTIUM_GUARDED_COMPARISON_DIR="$scratch" \
    NOCTIUM_GUARDED_SRS="$NOCTIUM_CHECKOUT/build/verified-params/bls_midnight_2p9" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
    --test guarded_witness "$case_name" \
      -- --exact --ignored --color never --format pretty --nocapture | tee "$scratch/proofs.log" >&2
  grep -Fxq "test $case_name ... ok" "$scratch/proofs.log"
fi

if [[ -n $bundle ]]; then
  lake build noctium >&2
  cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
    --bin noctium-bundle >&2
fi
python3 -B - "$program" "$scratch" "$profile" "$source_file" "$prove" "$bundle" <<'PY'
from pathlib import Path
import json
import os
import re
import runpy
import subprocess
import sys

program, root, profile_path, source = map(Path, sys.argv[1:5])
helpers = runpy.run_path("scripts/proofs/check-source-operation-artifacts.py")
require, sha256 = helpers["require"], helpers["sha256"]
profile_pin = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
source_pin = "ada1a784815f34f505be167b27e6650627ad97d7e775e0e86095dd182077cf66"
require(sha256(source.read_bytes()) == source_pin, "changed GuardedWitness source")
require(sha256(profile_path.read_bytes()) == profile_pin, "changed target profile")
binary, identity = runpy.run_path("scripts/zkir/published_tool.py")["published_program"](program)
builder = binary
if sys.argv[6]:
    profile = json.loads(profile_path.read_bytes())
    native = profile["nativeSource"]
    tool = Path(os.environ["NOCTIUM_ZKIR_BUILD_DIR"]).resolve(strict=True)
    build = json.loads((tool / "build-manifest.json").read_bytes())
    builder = tool / "bin/zkir"
    require(build["repository"] == native["repository"] and build["revision"] == native["revision"]
            and build["requestedVersion"] == profile["zkir"]
            and build["binarySha256"] == sha256(builder.read_bytes()), "mismatched ZKIR build")
    version = subprocess.check_output([builder, "--version"], text=True).strip()
    require(version == build["version"] == native["reportedCliVersion"], "unexpected ZKIR version")


def measure(mode):
    directory = root / mode
    bound = helpers["bind_operation"](directory, profile_path, profile_pin, "GuardedWitness", "claim")
    operation = bound["operation"]
    require(operation["circuit"] == "guardedWitnessValues", "wrong witness circuit")
    path = directory / operation["circuitFile"]
    relation = path.read_bytes()
    rows = json.loads(relation)["instructions"]
    require(not path.with_suffix(".bzkir").exists(), "unexpected cached binary relation")
    # mock-compile writes a .bzkir sidecar. Only inventory the compiler outputs.
    files = {p.name: sha256(p.read_bytes()) for p in directory.iterdir()}
    result = subprocess.run([binary, "mock-compile", path], check=True, text=True, capture_output=True)
    sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", result.stderr)
    require(len(sizes) == 1 and path.read_bytes() == relation, "unexpected size or relation change")
    k, count = map(int, sizes[0])
    return {"sha256": files, "instructions": len(rows), "bytes": len(relation),
            "lessThan": sum(row["op"] == "less_than" for row in rows),
            "assertions": sum(row["op"] == "assert" for row in rows), "k": k, "rows": count}


baseline, optimized = measure("baseline"), measure("optimized")
require(baseline == optimized, "GuardedWitness emission or sizing changed between modes")
proofs = None
if sys.argv[5] == "1":
    markers = [line.removeprefix("GUARDED_PROOFS=") for line in (root / "proofs.log").read_text().splitlines()
               if line.startswith("GUARDED_PROOFS=")]
    require(len(markers) == 1, "missing or duplicate guarded proof report")
    proofs = json.loads(markers[0])
    require(proofs["verified"] == 8 and proofs["fields"] == 22 and proofs["sameStatementPerPair"] is True
            and proofs["rejectedFieldChanges"] == 176
            and proofs["rejectedCrossCaseStatements"] == 40
            and proofs["zkirSha256"] == baseline["sha256"]["GuardedWitness.claim.zkir"],
            "guarded proof binding mismatch")
    params = Path(os.environ["NOCTIUM_CHECKOUT"]) / "build/verified-params"
    require(sha256((params / "bls_midnight_2p9").read_bytes()) == proofs["srsSha256"],
            "guarded proof parameters changed")
    # Generate the CLI key from text in an empty directory, away from mock-compile sidecars.
    keys = root / "keys"
    keys.mkdir()
    ir = keys / "claim.zkir"
    ir.write_bytes((root / "baseline" / "GuardedWitness.claim.zkir").read_bytes())
    require(sha256(ir.read_bytes()) == proofs["zkirSha256"], "changed key generation input")
    verifier = keys / "claim.verifier"
    subprocess.run([builder, "compile", ir, keys / "claim.prover", verifier],
                   env={**os.environ, "MIDNIGHT_PP": str(params)}, stdout=sys.stderr, check=True)
    require(sha256(verifier.read_bytes()) == proofs["verifierSha256"] ==
            "8f8f90c1bff1cf44690b4f8ec30b8816a27a8043b97b740e2554d7f82f1a7048",
            f"guarded verifier key mismatch: {proofs['verifierSha256']} from the runtime, "
            f"{sha256(verifier.read_bytes())} from the published program")
    proofs["cliVerifierMatched"] = True
    if sys.argv[6]:
        dest = Path(sys.argv[6])
        cli = Path(os.environ["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
        emitted = root / "baseline"
        committed_compiler = runpy.run_path("scripts/compiler_identity.py")["committed_compiler"]
        compiler = committed_compiler(Path.cwd(), source, profile_path, proof=True)
        parts = [
            ("source", str(source), source), ("profile", "target.json", profile_path),
            ("metadata", "noctium.json", emitted / "noctium.json"),
            ("abi", "noctium_native.h", compiler.header),
            ("toolchain", "native-zkir.json", tool / "build-manifest.json"),
        ]
        for role, suffix in (("circuit", "zkir"), ("plan", "impact.json"),
                             ("witnessBinding", "witness.json"), ("witnessControl", "witness.control.json")):
            name = "GuardedWitness.claim." + suffix
            parts.append((role, name, emitted / name))
        recipe = root / "recipe.json"
        recipe.write_text(json.dumps({"schemaVersion": 2, "compilerDigest": compiler.digest,
            "files": [{"role": role, "name": name, "input": str(path.resolve())}
                      for role, name, path in parts]}))
        bundler_env = {**os.environ, "MIDNIGHT_PP": str(params)}
        pin = json.loads(subprocess.check_output([cli, "assemble", recipe, dest],
                                                 env=bundler_env))["manifestSha256"]
        subprocess.run([cli, "verify", dest, pin], env=bundler_env, stdout=sys.stderr, check=True)
        require(sha256((dest / "manifest.json").read_bytes()) == pin, "bundle manifest mismatch")
        proofs["bundleManifestSha256"] = pin
print(json.dumps({
    "operation": "GuardedWitness.claim", "sourceSha256": source_pin, "profileSha256": profile_pin,
    "tool": identity,
    "certificate": "Noctium.GuardedWitnessComparison.check_sound",
    "relationCertificate": "Noctium.GuardedWitnessRelation.decoded_iff",
    "operationCertificate": "Noctium.GuardedWitnessOperation.preservation",
    "acceptanceCertificate": "Noctium.GuardedWitnessOperation.source_native_iff",
    "providerCertificate": "Noctium.GuardedWitnessControl.schedule",
    "observerCertificates": ["Noctium.GuardedWitnessDisclosure." + name
                             for name in ("callbacks_iff", "staged_iff", "same_statement_iff")],
    "recorderCertificate": "Noctium.Witness.Semantics.recordInvocation_replayInvocation_matches",
    "journalReplay": {"test": "guarded_journal_retries", "chain": "synthetic", "store": "in-memory"},
    "journalCertificates": ["Noctium.GuardedWitnessJournal." + name
                            for name in ("outcome", "issued_requires_completion", "issuance_possible_iff")],
    "modes": ["rangeAndAssertions", "includingComparisons"], "both": baseline,
    "method": "zkir mock-compile", "proofsGenerated": proofs is not None,
    **({"nativeProofs": proofs} if proofs is not None else {}),
}, sort_keys=True, indent=2))
PY
