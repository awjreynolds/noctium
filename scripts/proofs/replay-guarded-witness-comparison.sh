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
  echo "usage: $0 [--with-proofs [--bundle-dir PATH]] [zkir-3.2.1-build-directory]" >&2
  exit 2
fi
tool=
if (( $# )); then tool="$(cd "$1" && pwd)"; fi
cd "$(dirname "$0")/../.."
source scripts/noctium-dev-env.sh
tool=${tool:-"$NOCTIUM_CHECKOUT/build/experiments/1608-zkir"}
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
profile=profiles/midnight-ledger-9-zkir-3.2.1-target.json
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
emit optimized --dedup-range-checks
lean -D Elab.async=false -D warningAsError=true --run "$certificate" "$scratch" >&2

case_name=guarded_witness_comparison_replays_both_modes
NOCTIUM_GUARDED_COMPARISON_DIR="$scratch" \
  cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 --test guarded_witness "$case_name" \
    -- --exact --ignored --color never --format pretty | tee "$scratch/native.log" >&2
grep -Fxq "test $case_name ... ok" "$scratch/native.log"

case_name=control::completed_invocation_tests::guarded_journal::guarded_journal_retries
NOCTIUM_GUARDED_COMPARISON_DIR="$scratch" \
  cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 --lib "$case_name" \
    -- --exact --ignored --color never --format pretty | tee "$scratch/journal.log" >&2
grep -Fxq "test $case_name ... ok" "$scratch/journal.log"

if (( prove )); then
  case_name=guarded_witness_proves_both_branches
  NOCTIUM_GUARDED_COMPARISON_DIR="$scratch" \
    NOCTIUM_GUARDED_SRS="$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321/bls_midnight_2p7" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --no-default-features --features zkir-321 --test guarded_witness "$case_name" \
      -- --exact --ignored --color never --format pretty --nocapture | tee "$scratch/proofs.log" >&2
  grep -Fxq "test $case_name ... ok" "$scratch/proofs.log"
fi

if [[ -n $bundle ]]; then
  cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 --bin noctium-bundle >&2
fi
python3 -B - "$tool" "$scratch" "$profile" "$source_file" "$prove" "$bundle" <<'PY'
from pathlib import Path
import json
import os
import re
import runpy
import subprocess
import sys

tool, root, profile_path, source = map(Path, sys.argv[1:5])
helpers = runpy.run_path("scripts/proofs/check-source-operation-artifacts.py")
require, sha256 = helpers["require"], helpers["sha256"]
profile_pin = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"
source_pin = "ada1a784815f34f505be167b27e6650627ad97d7e775e0e86095dd182077cf66"
require(sha256(source.read_bytes()) == source_pin, "changed GuardedWitness source")
require(sha256(profile_path.read_bytes()) == profile_pin, "changed target profile")
profile = json.loads(profile_path.read_bytes())
native = profile["nativeSource"]
build = json.loads((tool / "build-manifest.json").read_bytes())
binary = tool / "bin/zkir"
require(build["repository"] == native["repository"] and build["revision"] == native["revision"]
        and build["requestedVersion"] == profile["zkir"]
        and build["binarySha256"] == sha256(binary.read_bytes()), "mismatched ZKIR build")
version = subprocess.check_output([binary, "--version"], text=True).strip()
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
    params = Path(os.environ["NOCTIUM_CHECKOUT"]) / "build/verified-params/ledger-9-zkir-321"
    require(sha256((params / "bls_midnight_2p7").read_bytes()) == proofs["srsSha256"],
            "guarded proof parameters changed")
    # Generate the CLI key from text in an empty directory, away from mock-compile sidecars.
    keys = root / "keys"
    keys.mkdir()
    ir = keys / "claim.zkir"
    ir.write_bytes((root / "baseline" / "GuardedWitness.claim.zkir").read_bytes())
    require(sha256(ir.read_bytes()) == proofs["zkirSha256"], "changed key generation input")
    verifier = keys / "claim.verifier"
    subprocess.run([binary, "compile", ir, keys / "claim.prover", verifier],
                   env={**os.environ, "MIDNIGHT_PP": str(params)}, stdout=sys.stderr, check=True)
    require(sha256(verifier.read_bytes()) == proofs["verifierSha256"] ==
            "bf9e2b98ec1639ff4bb411c5e9f5878776dcd684fbe51b36fc38472fc9c1a535",
            "guarded verifier key mismatch")
    proofs["cliVerifierMatched"] = True
    if sys.argv[6]:
        dest = Path(sys.argv[6])
        cli = Path(os.environ["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
        emitted = root / "baseline"
        ledger = Path("tests/deployment57-public/ledger.params")
        require(sha256(ledger.read_bytes()) ==
                "6b7cd98fb0b10d884db5b357877c7c26bf17f28a726918321a619913e90f7679",
                "changed ledger parameters")
        parts = [
            ("source", str(source), source), ("profile", "target.json", profile_path),
            ("metadata", "noctium.json", emitted / "noctium.json"),
            ("abi", "noctium_runtime.h", Path("runtime/include/noctium_runtime.h")),
            ("ledgerParameters", "ledger.params", ledger),
            ("toolchain", "native-zkir.json", tool / "build-manifest.json"),
            ("proverKey", "entrypoint.prover", keys / "claim.prover"),
            ("verifierKey", "entrypoint.verifier", verifier),
        ]
        for role, suffix in (("circuit", "zkir"), ("plan", "impact.json"),
                             ("witnessBinding", "witness.json"), ("witnessControl", "witness.control.json")):
            name = "GuardedWitness.claim." + suffix
            parts.append((role, name, emitted / name))
        recipe = root / "recipe.json"
        recipe.write_text(json.dumps({"schemaVersion": 1,
            "compilerRevision": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
            "files": [{"role": role, "name": name, "input": str(path.resolve())}
                      for role, name, path in parts]}))
        pin = json.loads(subprocess.check_output([cli, "assemble", recipe, dest]))["manifestSha256"]
        subprocess.run([cli, "verify", dest, pin], stdout=sys.stderr, check=True)
        require(sha256((dest / "manifest.json").read_bytes()) == pin, "bundle manifest mismatch")
        proofs["bundleManifestSha256"] = pin
print(json.dumps({
    "operation": "GuardedWitness.claim", "sourceSha256": source_pin, "profileSha256": profile_pin,
    "tool": {"revision": native["revision"], "version": version, "sha256": build["binarySha256"]},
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
