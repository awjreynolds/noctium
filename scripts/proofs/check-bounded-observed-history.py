#!/usr/bin/env python3
"""Check a reviewed scalar history proof export against exact emitted ledger bytes."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FOUNDATION = runpy.run_path(str(HERE / "check-foundation-source-profile.py"))
CHECKED = runpy.run_path(str(HERE / "verify-proof-profile.py"))["checked"]
PRODUCER = runpy.run_path(str(HERE / "check-bounded-scalars-operation.py"))
OPERATION = "BoundedScalars.apply"
PLAN = OPERATION + ".impact.json"
CALL = OPERATION + ".zkir"
AXIOM_MODEL_PIN = runpy.run_path(str(HERE / "check-foundation-supplement.py"))["MODEL"]
PROOF_PIN = "ab6d8a564b18d9367437aabbe4e045ede1f61e0c01d66bdd6093a5072ad04943"
MODULE = "BoundedScalarsObservedHistoryCertificate"
ROOTS = [f"{MODULE}.{suffix}" for suffix in ("call_decoded", "plan_schedule", "source_history", "history_shape")]
DEPENDENCIES = (
    "examples.BoundedScalars", "proofs.BoundedScalarsVerification", "proofs.BoundedScalarsIdentity",
    "proofs.BoundedScalarsOperation", "proofs.BoundedScalarsReconstruction", "proofs.BoundedScalarsABI",
    "proofs.BoundedScalarsObservedSoundness", "proofs.BoundedScalarsSourceHistory",
    "proofs.BoundedScalarsObservedHistory",
)


def read_artifacts(directory):
    pins = FOUNDATION["ARTIFACT_PINS"][OPERATION]
    return {name: CHECKED(directory / name, pin) for name, pin in pins.items()}


def certificate_source(files):
    def lean_bytes(name):
        return "[" + ", ".join(map(str, files[name])) + "]"

    return f"""import proofs.BoundedScalarsObservedHistory

set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

namespace {MODULE}

open Noctium Noctium.Verification NativeRelation
open BoundedScalarsObservedHistory (History)
open BoundedScalarsSourceHistory (Call Shape replay)
open BoundedScalarsVerification (state)

def planBytes : ArtifactBytes.Bytes := {lean_bytes(PLAN)}
def callBytes : ArtifactBytes.Bytes := {lean_bytes(CALL)}

theorem call_decoded :
    BoundedScalarsOperation.decode callBytes = .ok ⟨[], BoundedScalarsRelation.program⟩ := by
  have parsed : (BoundedScalarsOperation.decode callBytes).toOption =
      some ⟨[], BoundedScalarsRelation.program⟩ := by decide +kernel
  cases result : BoundedScalarsOperation.decode callBytes <;> simp_all [Except.toOption]

theorem plan_schedule : BoundedScalarsImpact.Matches (ArtifactBytes.tree planBytes) := by
  unfold BoundedScalarsImpact.Matches
  decide +kernel

theorem source_history (hash : Hash) {{prior final : Nat}}
    {{requests : List Call}} {{decisions : List (Option Nat)}}
    (steps : History planBytes callBytes hash prior requests decisions final) (bound : prior ≤ 510) :
    (replay requests (state prior)).1.map Except.toOption = decisions ∧
    (replay requests (state prior)).2 = state final :=
  BoundedScalarsObservedHistory.source_history_decoded plan_schedule call_decoded steps bound

theorem history_shape (hash : Hash) {{prior final : Nat}}
    {{requests : List Call}} {{decisions : List (Option Nat)}}
    (steps : History planBytes callBytes hash prior requests decisions final) (bound : prior ≤ 510) :
    Shape prior (decisions.filterMap id) (state final) :=
  BoundedScalarsObservedHistory.history_shape_decoded plan_schedule call_decoded steps bound

#print axioms call_decoded
#print axioms plan_schedule
#print axioms source_history
#print axioms history_shape

end {MODULE}
"""


def export_digest(path):
    if path.is_symlink() or not path.is_file() or not 0 < path.stat().st_size <= PRODUCER["TOOLS"]["LIMIT"]:
        raise ValueError(f"expected a bounded Lean export: {path.name}")
    return PRODUCER["TOOLS"]["digest"](path)


def require_export_pin(path, pin):
    if export_digest(path) != pin:
        raise ValueError(f"BoundedScalars observed history export pin mismatch: {path.name}")


def replay(directory, *, export_path=None):
    files = read_artifacts(directory)
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="bounded-history-certificate-", dir=scratch) as name:
        work = Path(name)
        snapshot = work / "artifacts"
        snapshot.mkdir()
        for filename, contents in files.items():
            (snapshot / filename).write_bytes(contents)
        env = PRODUCER["producer_env"](work / "imports")
        for dependency in DEPENDENCIES:
            PRODUCER["compile_module"](dependency, ROOT, env)
        subprocess.run(["lean", "--run", str(ROOT / "tests/scalars/BoundedScalarsIdentity.lean"), snapshot],
                       cwd=ROOT, env=env, stdout=subprocess.PIPE, check=True, timeout=120)
        (work / f"{MODULE}.lean").write_text(certificate_source(files), encoding="utf-8")
        PRODUCER["compile_module"](MODULE, work, env)
        proof = work / "proof.ndjson"
        PRODUCER["export"](proof, MODULE, [*ROOTS, *PRODUCER["AXIOMS"]], env)
        digest = export_digest(proof)
        if export_path is None:
            model = work / "axioms.ndjson"
            PRODUCER["export"](model, MODULE, PRODUCER["AXIOMS"], env)
            require_export_pin(model, AXIOM_MODEL_PIN)
            require_export_pin(proof, PROOF_PIN)
            subprocess.run(["lean", "--run", str(HERE / "AuditBoundedObservedHistory.lean"), model, proof],
                           cwd=ROOT, env=env, stdout=subprocess.PIPE, check=True, timeout=600)
            require_export_pin(model, AXIOM_MODEL_PIN)
            require_export_pin(proof, PROOF_PIN)
        if read_artifacts(directory) != files:
            raise ValueError("BoundedScalars ledger bytes changed during review")
        if export_path is not None:
            with proof.open("rb") as data, export_path.open("xb") as output:
                shutil.copyfileobj(data, output)
        return {
            "operation": OPERATION,
            "status": "fresh-kernel-history-checked" if export_path is None else "exported-for-review",
            "ledgerSha256": FOUNDATION["ARTIFACT_PINS"][OPERATION],
            "proofExportSha256": digest,
            "proofDeclarations": ROOTS,
            "executionScope": "Decoded BoundedScalars histories for the exact reviewed ledger emission",
            "productionIdentityCheck": "Exact production emission checked separately by the local executable checker.",
            "compiledContractVerified": False,
            "releaseApproved": False,
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--artifacts", type=Path, required=True)
    parser.add_argument("--export-proof", type=Path, metavar="NEW_FILE",
                        help="write an unreviewed candidate and skip kernel approval")
    args = parser.parse_args()
    try:
        result = replay(args.artifacts, export_path=args.export_proof)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
