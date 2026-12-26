"""Record one audit of BoundedScalars.apply as tests/bounded-scalars-audit-evidence.json.

The record is the report of check-bounded-scalars-audit.py on this commit: it compiles the source,
exports both proofs and binds the emitted artifacts. That program does not read the record.
report-bounded-scalars.py and replay-bounded-scalars.sh compare later runs with it.
"""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
AUDIT_PROGRAM = "scripts/proofs/check-bounded-scalars-audit.py"
AUDIT = runpy.run_path(str(ROOT / AUDIT_PROGRAM))
CURRENT = AUDIT["CURRENT_TARGET"]
COMMITTED_COMPILER = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))[
    "committed_compiler"]
REPLAY = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
ReplayError, WRITE = REPLAY["ReplayError"], REPLAY["write_json"]
RECORD = "tests/bounded-scalars-audit-evidence.json"


def identity():
    return {"commit": REPLAY["committed_revision"]((RECORD,)),
            "compilerDigest": COMMITTED_COMPILER(ROOT).digest}


def export_model(scratch):
    """Compile the policy and export the model that the audit compares with its reviewed pin."""
    imports = scratch / "imports"
    environment = {name: value for name, value in os.environ.items() if name != "LEAN_PATH"}
    run = AUDIT["run"]
    library = run(["lake", "env", "printenv", "LEAN_PATH"], environment).strip()
    tool = ["lake", "env", "env", f"LEAN_PATH={imports}{os.pathsep}{library}"]
    for source in ("examples/BoundedScalars.lean", AUDIT["PROOF_SOURCE"]):
        output = (imports / source).with_suffix(".olean")
        output.parent.mkdir(parents=True)
        run([*tool, "lean", "-D", "Elab.async=false", "-o", str(output), source], environment)
    model = scratch / "model.ndjson"
    model.write_bytes(AUDIT["export"](AUDIT["PROOF_MODULE"], AUDIT["MODEL_ROOTS"], environment,
                                      tool))
    return model


def audit():
    """Run the audit and return its report."""
    with tempfile.TemporaryDirectory(prefix="noctium-bounded-scalars-record-") as directory:
        model = export_model(Path(directory))
        result = subprocess.run([sys.executable, "-B", AUDIT_PROGRAM, "--trusted-model-export",
                                 model], cwd=ROOT, capture_output=True, text=True, check=False)
    if result.returncode:
        raise ReplayError(f"the audit failed:\n{result.stdout}{result.stderr}")
    return json.loads(result.stdout)


def record():
    """Return the report with the commit and the compiler of its run."""
    before = identity()
    report = audit()
    if report["status"] != "passed":
        raise ReplayError(f"the audit reports the status {report['status']}")
    for name, target in (("the audit", report["targetProfile"]),
                         ("the artifacts", report["operationArtifacts"]["targetProfile"])):
        if target["name"] != CURRENT.name:
            raise ReplayError(f"{name} used the target {target['name']}, not {CURRENT.name}")
    if identity() != before:
        raise ReplayError("the checkout changed during the audit")
    return {**before, **report}


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit(__doc__)
    try:
        WRITE(ROOT / RECORD, record())
    except ReplayError as error:
        sys.exit(str(error))
    print(f"Wrote {RECORD}")
