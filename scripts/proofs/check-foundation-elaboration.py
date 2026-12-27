#!/usr/bin/env python3
"""Check Foundation declarations and decision rules against pinned kernel exports."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BOUNDED = runpy.run_path(str(HERE / "check-bounded-scalars-audit.py"))
CLAIM = runpy.run_path(str(HERE / "check-private-claim-audit.py"))
PRODUCER = runpy.run_path(str(HERE / "check-bounded-scalars-operation.py"))
TOOLS = PRODUCER["TOOLS"]
RUN = runpy.run_path(str(ROOT / "scripts/run_identity.py"))
AUDITOR = HERE / "AuditFoundationElaboration.lean"
PROOF_PINS = {
    "BoundedScalars.apply": "c1e8a8d6fac7433e9ba2e45792ad7c3ba119f30b6e04f1353e58b96248255a1b",
    "PrivateClaim.claim": "30c989613d79dbf1a998f775f7ffac773b8496ef91666b27b6b217ce4b6d8e94",
}


def export_digest(path: Path) -> str:
    if path.is_symlink() or not path.is_file() or not 0 < path.stat().st_size <= TOOLS["LIMIT"]:
        raise ValueError(f"expected a bounded Lean export: {path.name}")
    return TOOLS["digest"](path)


def require_export_pin(path: Path, pin: str) -> None:
    if export_digest(path) != pin:
        runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"](path.name, pin, export_digest(path), after=path.read_bytes(), sources=("proofs", "Noctium"))
        raise ValueError(f"Foundation elaboration export pin mismatch: {path.name}")


def replay(operation: str, *, export_path: Path | None = None) -> dict:
    proof_pin = PROOF_PINS[operation]
    contract = operation.split(".")[0]
    verification = f"proofs.{contract}Verification"
    elaboration = f"proofs.{contract}Elaboration"
    modules = [f"examples.{contract}"]
    if operation == "PrivateClaim.claim":
        modules.append("proofs.PrivateClaim")
        model_pin = CLAIM["MODEL_PIN"].read_text().strip()
        anchors = [*CLAIM["MODEL_ROOTS"], *CLAIM["OPERATION_ROOTS"], *CLAIM["AXIOMS"]]
        controls = ["rejects_bypassed_absence", "rejects_public_direction"]
    else:
        model_pin = BOUNDED["TRUSTED_MODEL_SHA256"]
        anchors = BOUNDED["MODEL_ROOTS"]
        controls = ["rejects_swapped_visibility", "rejects_changed_total_guard", "rejects_added_return"]
    roots = [f"Noctium.{contract}Elaboration.{suffix}" for suffix in
             ["exact_declaration", "decision", *controls]]
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="foundation-elaboration-", dir=scratch) as directory:
        work = Path(directory)
        env = PRODUCER["producer_env"](work / "imports")
        for module in (*modules, verification, elaboration):
            PRODUCER["compile_module"](module, ROOT, env)

        model = work / "source-model.ndjson"
        PRODUCER["export"](model, verification, anchors, env)
        require_export_pin(model, model_pin)

        proof = work / "elaboration.ndjson"
        PRODUCER["export"](proof, elaboration, [*roots, *PRODUCER["AXIOMS"]], env)
        if export_path is not None:
            digest = export_digest(proof)
            with proof.open("rb") as source, export_path.open("xb") as destination:
                shutil.copyfileobj(source, destination)
            return {"operation": operation, "status": "exported-for-review",
                    "sourceModelSha256": model_pin, "proofExportSha256": digest,
                    "proofDeclarations": roots}

        require_export_pin(proof, proof_pin)
        result = subprocess.run(["lean", "--run", str(AUDITOR), operation, model, proof], cwd=ROOT, env=env,
                                capture_output=True, text=True, check=True, timeout=600)
        theorems = json.loads(result.stdout)
        if set(theorems) != set(roots):
            raise ValueError("Foundation elaboration replay returned different proof declarations")
        for name, theorem in theorems.items():
            if not theorem["proposition"].strip() or not set(theorem["axioms"]) <= set(PRODUCER["AXIOMS"]):
                raise ValueError(f"unexpected elaboration theorem or axiom set: {name}")
        require_export_pin(model, model_pin)
        require_export_pin(proof, proof_pin)
        return {"operation": operation, "status": "fresh-kernel-elaboration-checked",
                "sourceModelSha256": model_pin, "proofExportSha256": proof_pin,
                "proofDeclarations": roots, "theorems": theorems}


def recorded(operation: str) -> bytes:
    """Return the record of a replay that names its commit."""
    commit = RUN["committed_head"](ROOT)
    result = replay(operation)
    if RUN["committed_head"](ROOT) != commit:
        raise ValueError("the checkout changed during the elaboration replay")
    return RUN["render"]({**result, "commit": commit})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("operation", choices=PROOF_PINS)
    parser.add_argument("--export-proof", type=Path, metavar="NEW_FILE",
                        help="write a candidate export for review without issuing a checked result")
    args = parser.parse_args()
    try:
        if args.export_proof is None:
            result = recorded(args.operation).decode()
        else:
            result = json.dumps(replay(args.operation, export_path=args.export_proof), sort_keys=True) + "\n"
    except (AssertionError, OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    print(result, end="")


if __name__ == "__main__":
    main()
