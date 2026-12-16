#!/usr/bin/env python3
"""Export the BoundedScalars.apply roles for review, or audit an independent pin."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TOOLS = runpy.run_path(str(ROOT / "scripts/proofs/check-generic-state-proof-audit.py"))
MODULE = "proofs.BoundedScalarsOperation"
SOUND = "Noctium.BoundedScalarsOperation.soundness"
COMPLETE = "Noctium.BoundedScalarsOperation.completeness"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FIXTURE = "BoundedScalarsAuditFixtures"
POLICY = "Noctium.BoundedScalarsVerification.policy"


def producer_env(imports: Path) -> dict[str, str]:
    # Lake prepends its library path. Put the temporary producer modules before
    # any old examples or proofs in the local build tree, including at export.
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    for key in ("LEAN_PATH", "PATH"):
        env[key] = TOOLS["command"](["lake", "env", "printenv", key], env).strip()
    env["LEAN_PATH"] = os.pathsep.join([str(imports), env["LEAN_PATH"]])
    return env


def export(path: Path, module: str, roots: list[str], env: dict[str, str]) -> None:
    with path.open("wb") as handle:
        result = subprocess.run(["leanexport", module, "--", *roots], cwd=ROOT, env=env,
                                stdout=handle, stderr=subprocess.PIPE, timeout=300, check=True)
    if result.stderr or not path.stat().st_size:
        raise AssertionError(f"bad export for {module}: {result.stderr!r}")


def compile_module(module: str, source_root: Path, env: dict[str, str]) -> None:
    relative = Path(*module.split("."))
    target = (Path(env["LEAN_PATH"].split(os.pathsep, 1)[0]) / relative).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    # The source frontend records the filename in the contract. Keep the path
    # relative so another checkout exports the same trusted declarations.
    source = (source_root / relative).with_suffix(".lean").relative_to(ROOT) \
        if source_root == ROOT else (source_root / relative).with_suffix(".lean")
    TOOLS["command"](["lean", "-D", "Elab.async=false",
                      "--root", str(source_root), "-o", str(target), str(source)], env)


def inspect_role(declaration: str, scratch: Path, env: dict[str, str]) -> dict:
    """Read the original role proposition and axiom closure from fresh Lean output."""
    source = scratch / f"inspect-{declaration.rsplit('.', 1)[-1]}.lean"
    source.write_text(
        f"import {MODULE}\n"
        "set_option pp.all true\n"
        f"#check {declaration}\n"
        "set_option pp.all false\n"
        f"#print axioms {declaration}\n"
    )
    output = TOOLS["command"](["lean", "-D", "Elab.async=false", str(source)], env)
    return parse_role_inspection(declaration, output)


def parse_role_inspection(declaration: str, output: str) -> dict:
    """Fail closed on missing, duplicate, malformed, or unexpected Lean output."""
    marker = f"'{declaration}' depends on axioms: "
    lines = [(index, line) for index, line in enumerate(output.splitlines())
             if line.startswith(marker)]
    if len(lines) != 1:
        raise AssertionError(f"missing or duplicate axiom output for {declaration}")
    line_index, axiom_line = lines[0]
    match = re.fullmatch(re.escape(marker) + r"\[(.*?)\]", axiom_line)
    if match is None or line_index != len(output.splitlines()) - 1:
        raise AssertionError(f"malformed role inspection output for {declaration}")
    proposition = "\n".join(output.splitlines()[:line_index]).strip()
    normalized = " ".join(proposition.split())
    if not proposition.startswith(declaration) or " : " not in normalized:
        raise AssertionError(f"missing checked proposition for {declaration}")
    axioms = [item.strip() for item in match.group(1).split(",") if item.strip()]
    if not axioms or len(axioms) != len(set(axioms)) or not set(axioms).issubset(AXIOMS):
        raise AssertionError(f"unexpected role axiom closure for {declaration}: {axioms}")
    return {"proposition": proposition, "policyNormalizedProposition": normalized,
            "axioms": axioms}


def operation_role_records(scratch: Path, env: dict[str, str],
                           soundness_proof: str | None = None,
                           completeness_proof: str | None = None) -> list[dict]:
    records = []
    for role, declaration, proof in (
        ("operation-soundness", SOUND, soundness_proof or SOUND),
        ("operation-completeness", COMPLETE, completeness_proof or COMPLETE),
    ):
        checked = inspect_role(declaration, scratch, env)
        records.append({
            "schemaVersion": 1,
            "role": role,
            "obligationDeclaration": declaration,
            "policyDeclaration": POLICY,
            "proofDeclaration": proof,
            **checked,
        })
    return records


def role_binding_digest(records: list[dict], model_sha256: str, proof_export_sha256: str,
                        soundness_wrapper: str, completeness_wrapper: str) -> str:
    payload = {
        "roleRecords": records,
        "modelSha256": model_sha256,
        "proofExportSha256": proof_export_sha256,
        "soundnessWrapper": soundness_wrapper,
        "completenessWrapper": completeness_wrapper,
    }
    encoded = json.dumps(payload, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def fixtures(scratch: Path, env: dict[str, str]) -> None:
    # Add the original conclusion as an extra premise. The resulting identity
    # theorem is kernel-valid but weaker than the required soundness statement.
    (scratch / f"{FIXTURE}.lean").write_text(f"""import {MODULE}
import Lean
namespace {FIXTURE}
open Lean Elab Command in
run_cmd do
  for (name, root) in [(`{FIXTURE}.soundness, `{SOUND}), (`{FIXTURE}.completeness, `{COMPLETE})] do
    let some (.thmInfo info) := (← getEnv).find? root | throwError "missing theorem"
    unless info.levelParams.isEmpty do throwError "polymorphic role"
    liftCoreM <| addDecl (.thmDecl {{name, levelParams := [], type := info.type, value := mkConst root}})
  let some info := (← getEnv).find? `{SOUND} | throwError "missing soundness"
  let proposition := info.type
  liftCoreM <| addDecl (.thmDecl {{
    name := `{FIXTURE}.weakened, levelParams := [],
    type := mkForall .anonymous .default proposition proposition, value := mkLambda `assumed .default proposition (mkBVar 0)}})
  liftCoreM <| addDecl (.axiomDecl {{
    name := `{FIXTURE}.forbidden, levelParams := [],
    type := proposition, isUnsafe := false}})
  for (name, root) in [(`{FIXTURE}.intermediate, `{FIXTURE}.forbidden),
      (`{FIXTURE}.forged, `{FIXTURE}.intermediate)] do
    liftCoreM <| addDecl (.thmDecl {{name, levelParams := [], type := proposition, value := mkConst root}})
end {FIXTURE}
""")
    compile_module(FIXTURE, scratch, env)


def replay(model: Path, pin: str, output: Path, scratch: Path, env: dict[str, str],
           workers: int = 1) -> dict:
    fixtures(scratch, env)
    sound, complete = f"{FIXTURE}.soundness", f"{FIXTURE}.completeness"
    positive = output / "proofs.ndjson"
    export(positive, FIXTURE, [sound, complete], env)

    def audit(proofs: Path, first: str = sound, second: str = complete,
              digest: str = pin, error: str | None = None) -> dict:
        result = subprocess.run([
            sys.executable, "scripts/proofs/audit-generic-state-proof.py", "--bounded-scalars",
            "--model-export", str(model), "--trusted-model-sha256", digest,
            "--proof-export", str(proofs), "--soundness-proof", first,
            "--completeness-proof", second,
        ], cwd=ROOT, capture_output=True, text=True, timeout=360, check=False)
        report = json.loads(result.stdout)
        if error is not None:
            if result.returncode != 1 or report != {"status": "rejected", "error": error}:
                raise AssertionError(f"expected {error}, got {report}")
        else:
            expected = {
                "status": "generic-native-state-proofs-checked",
                "soundnessRole": SOUND, "completenessRole": COMPLETE,
                "soundnessProof": sound, "completenessProof": complete,
                "trustedModelSha256": pin, "proofExportSha256": TOOLS["digest"](positive),
                "externalModelPinChecked": True, "freshKernelReplay": True,
                "compiledContractVerified": False, "compilerBuildAuthenticated": False,
                "wholeCompilerVerified": False, "rawArtifactAuthenticated": False,
                "nativeImplementationVerified": False, "chainAcceptanceVerified": False,
            }
            if result.returncode or any(report.get(k) != v for k, v in expected.items()) or \
                    not set(report["axioms"]).issubset(AXIOMS):
                raise AssertionError(f"unexpected operation audit: {report}")
        return report

    reports = {"accepted": audit(positive)}
    accepted = reports["accepted"]
    role_records = operation_role_records(
        scratch, env, accepted["soundnessProof"], accepted["completenessProof"])
    if set(axiom for role in role_records for axiom in role["axioms"]) != set(accepted["axioms"]):
        raise AssertionError("role axiom closures differ from the audited aggregate")
    bad_pin = ("1" if pin.startswith("0") else "0") + pin[1:]
    reports["wrongPin"] = audit(positive, digest=bad_pin, error="model_pin_mismatch")
    invalid = scratch / "invalid.ndjson"
    export(invalid, FIXTURE, [sound], env)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        swapped = pool.submit(audit, positive, complete, sound, error="wrong_statement: soundness")
        missing = pool.submit(audit, invalid, error="missing_proof: completeness")
        reports["swapped"] = swapped.result()
        reports["missing"] = missing.result()

        # Both readers finished. Reuse the same scratch file for the final pair.
        weak, forged = f"{FIXTURE}.weakened", f"{FIXTURE}.forged"
        export(invalid, FIXTURE, [weak, forged, complete], env)
        weakened = pool.submit(audit, invalid, weak, error="wrong_statement: soundness")
        axiom = pool.submit(audit, invalid, forged, error=f"forbidden_axiom: {FIXTURE}.forbidden")
        reports["weakened"] = weakened.result()
        reports["forgedAxiom"] = axiom.result()
    role_binding = {
        "modelSha256": pin,
        "proofExportSha256": accepted["proofExportSha256"],
        "soundnessWrapper": sound,
        "completenessWrapper": complete,
    }
    role_binding["sha256"] = role_binding_digest(
        role_records, pin, accepted["proofExportSha256"], sound, complete)
    return {"status": "passed", "scope": "BoundedScalars.apply theorem roles only",
            "compiledContractVerified": False, "trustedModelSha256": pin,
            "roleRecords": role_records, "roleBinding": role_binding, "reports": reports}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--negative-workers", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export-model-only", action="store_true")
    mode.add_argument("--trusted-model-export", type=Path)
    parser.add_argument("--trusted-model-sha256")
    args = parser.parse_args()
    if (args.trusted_model_export is None) != (args.trusted_model_sha256 is None):
        parser.error("supply the reviewed model and its SHA-256 together")
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        parser.error("use an empty output directory")
    TOOLS["command"](["lake", "build", "Noctium.Frontend", "Noctium.Compiler",
                      "Noctium.Verification.ScalarNormalization",
                      "Noctium.Verification.SourceEffects", "Noctium.Verification.GenericStateExportAudit",
                      "Noctium.Verification.ArtifactCertificate",
                      "Noctium.Verification.BoundedScalarsImpact",
                      "Noctium.Verification.BoundedScalarsRelation"])
    with tempfile.TemporaryDirectory(prefix="bounded-operation-", dir=output) as directory:
        scratch = Path(directory)
        env = producer_env(scratch / "imports")
        for module in ("examples.BoundedScalars", "proofs.BoundedScalarsVerification",
                       "proofs.BoundedScalarsIdentity", MODULE):
            compile_module(module, ROOT, env)
        if args.export_model_only:
            model = output / "baseline-model.ndjson"
            export(model, MODULE, [SOUND, COMPLETE, *AXIOMS], env)
            report = {"status": "exported-for-review", "modelSha256": TOOLS["digest"](model),
                      "soundnessRole": SOUND, "completenessRole": COMPLETE,
                      "roleRecords": operation_role_records(scratch, env)}
        else:
            report = replay(args.trusted_model_export.absolute(), args.trusted_model_sha256,
                            output, scratch, env, args.negative_workers)
            (output / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
