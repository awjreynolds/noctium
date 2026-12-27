#!/usr/bin/env python3
"""Fresh actual-source proof exports, exact-policy auditing and stale-source negatives."""
from __future__ import annotations
import argparse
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
NS = "Noctium.PrivateClaimVerification"
MODULE = "proofs.PrivateClaimVerification"
OPERATION = "PrivateClaim.claim"
SELECTED = {"operation": OPERATION, "contract": "PrivateClaim", "entrypoint": "claim", "circuit": "claimRelation",
            "policy": f"{NS}.policy", "functionalProof": f"{NS}.functional", "privacyProof": f"{NS}.privacy"}
CURRENT_TARGET = runpy.run_path(str(ROOT / "scripts/midnight_targets.py"))["CURRENT"]
TARGET = ROOT / CURRENT_TARGET.profile_path
TARGET_PROFILE_SHA256 = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
MODEL_PIN = ROOT / "proofs/PrivateClaimVerification.model.sha256"
MODEL_ROOTS = ["Noctium.Verification.FunctionalObligation", "Noctium.Verification.PrivacyObligation",
               f"{NS}.policy"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
OPERATION_ROOTS = ["Noctium.Contract.name", "Noctium.Entrypoint.name"]
SOURCE_COVERAGE_PREFIX = "NOCTIUM_SOURCE_PROOF_COVERAGE "
FUNCTIONAL_OBLIGATION = "Noctium.Verification.FunctionalObligation"
PRIVACY_OBLIGATION = "Noctium.Verification.PrivacyObligation"
COVERAGE_BINDING = {
    "entrypointIndex": "policy.subject.entrypoint.val",
    "policyContract": "kernel-definitional-equality",
    "rolePairing": "kernel-definitional-equality-of-full-AuditPolicy",
}
ARTIFACT_CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-source-operation-artifacts.py"))
STRICT_JSON = ARTIFACT_CHECKER["strict_json"]
PROFILE_V1 = runpy.run_path(str(ROOT / "scripts/proofs/proof-profile-v1.py"))


def nonblank_name(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip())


def selected_ledger_entry(operation: dict, manifest: dict) -> dict:
    """Foundation profiles admit one ledger entry and no other operations."""
    if not isinstance(manifest, dict):
        raise ValueError("invalid_compiler_contract_metadata")
    name = operation["operation"]
    inventory = ARTIFACT_CHECKER["named_inventory"]
    contracts = inventory(manifest.get("contracts"), "name", "contract")
    if set(contracts) != {operation["contract"]}:
        raise ValueError(f"contract_registry_mismatch:{sorted(contracts)}")
    contract = contracts[operation["contract"]]
    if contract.get("constructor") != ARTIFACT_CHECKER["FOUNDATION_CONSTRUCTORS"][name]:
        raise ValueError("unenrolled_constructor")
    if any(manifest.get(key, []) != [] for key in ("circuits", "hostWitnessPlans", "hostControlPlans")):
        raise ValueError("unenrolled_operation_inventory")
    entries = inventory(contract.get("entrypoints"), "name", "entrypoint")
    if set(entries) != {operation["entrypoint"]}:
        raise ValueError(f"entrypoint_registry_mismatch:{sorted(entries)}")
    entry = entries[operation["entrypoint"]]
    if entry.get("circuit") != operation["circuit"]:
        raise ValueError("selected_circuit_identity_mismatch")
    files = inventory(manifest.get("artifacts"), "file", "artifact")
    if (set(files) != {name + ".zkir", name + ".impact.json"}
            or any(item.get("role") != "ledger" for item in files.values())):
        raise ValueError(f"ledger_inventory_mismatch:{sorted(files)}")
    return entry


def expected_source_operations(metadata: dict) -> list[tuple[str, int, str]]:
    if not isinstance(metadata, dict) or not isinstance(metadata.get("contracts"), list):
        raise ValueError("invalid_compiler_contract_metadata")
    operations = []
    contracts = set()
    for contract in metadata["contracts"]:
        if not isinstance(contract, dict) or not nonblank_name(contract.get("name")):
            raise ValueError("invalid_compiler_contract_metadata")
        contract_name = contract["name"]
        if contract_name in contracts:
            raise ValueError(f"duplicate_compiler_contract: {contract_name}")
        contracts.add(contract_name)
        entrypoints = contract.get("entrypoints")
        # An empty contract would disappear when flattening this inventory.
        if not isinstance(entrypoints, list) or not entrypoints:
            raise ValueError(f"invalid_compiler_entrypoints: {contract_name}")
        names = set()
        for index, entrypoint in enumerate(entrypoints):
            if not isinstance(entrypoint, dict) or not nonblank_name(entrypoint.get("name")):
                raise ValueError(f"invalid_compiler_entrypoint: {contract_name}")
            name = entrypoint["name"]
            if name in names:
                raise ValueError(f"duplicate_compiler_entrypoint: {contract_name}.{name}")
            names.add(name)
            operations.append((contract_name, index, name))
    if not operations:
        raise ValueError("compiler_metadata_has_no_entrypoints")
    return operations


def validate_source_coverage(operations: list[tuple[str, int, str]], reports: list[dict]) -> list[str]:
    if not operations or not isinstance(reports, list):
        raise ValueError("invalid_source_proof_coverage_report")
    expected: dict[str, list[tuple[int, str]]] = {}
    for contract, index, entrypoint in operations:
        if (not nonblank_name(contract) or not nonblank_name(entrypoint)
                or type(index) is not int or index < 0):
            raise ValueError("invalid_source_operation_identity")
        expected.setdefault(contract, []).append((index, entrypoint))
    report_by_contract = {}
    for report in reports:
        if not isinstance(report, dict) or not nonblank_name(report.get("contract")):
            raise ValueError("invalid_source_proof_coverage_report")
        contract = report["contract"]
        if contract in report_by_contract:
            raise ValueError(f"duplicate_source_proof_coverage_report: {contract}")
        report_by_contract[contract] = report
    if set(report_by_contract) != set(expected):
        missing = sorted(set(expected) - set(report_by_contract))
        extra = sorted(set(report_by_contract) - set(expected))
        raise ValueError(f"source_proof_coverage_contract_mismatch: missing={missing}, extra={extra}")

    for contract, entries in expected.items():
        report = report_by_contract[contract]
        if (set(report) != {"schemaVersion", "kind", "contract", "status", "entrypoints", "invalidRegistrations",
                            "binding", "sourceProofsRechecked", "nativeVerification", "deployedVerification"}
                or type(report["schemaVersion"]) is not int or report["schemaVersion"] != 1
                or report["kind"] != "source-proof-coverage" or report["status"] != "covered"
                or report["sourceProofsRechecked"] is not True or report["invalidRegistrations"] != []
                or report["binding"] != COVERAGE_BINDING or report["nativeVerification"] is not False
                or report["deployedVerification"] is not False):
            raise ValueError(f"invalid_source_proof_coverage_report: {contract}")
        rows = report.get("entrypoints")
        if not isinstance(rows, list):
            raise ValueError(f"invalid_source_proof_coverage_rows: {contract}")
        row_names = []
        rows_by_name = {}
        for row in rows:
            if not isinstance(row, dict) or not nonblank_name(row.get("entrypoint")):
                raise ValueError(f"invalid_source_proof_coverage_row: {contract}")
            name = row["entrypoint"]
            if name in rows_by_name:
                raise ValueError(f"duplicate_source_proof_entrypoint: {contract}.{name}")
            row_names.append(name)
            rows_by_name[name] = row
        expected_names = [name for _, name in entries]
        missing = sorted(set(expected_names) - set(row_names))
        extra = sorted(set(row_names) - set(expected_names))
        if missing or extra:
            raise ValueError(f"source_proof_coverage_scope_mismatch: {contract}: missing={missing}, extra={extra}")
        # Definitionally equal contract aliases can share proof declarations.
        proofs: set[str] = set()
        for index, name in entries:
            row = rows_by_name[name]
            if type(row.get("index")) is not int or row["index"] != index:
                raise ValueError(f"source_proof_coverage_index_mismatch: {contract}.{name}")
            if (set(row) != {"index", "entrypoint", "status", "roles", "policyPairing", "compatiblePolicyPairs",
                             "mismatchedPolicyPairs", "missingRoles", "ambiguousRoles"}
                    or row["status"] != "covered" or row["policyPairing"] != "matched"
                    or row["mismatchedPolicyPairs"] != [] or row["missingRoles"] != [] or row["ambiguousRoles"] != []):
                raise ValueError(f"source_proof_coverage_incomplete: {contract}.{name}")
            validate_entrypoint_roles(row, f"{contract}.{name}", proofs)
    return [f"{contract}.{entrypoint}" for contract, _, entrypoint in operations]


def validate_entrypoint_roles(row: dict, operation: str, proofs: set[str]) -> None:
    roles = row["roles"]
    if not isinstance(roles, list) or any(not isinstance(role, dict) for role in roles):
        raise ValueError(f"invalid_source_proof_coverage_roles: {operation}")
    names = [role.get("role") for role in roles]
    for name in ("functional", "privacy"):
        if name not in names:
            raise ValueError(f"missing_source_proof_role: {operation}.{name}")
        if names.count(name) > 1:
            raise ValueError(f"duplicate_source_proof_role: {operation}.{name}")
    if len(names) != 2:
        raise ValueError(f"unexpected_source_proof_role: {operation}")
    if names != ["functional", "privacy"]:
        raise ValueError(f"source_proof_role_order_mismatch: {operation}")
    pair = {}
    for role in roles:
        name = role["role"]
        registrations = role.get("registrations")
        if (set(role) != {"role", "status", "duplicateRegistrationCount", "registrations"}
                or role["status"] != "covered" or type(role["duplicateRegistrationCount"]) is not int
                or role["duplicateRegistrationCount"] != 0
                or not isinstance(registrations, list) or len(registrations) != 1):
            raise ValueError(f"source_proof_role_not_unique_and_covered: {operation}.{name}")
        registration = registrations[0]
        if (not isinstance(registration, dict) or set(registration) != {"policy", "proof"}
                or any(not nonblank_name(value) for value in registration.values())):
            raise ValueError(f"invalid_source_registration: {operation}.{name}")
        if registration["proof"] in proofs:
            raise ValueError(f"reused_source_proof: {operation}.{name}")
        proofs.add(registration["proof"])
        pair[name + "Policy"] = registration["policy"]
    # Lean compares the full policies by definitional equality. Their declaration
    # names need not coincide, but both must appear in the reported pair.
    if row["compatiblePolicyPairs"] != [pair]:
        raise ValueError(f"source_policy_pair_mismatch: {operation}")


def coverage_rows(output: str) -> list[dict]:
    return [STRICT_JSON(line[len(SOURCE_COVERAGE_PREFIX):].encode(), "coverage")
            for line in output.splitlines() if line.startswith(SOURCE_COVERAGE_PREFIX)]


def validate_selected_registration(operation: dict, operations: list[tuple[str, int, str]],
                                   reports: list[dict]) -> list[str]:
    """Bind a single-entry profile to its reviewed declarations before rendering."""
    selected = validate_source_coverage(operations, reports)
    if (operations != [(operation["contract"], 0, operation["entrypoint"])]
            or selected != [operation["operation"]]):
        raise ValueError("selected_operation_mismatch")
    for role in reports[0]["entrypoints"][0]["roles"]:
        name = role["role"]
        if role["registrations"] != [{"policy": operation["policy"], "proof": operation[name + "Proof"]}]:
            raise ValueError(f"{name}_source_registration_mismatch")
    return selected


def run(args: list[str], env: dict[str, str] | None = None, stdin: str | None = None) -> str:
    result = subprocess.run(args, cwd=ROOT, env=env, input=stdin, capture_output=True, text=True, timeout=240)
    if result.returncode:
        raise AssertionError(f"command failed: {args}\n{result.stdout}\n{result.stderr}")
    return result.stdout


def direct_axioms(report: str, proof: str) -> list[str]:
    match = re.search(rf"^{re.escape(repr(proof))} depends on axioms: \[(.*?)\]$",
                      report, re.MULTILINE)
    if match is None:
        raise AssertionError(f"missing fresh Lean axiom output for {proof}")
    return [item.strip() for item in match.group(1).split(",") if item.strip()]


def normalized_statement(role: str, policy: str) -> str:
    """Presentation check only. Kernel replay checks the declaration and type."""
    subject = f"{policy}.subject"
    if role == "functional":
        return f"Noctium.Verification.Correctness {subject}"
    left, right = f"({subject}.execute left)", f"({subject}.execute right)"
    return (f"∀ (left right : Noctium.Verification.Invocation), "
            f"{subject}.admissible left → {subject}.admissible right → "
            f"{subject}.publicEquivalent left right → {policy}.privacy.releases.agrees left right → "
            f"{policy}.privacy.scope.covers {left} {right} → "
            f"@Eq Noctium.Verification.Outcome {left} {right}")


def validate_role_records(result: dict, report: str, roles: list[tuple[str, str, str]]) -> None:
    records = result.get("roleRecords")
    if not isinstance(records, list) or len(records) != len(roles):
        raise AssertionError(f"wrong source proof role record count: {result}")
    aggregate = set()
    for record, (role, obligation, proof) in zip(records, roles, strict=True):
        if (not isinstance(record, dict) or type(record.get("schemaVersion")) is not int
                or record["schemaVersion"] != 1 or record.get("role") != role
                or record.get("obligationDeclaration") != obligation
                or record.get("policyDeclaration") != f"{NS}.policy"
                or record.get("proofDeclaration") != proof
                or record.get("proposition") != f"{obligation} {NS}.policy"
                or not isinstance(record.get("policyNormalizedProposition"), str)
                or " ".join(record["policyNormalizedProposition"].split()) != normalized_statement(role, f"{NS}.policy")):
            raise AssertionError(f"invalid {role} role record: {record}")
        actual = record.get("axioms")
        expected = direct_axioms(report, proof)
        if actual != expected or len(actual) != len(set(actual)):
            raise AssertionError(
                f"{role} axiom record differs from fresh Lean closure: actual={actual}, expected={expected}")
        aggregate.update(actual)
    reported_aggregate = result.get("axioms")
    if (not isinstance(reported_aggregate, list)
            or len(reported_aggregate) != len(set(reported_aggregate))
            or set(reported_aggregate) != aggregate):
        raise AssertionError("aggregate axiom identity changed from role records")


def build_proof_profile(source_report: dict, lean_report: str, target_profile_sha256: str,
                        operation_artifacts: dict) -> dict:
    role_records = source_report["roleRecords"]
    expected_roles = []
    for role, obligation, proof in [
        ("functional", FUNCTIONAL_OBLIGATION, f"{NS}.functional"),
        ("privacy", PRIVACY_OBLIGATION, f"{NS}.privacy"),
    ]:
        expected_roles.append({
            "schemaVersion": 1, "role": role, "obligationDeclaration": obligation,
            "policyDeclaration": f"{NS}.policy", "proofDeclaration": proof,
            "proposition": f"{obligation} {NS}.policy",
            "axioms": direct_axioms(lean_report, proof),
        })
    proof_names = [role["proofDeclaration"] for role in role_records]
    artifacts = {item["file"]: item["sha256"] for item in [
        operation_artifacts["manifest"], *operation_artifacts["artifacts"]]}
    source_files = {
        path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        for path in ("examples/PrivateClaim.lean", "proofs/PrivateClaim.lean",
                     "proofs/PrivateClaimVerification.lean")
    }
    specification = source_report["specification"]
    observation = {key: specification[key] for key in (
        "privacyDomain", "privacyScope", "publicEquivalence", "publicObserver", "releasePolicy")}
    assumptions = PROFILE_V1["kernel_axiom_assumptions"](role_records)
    assumptions.extend([
        {"kind": "reviewed-source-model", "identity": source_report["trustedModelSha256"],
         "status": "pinned", "description": "The source policy and both obligations are bound to the checked model digest.",
         "usedBy": proof_names},
        {"kind": "application-policy-review", "identity": source_report["policy"],
         "status": "not-verified", "description": "The replay checks proof identity, not independent review of the business policy.",
         "usedBy": proof_names},
        {"kind": "source-privacy-observer", "identity": observation["privacyScope"],
         "status": "scoped", "description": (
             f"{observation['publicObserver']}; {observation['publicEquivalence']}; "
             f"{observation['privacyDomain']}; release policy {observation['releasePolicy']}"),
         "usedBy": [f"{NS}.privacy"]},
    ])
    operation = source_report["operation"]
    return PROFILE_V1["build"](
        operation=operation,
        profile={"name": source_report["targetProfile"]["name"], "sha256": target_profile_sha256},
        role_records=role_records,
        expected_roles=expected_roles,
        provenance={
            "sourceSha256": source_files,
            "modelSha256": source_report["trustedModelSha256"],
            "proofExportSha256": source_report["proofExportSha256"],
            "artifactSha256": artifacts,
            "relatedEvidenceSha256": {},
        },
        assumptions=assumptions,
        gates=[
            {"name": "source-functional", "status": "checked",
             "evidence": f"Fresh kernel replay checked `{NS}.functional` against the pinned source model.",
             "repairAction": None},
            {"name": "source-privacy", "status": "checked",
             "evidence": f"Fresh kernel replay checked `{NS}.privacy` for successful source executions in the declared observer scope.",
             "repairAction": None},
            {"name": "artifact-identity", "status": "checked",
             "evidence": "Fresh compiler output was associated with the PrivateClaim.claim entrypoint and pinned target.",
             "repairAction": None},
            {"name": "native-semantics", "status": "missing",
             "evidence": "No native execution preservation result binds the source propositions to ZKIR and Impact behavior.",
             "repairAction": "Prove soundness and completeness for PrivateClaim.claim over the pinned ZKIR and Impact plan."},
            {"name": "host-abi", "status": "missing",
             "evidence": "Rust parsing, canonical encodings, witness layout, and host state are outside this source audit.",
             "repairAction": "Verify the Rust host ABI, witness layout, canonical inputs, and state mapping for PrivateClaim.claim."},
            {"name": "finalized-ledger", "status": "missing",
             "evidence": "No authenticated deployed identity or finalized receipt is bound to these operation bytes.",
             "repairAction": "Bind the PrivateClaim.claim bundle to authenticated keys, deployment identity, network, and finalized receipt."},
            {"name": "whole-compiler", "status": "missing",
             "evidence": "Source replay and operation artifact association do not verify the whole compiler or compiler build.",
             "repairAction": "Prove source-to-artifact preservation for the compiler build that emits PrivateClaim.claim."},
            {"name": "independent-policy-review", "status": "missing",
             "evidence": "The report does not establish independent review of the PrivateClaim business policy or privacy observer.",
             "repairAction": "Record independent review of the PrivateClaim policy, admitted assumptions, and public observer."},
        ])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--report", action="store_true", help="print the checked source report as JSON")
    parser.add_argument("--check-negatives", action="store_true",
                        help="also reject a weakened proposition and a forbidden axiom against the pinned --report model")
    parser.add_argument("--proof-export", type=Path, help="candidate data export for --report")
    parser.add_argument("--trusted-model-export", type=Path)
    parser.add_argument("--trusted-model-sha256")
    parser.add_argument("--proof-profile-output-dir", type=Path,
                        help="write shared proof-profile-v1 JSON and Markdown after the fresh --report replay")
    args = parser.parse_args()
    if bool(args.trusted_model_export) != bool(args.trusted_model_sha256):
        parser.error("external model export and SHA256 must be supplied together")
    if args.report and args.trusted_model_export:
        parser.error("--report uses the checked-in fixture model pin")
    if args.proof_export and not args.report:
        parser.error("--proof-export requires --report")
    if args.check_negatives and not args.report:
        parser.error("--check-negatives requires --report")
    if args.proof_profile_output_dir and not args.report:
        parser.error("--proof-profile-output-dir requires --report")
    profile_output = args.proof_profile_output_dir.resolve() if args.proof_profile_output_dir else None
    if profile_output is not None:
        if profile_output.exists() and any(profile_output.iterdir()):
            parser.error("use an empty proof profile output directory")
    dependencies = ["Noctium", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend",
                    "Noctium.Verification.ExportAudit"]
    if args.check_negatives:
        dependencies.append("Noctium.Verification.GenericStateExportAudit")
    run(["lake", "build", *dependencies])
    with tempfile.TemporaryDirectory(prefix="noctium-private-claim-audit-") as directory:
        scratch = Path(directory)
        default_output = scratch / "evidence" if args.report else ROOT / ".noctium/audits/private-claim-source"
        output = (args.output_dir or default_output).resolve()
        output.mkdir(parents=True, exist_ok=True)
        imports = scratch / "imports"
        for subdir in ["examples", "proofs"]:
            (imports / subdir).mkdir(parents=True)
        environment = os.environ.copy()
        environment.pop("LEAN_PATH", None)
        lake_import_path = run(["lake", "env", "printenv", "LEAN_PATH"], environment).strip()
        # Lake puts its own cache before inherited LEAN_PATH. Apply the fresh
        # audit path after entering Lake's environment so it takes precedence.
        audit_import_path = os.pathsep.join((str(imports), lake_import_path))
        audit_tool = ["lake", "env", "env", f"LEAN_PATH={audit_import_path}"]

        def build(path: str, source: str | None = None) -> str:
            command = [*audit_tool, "lean", "-D", "Elab.async=false", "-o",
                       str(imports / Path(path).with_suffix(".olean"))]
            if source is not None and not (ROOT / path).exists():
                candidate = scratch / "source" / path
                candidate.parent.mkdir(parents=True, exist_ok=True)
                candidate.write_text(source)
                command += ["--root", str(scratch / "source"), str(candidate)]
                return run(command, environment)
            command += (["--stdin", path] if source is not None else [path])
            return run(command, environment, source)

        def export(filename: str, roots: list[str], module: str = MODULE) -> Path:
            contents = run([*audit_tool, "leanexport", module, "--", *roots], environment)
            destination = output / filename
            destination.write_text(contents)
            return destination

        build("examples/PrivateClaim.lean")
        build("proofs/PrivateClaim.lean")
        report = build("proofs/PrivateClaimVerification.lean")
        # Use the fresh imports for both the actual call and the disabled-policy mutant.
        run([*audit_tool, "lean", "-D", "Elab.async=false", "-D", "warningAsError=true",
             "tests/PrivateClaimReachability.lean"], environment)
        (output / "direct-axioms.txt").write_text(report)
        assert report.count("depends on axioms: [propext, Classical.choice, Quot.sound]") == 2, report
        selected_operations = []
        source_coverage = []
        if args.report:
            compiler_output = scratch / "compiler-artifacts"
            run(["lake", "env", "lean", "--run", "NoctiumMain.lean", "compile",
                 "examples/PrivateClaim.lean",
                 "--target", str(TARGET), "--emit", "ledger", "--output", str(compiler_output)])
            profile_bytes = TARGET.read_bytes()
            profile_sha256 = hashlib.sha256(profile_bytes).hexdigest()
            if profile_sha256 != TARGET_PROFILE_SHA256:
                parser.exit(1, f"{OPERATION}: target profile pin mismatch\n")
            metadata = STRICT_JSON((compiler_output / "noctium.json").read_bytes(), "noctium.json")
            selected_ledger_entry(SELECTED, metadata)
            operations = expected_source_operations(metadata)
            contract_names = list(dict.fromkeys(contract for contract, _, _ in operations))
            coverage_source = ("import proofs.PrivateClaimVerification\n"
                               "import Noctium.Verification\n"
                               "open Noctium Noctium.Verification\n" +
                               "".join(f"#noctium_source_proof_coverage {contract}\n"
                                       for contract in contract_names))
            coverage_output = build("proofs/PrivateClaimSourceCoverageReport.lean", coverage_source)
            try:
                source_coverage = coverage_rows(coverage_output)
                selected_operations = validate_selected_registration(SELECTED, operations, source_coverage)
            except ValueError as error:
                parser.exit(1, f"{OPERATION}: {error}\n")
            contract, entrypoint = OPERATION.split(".", 1)
            association = json.loads(run([
                "python3", "scripts/proofs/check-source-operation-artifacts.py",
                "--artifacts", str(compiler_output), "--profile", str(TARGET),
                "--profile-sha256", TARGET_PROFILE_SHA256,
                "--contract", contract, "--entrypoint", entrypoint,
            ]))
            if (association.get("status") != "operation-artifacts-associated"
                    or association.get("operation", {}).get("contract") != contract
                    or association.get("operation", {}).get("entrypoint") != entrypoint):
                parser.exit(1, f"{OPERATION}: operation artifact association mismatch\n")
        if not args.report or args.check_negatives:
            negative = '''import proofs.PrivateClaimVerification
open Noctium Noctium.Verification Noctium.PrivateClaimVerification
namespace PrivateClaimAuditNegative
def wrongPolicy : AuditPolicy :=
  {policy with subject := {subject with specification := {specification with postcondition := fun _ _ _ _ _ => True}}}
theorem weakened : True := True.intro
axiom forbiddenFunctional : FunctionalObligation policy
end PrivateClaimAuditNegative
'''
            build("proofs/PrivateClaimAuditNegative.lean", negative)
        # The report model always comes from the reviewed module, even when
        # separate negative proof exports are checked against the same pin.
        if not args.report:
            roots = [*MODEL_ROOTS, "PrivateClaimAuditNegative.wrongPolicy", *AXIOMS]
            baseline = export("baseline-model.ndjson", roots, "proofs.PrivateClaimAuditNegative")
        else:
            baseline = export("baseline-model.ndjson", [*MODEL_ROOTS, *OPERATION_ROOTS, *AXIOMS])
        proof = (args.proof_export.resolve() if args.proof_export
                 else export("proofs.ndjson", [f"{NS}.functional", f"{NS}.privacy"]))
        # Retain reviewed input bytes before the external driver reads them. A local
        # regression baseline is not an independent review of the business specification.
        model = output / "trusted-model.ndjson"
        model.write_bytes(args.trusted_model_export.read_bytes() if args.trusted_model_export else baseline.read_bytes())
        pin = args.trusted_model_sha256
        if pin is None:
            pin = MODEL_PIN.read_text().strip() if args.report else hashlib.sha256(model.read_bytes()).hexdigest()
        if args.report and hashlib.sha256(model.read_bytes()).hexdigest() != pin:
            runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"]("PrivateClaim model", pin, hashlib.sha256(model.read_bytes()).hexdigest(),
                after=model.read_bytes(), sources=("proofs/PrivateClaim.lean", "proofs/PrivateClaimVerification.lean", "examples/PrivateClaim.lean"))
        (output / "trusted-model.sha256").write_text(pin + "\n")

        def audit(candidate: Path, expected_error: str | None = None,
                  policy: str = f"{NS}.policy", functional_proof: str = f"{NS}.functional",
                  privacy_proof: str | None = f"{NS}.privacy") -> dict:
            command = ["python3", "scripts/proofs/audit-source-proof.py", "--model-export", str(model),
                       "--proof-export", str(candidate), "--trusted-model-sha256", pin,
                       "--policy", policy, "--functional-proof", functional_proof]
            if privacy_proof is not None:
                command.extend(["--privacy-proof", privacy_proof])
            checked = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=240)
            result = json.loads(checked.stdout)
            if args.report and checked.returncode != 0 and not expected_error:
                parser.exit(1, f"{OPERATION}: {result['error']}\n")
            if expected_error:
                if (checked.returncode != 1 or result.get("status") != "rejected"
                        or not result.get("error", "").startswith(expected_error)):
                    parser.exit(1, f"{OPERATION}: expected rejection {expected_error!r}, got {result}\n")
                if args.check_negatives:
                    print(f"{OPERATION}: rejected {functional_proof} ({result['error']})", file=sys.stderr)
            else:
                assert checked.returncode == 0, result
                assert result["compiledContractVerified"] is False, result
                assert result["sourceFunctionalChecked"] is True, result
                assert result["sourcePrivacyChecked"] is (privacy_proof is not None), result
                assert set(result["axioms"]) <= set(AXIOMS), result
            return result

        accepted = audit(proof)
        validate_role_records(accepted, report, [
            ("functional", FUNCTIONAL_OBLIGATION, f"{NS}.functional"),
            ("privacy", PRIVACY_OBLIGATION, f"{NS}.privacy"),
        ])
        (output / "audit.json").write_text(json.dumps(accepted, indent=2, sort_keys=True) + "\n")
        functional_only = export("functional-only-proofs.ndjson", [f"{NS}.functional"])
        single_role = audit(functional_only, privacy_proof=None)
        validate_role_records(single_role, report, [
            ("functional", FUNCTIONAL_OBLIGATION, f"{NS}.functional"),
        ])
        if args.check_negatives:
            weak = export("weakened.ndjson", ["PrivateClaimAuditNegative.weakened"],
                          "proofs.PrivateClaimAuditNegative")
            weakened = audit(weak, "wrong_obligation: functional",
                             functional_proof="PrivateClaimAuditNegative.weakened", privacy_proof=None)
            run(["lake", "env", "lean", "--run", "scripts/proofs/CheckPrivateClaimWeakened.lean",
                 str(model), str(weak)], environment)
            print(f"{OPERATION}: kernel confirmed the weakened proposition differs", file=sys.stderr)
            (output / "weakened-rejection.json").write_text(json.dumps(weakened, indent=2) + "\n")
        if args.check_negatives or (not args.report and not args.trusted_model_export):
            forged = export("forbidden-axiom.ndjson",
                            ["PrivateClaimAuditNegative.forbiddenFunctional"],
                            "proofs.PrivateClaimAuditNegative")
            forbidden = audit(forged, "forbidden_axiom: PrivateClaimAuditNegative.forbiddenFunctional",
                              functional_proof="PrivateClaimAuditNegative.forbiddenFunctional",
                              privacy_proof=None)
            (output / "forbidden-axiom-rejection.json").write_text(
                json.dumps(forbidden, indent=2) + "\n")
        if args.report:
            if (accepted.get("operation") != OPERATION
                    or accepted.get("operation") not in selected_operations
                    or accepted.get("sourceFunctionalChecked") is not True
                    or accepted.get("sourcePrivacyChecked") is not True):
                parser.exit(1, f"{OPERATION}: unexpected checked subject or proof roles\n")
            accepted["selectedOperations"] = selected_operations
            accepted["sourceProofCoverage"] = source_coverage
            specification = accepted["specification"]
            for key in ("initial", "invariant", "precondition", "enabled", "postcondition", "releaseDefinition"):
                del specification[key]
            profile = json.loads(profile_bytes)
            accepted.update(schemaVersion=1, targetProfile={
                "name": profile["name"], "ledger": profile["ledger"], "zkir": profile["zkir"],
                "sha256": profile_sha256,
            })
            accepted["operationArtifacts"] = association
            accepted["constructorCoveredByTheorem"] = False
            if profile_output is not None:
                shared = build_proof_profile(accepted, report, profile_sha256, association)
                profile_output.mkdir(parents=True, exist_ok=True)
                if any(profile_output.iterdir()):
                    parser.error("use an empty proof profile output directory")
                (profile_output / "proof-profile.json").write_text(PROFILE_V1["render_json"](shared))
                (profile_output / "proof-profile.md").write_text(PROFILE_V1["render_markdown"](shared))
            print(json.dumps(accepted, indent=2, sort_keys=True))
            return 0
        run([*audit_tool, "leanchecker", "--from-export", str(proof)], environment)
        if not args.trusted_model_export:
            wrong_policy = audit(proof, "wrong_obligation", "PrivateClaimAuditNegative.wrongPolicy")
            (output / "wrong-policy-rejection.json").write_text(json.dumps(wrong_policy, indent=2) + "\n")
        # Deliberately stale proof objects plus a freshly compiled changed actual
        # source relation. Exact retained-model identity must reject before replay.
        source = (ROOT / "examples/PrivateClaim.lean").read_text()
        guard = '    assert eq(storedRoot, root), "claim root changed"\n'
        assert source.count(guard) == 1
        build("examples/PrivateClaim.lean", source.replace(guard, ""))
        changed = export("changed-source-stale-proofs.ndjson", [f"{NS}.functional", f"{NS}.privacy"])
        rejected = audit(changed, "model_declaration_mismatch: PrivateClaim")
        (output / "changed-source-rejection.json").write_text(json.dumps(rejected, indent=2) + "\n")
        summary = {"status": "passed", "scope": "actual PrivateClaim source functional and successful-only privacy obligations",
                   "modelSha256": pin, "externalModelSupplied": bool(args.trusted_model_export),
                   "specificationReviewVerified": False, "compiledContractVerified": False,
                   "retainedArtifacts": str(output), "axioms": accepted["axioms"]}
        (output / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
        print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
