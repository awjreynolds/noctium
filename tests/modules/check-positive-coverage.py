"""Compare partial and complete source-only inventories against the generated fixture."""
import copy
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
MODULE = runpy.run_path(str(HERE / "check-operation-coverage.py"))
AUDIT = runpy.run_path(str(HERE.parents[1] / "scripts/proofs/check-private-claim-audit.py"))
require, strict_json = MODULE["require"], MODULE["ART"]["strict_json"]
PREFIX = MODULE["PREFIX"].encode()
MODEL = "ModuleLedgerFixture.concrete"
SCOPED = "ModuleLedgerQuote.ScopedLedger"
STEMS = {"againRead": "reader", "againUpdate": "again", "differentUpdate": "bounded", "firstUpdate": "first"}


def reports(log):
    return [strict_json(line[len(PREFIX):], "coverage")
            for line in log.read_bytes().splitlines() if line.startswith(PREFIX)]


def expected(generated, *, reader):
    # Keep the exact order, binding rules, and scope of the unregistered fixture.
    model = copy.deepcopy(generated)
    if reader:
        model["status"] = "covered"
    for row in model["entrypoints"]:
        if not reader and row["entrypoint"] == "againRead":
            continue
        stem = f"ModuleLedgerFixture.{STEMS[row['entrypoint']]}"
        policy = stem + "Policy"
        row.update(status="covered", missingRoles=[], policyPairing="matched",
                   compatiblePolicyPairs=[{"functionalPolicy": policy, "privacyPolicy": policy}])
        for role in row["roles"]:
            proof = stem + role["role"].capitalize()
            role.update(status="covered", registrations=[{"policy": policy, "proof": proof}])
    return model


def check_inventory(report, required):
    # Exact JSON also rejects booleans substituted for numeric indices.
    require(json.dumps(report, sort_keys=True) == json.dumps(required, sort_keys=True),
            "incorrect module policy, proof, role, or source scope")


def reject_mutations(full, required):
    for mutate in (
        lambda report: report["entrypoints"][3]["roles"][1]["registrations"][0].update(
            proof="ModuleLedgerFixture.againPrivacy"),
        lambda report: report["entrypoints"][0].update(index=False),
        lambda report: report["entrypoints"][2]["roles"][0]["registrations"][0].update(
            policy="ModuleLedgerFixture.againPolicy"),
        lambda report: report.update(nativeVerification=True),
    ):
        changed = copy.deepcopy(full)
        mutate(changed)
        try:
            check_inventory(changed, required)
        except ValueError:
            continue
        raise AssertionError("accepted crossed proof, index, policy, or elevated native claim")


def check(directory, original, updates, complete, comparison):
    inventory = MODULE["review"](directory, original)
    generated, = reports(original)
    manifest = strict_json((directory / "noctium.json").read_bytes(), "manifest")
    for field in ("parameters", "initializers", None):
        changed = copy.deepcopy(manifest)
        contract, = changed["contracts"]
        if field is None:
            del contract["constructor"]
        else:
            contract["constructor"][field].append({"name": "extra"})
        try:
            MODULE["check_rows"](changed, generated)
        except ValueError as error:
            require(str(error) == "unexpected contract or operation kind", "unexpected constructor refusal")
        else:
            raise AssertionError("accepted a changed module constructor")
    partial, = reports(updates)
    full, = reports(complete)
    model, scoped = reports(comparison)
    require(generated["binding"] == {
        "entrypointIndex": "policy.subject.entrypoint.val",
        "policyContract": "kernel-definitional-equality",
        "rolePairing": "kernel-definitional-equality-of-full-AuditPolicy",
    }, "wrong source binding")
    check_inventory(partial, expected(generated, reader=False))
    check_inventory(scoped, {**generated, "contract": SCOPED})

    validate = AUDIT["validate_source_coverage"]
    generated_ops = [(generated["contract"], row["index"], row["entrypoint"]) for row in generated["entrypoints"]]
    scoped_ops = [(SCOPED, idx, name) for _, idx, name in generated_ops]
    for contract, report in ((generated["contract"], full), (MODEL, model)):
        required = {**expected(generated, reader=True), "contract": contract}
        check_inventory(report, required)
        reject_mutations(report, required)
        ops = [(contract, idx, name) for _, idx, name in generated_ops]
        require(validate(ops, [report]) == [f"{contract}.{name}" for name in STEMS],
                f"wrong checked operations for {contract}")
    for ops, report, reason in (
        (generated_ops, generated, "invalid_source_proof_coverage_report"),
        (generated_ops, partial, "invalid_source_proof_coverage_report"),
        (scoped_ops, scoped, "invalid_source_proof_coverage_report"),
        (scoped_ops, full, "source_proof_coverage_contract_mismatch"),
        (generated_ops, model, "source_proof_coverage_contract_mismatch"),
    ):
        try:
            validate(ops, [report])
        except ValueError as error:
            require(str(error).startswith(reason + ":"), f"unexpected refusal: {error}")
        else:
            raise AssertionError("accepted incomplete or crossed source coverage")
    print(f"ModuleLedger checked 0/8, 6/8, then 8/8 source roles. {MODEL} checked 8/8. "
          f"{SCOPED} has 0/8. Matched {len(inventory['operations'])} operations and all ledger files. "
          "Rejected 4 mutations per covered declaration. No native or deployment claim.")


if __name__ == "__main__":
    check(*map(Path, sys.argv[1:]))
