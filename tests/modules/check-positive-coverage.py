"""Compare partial and complete source-only inventories against the generated fixture."""
import copy
import json
from pathlib import Path
import runpy
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULE = runpy.run_path(str(HERE / "check-operation-coverage.py"))
AUDIT = runpy.run_path(str(HERE.parents[1] / "scripts/proofs/check-private-claim-audit.py"))
require, strict_json = MODULE["require"], MODULE["ART"]["strict_json"]
PREFIX = MODULE["PREFIX"].encode()
MODEL = "ModuleLedgerFixture.concrete"
QUOTED = "ModuleLedgerQuote.quoted"
STEMS = {"againRead": "reader", "againUpdate": "again", "differentUpdate": "bounded", "firstUpdate": "first"}


def reports(log):
    return [strict_json(line[len(PREFIX):], "coverage")
            for line in log.read_bytes().splitlines() if line.startswith(PREFIX)]


def expected(generated, *, reader):
    # Keep the exact order, binding rules, and scope of the unregistered fixture.
    model = copy.deepcopy(generated)
    model["contract"] = MODEL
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


def check(directory, updates, complete, quotation):
    partial, = reports(updates)
    full, generated = reports(complete)
    quoted, after_quote = reports(quotation)
    # Recheck the original negative scope after importing all eight proofs.
    with tempfile.NamedTemporaryFile(dir=complete.parent) as log:
        log.write(PREFIX + json.dumps(generated).encode() + b"\n")
        log.flush()
        inventory = MODULE["review"](directory, Path(log.name))
    require(generated["binding"] == {
        "entrypointIndex": "policy.subject.entrypoint.val",
        "policyContract": "kernel-definitional-equality",
        "rolePairing": "kernel-definitional-equality-of-full-AuditPolicy",
    }, "wrong source binding")
    check_inventory(partial, expected(generated, reader=False))
    check_inventory(after_quote, generated)

    validate = AUDIT["validate_source_coverage"]
    generated_ops = [(generated["contract"], row["index"], row["entrypoint"]) for row in generated["entrypoints"]]
    model_ops = [(MODEL, idx, name) for _, idx, name in generated_ops]
    for contract, report in ((MODEL, full), (QUOTED, quoted)):
        required = {**expected(generated, reader=True), "contract": contract}
        check_inventory(report, required)
        reject_mutations(report, required)
        ops = [(contract, idx, name) for _, idx, name in generated_ops]
        require(validate(ops, [report]) == [f"{contract}.{name}" for name in STEMS],
                f"wrong checked operations for {contract}")
    for ops, report, reason in (
        (model_ops, partial, "invalid_source_proof_coverage_report"),
        (generated_ops, generated, "invalid_source_proof_coverage_report"),
        (generated_ops, full, "source_proof_coverage_contract_mismatch"),
        (generated_ops, quoted, "source_proof_coverage_contract_mismatch"),
        (model_ops, quoted, "source_proof_coverage_contract_mismatch"),
    ):
        try:
            validate(ops, [report])
        except ValueError as error:
            require(str(error).startswith(reason + ":"), f"unexpected refusal: {error}")
        else:
            raise AssertionError("accepted incomplete or crossed source coverage")
    print(f"{MODEL} checked 6/8 then 8/8 source roles. {QUOTED} checked 8/8. "
          f"ModuleLedger still has 0/8. Matched {len(inventory['operations'])} operations and all ledger files. "
          "Rejected 4 mutations per covered declaration. No native or deployment claim.")


if __name__ == "__main__":
    check(*map(Path, sys.argv[1:]))
