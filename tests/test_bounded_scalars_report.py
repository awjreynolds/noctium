#!/usr/bin/env python3
"""Challenge the BoundedScalars report with mutations of fresh replay inputs."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
from shutil import copyfile
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"


def reject(label, check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise AssertionError(f"accepted {label}")


def check_artifacts(bind, directory):
    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=experiments) as temp:
        work = Path(temp)
        manifest = work / "noctium.json"
        circuit = work / "BoundedScalars.apply.zkir"
        plan = work / "BoundedScalars.apply.impact.json"
        for path in (manifest, circuit, plan):
            copyfile(directory / path.name, path)
        bind(work, PROFILE)
        original = manifest.read_bytes()
        for count in (0, 2):
            data = json.loads(original)
            data["contracts"][0]["entrypoints"] *= count
            manifest.write_text(json.dumps(data))
            reject(f"{count} entrypoints", bind, work, PROFILE)
        manifest.write_bytes(original)

        stale = work / PROFILE.name
        profile = json.loads(PROFILE.read_bytes())
        profile["zkir"] = "3.2.0"
        stale.write_text(json.dumps(profile))
        reject("stale profile", bind, work, stale)

        # Replace the sum equality with an already asserted reflexive equality.
        code = circuit.read_bytes()
        circuit.write_bytes(code.replace(b'"cond": "%v6"', b'"cond": "%v4"', 1))
        reject("weakened ZKIR", bind, work, PROFILE)
        circuit.write_bytes(code)

        before = plan.read_bytes()
        after = before.replace(b'"value":"0"', b'"value":"1"', 1)
        plan.write_bytes(after)
        reject("changed Impact guard", bind, work, PROFILE)
        old = sha256(before).hexdigest().encode()
        new = sha256(after).hexdigest().encode()
        if old not in original or old == new:
            raise AssertionError("failed to replace Impact digest")
        manifest.write_bytes(original.replace(old, new))
        reject("changed Impact guard with updated digest", bind, work, PROFILE)


def check_reports(assemble, build_proof_profile, source, preservation, identity):
    gates = assemble(source, preservation, identity)["gates"]
    profile = build_proof_profile(source, preservation, identity)
    outcomes = {gate["name"]: gate["status"] for gate in profile["gates"]}
    if outcomes.get("funded-receipt-reference") != "checked" or outcomes["finalized-ledger"] != "missing":
        raise AssertionError("historical receipt comparison must stay separate from finality")
    roles = profile["roles"]
    if [role["role"] for role in roles] != [
        "functional", "privacy", "operation-soundness", "operation-completeness",
    ]:
        raise AssertionError("shared profile omitted or reordered checked operation roles")
    source_provenance = roles[0]["provenance"]
    operation_provenance = roles[2]["provenance"]
    receipt = ROOT / "docs/development/bounded-scalars-funded-receipt.json"
    for role in roles[2:]:
        if role["provenance"]["relatedEvidenceSha256"].get("fundedReceipt") != sha256(receipt.read_bytes()).hexdigest():
            raise AssertionError("missing funded receipt pin on operation role")
    if source_provenance["relatedEvidenceSha256"]:
        raise AssertionError("unexpected funded receipt on source theorem")
    accepted = preservation["reports"]["accepted"]
    if (source_provenance["modelSha256"] != source["trustedModelSha256"]
            or operation_provenance["modelSha256"] != accepted["trustedModelSha256"]
            or operation_provenance["proofExportSha256"] != accepted["proofExportSha256"]
            or operation_provenance["modelSha256"] == source_provenance["modelSha256"]
            or operation_provenance["artifactSha256"] != source_provenance["artifactSha256"]
            or "proofs/BoundedScalarsOperation.lean" not in operation_provenance["sourceSha256"]):
        raise AssertionError("source and operation role provenance was crossed")
    for profile_role, replay_role in zip(roles[2:], preservation["roleRecords"], strict=True):
        if (profile_role["proposition"] != replay_role["proposition"]
                or profile_role["axioms"] != replay_role["axioms"]
                or profile_role["proofDeclaration"] != replay_role["proofDeclaration"]):
            raise AssertionError("operation profile role differs from fresh Lean evidence")
    for gate in ("nativeProof", "host", "finalizedLedger", "wholeCompiler"):
        if gates[gate] != "missing":
            raise AssertionError(f"unsupported claim for {gate}")
    for gate in ("sourcePolicy", "scopedPrivacy", "artifactIdentity", "completeness",
                 "soundness", "nativeChecker"):
        if gates[gate] != "passed":
            raise AssertionError(f"missing evidence for {gate}")

    changed = deepcopy(source)
    changed["privacyObservation"]["publicObserver"] = "source public outputs only"
    reject("changed observer", assemble, changed, preservation, identity)
    changed = deepcopy(source)
    changed["roleRecords"].pop()
    reject("missing source role", assemble, changed, preservation, identity)
    changed = deepcopy(source)
    a, b = changed["roleRecords"]
    a["proofDeclaration"], b["proofDeclaration"] = b["proofDeclaration"], a["proofDeclaration"]
    reject("swapped source proofs", assemble, changed, preservation, identity)
    changed = deepcopy(source)
    changed["roleRecords"][0]["proposition"] = "True"
    reject("weakened source proposition", assemble, changed, preservation, identity)
    forged = deepcopy(identity)
    forged["artifacts"][0]["sha256"] = "0" * 64
    reject("forged native identity", assemble, source, preservation, forged)
    reject("matching forged identities", assemble, dict(source, operationArtifacts=forged),
           preservation, forged)
    malformed = deepcopy(identity)
    del malformed["artifacts"][1]["sha256"]
    reject("missing ZKIR digest", assemble, source, preservation, malformed)
    changed = deepcopy(preservation)
    del changed["reports"]["accepted"]["completenessRole"]
    reject("missing preservation role", assemble, source, changed, identity)
    changed = deepcopy(preservation)
    changed["reports"]["accepted"]["rawArtifactAuthenticated"] = True
    reject("asserted native authentication", assemble, source, changed, identity)
    changed = deepcopy(preservation)
    changed["roleRecords"][0]["role"] = "operation-completeness"
    reject("swapped operation role", assemble, source, changed, identity)
    changed = deepcopy(preservation)
    changed["roleRecords"][0]["proposition"] = "True"
    reject("wrong operation proposition", assemble, source, changed, identity)
    changed = deepcopy(preservation)
    changed["roleBinding"]["proofExportSha256"] = "0" * 64
    reject("forged operation proof provenance", assemble, source, changed, identity)
    changed = deepcopy(preservation)
    changed["reports"]["accepted"]["proofExportSha256"] = "0" * 64
    reject("stale operation proof export", assemble, source, changed, identity)

    # The preservation audit already replayed these substitutions in the kernel.
    for case, reason in (("missing", "missing_proof: completeness"),
                         ("swapped", "wrong_statement: soundness"),
                         ("weakened", "wrong_statement: soundness")):
        replay = preservation["reports"][case]
        if replay["status"] != "rejected" or replay["error"] != reason:
            raise AssertionError(f"expected kernel rejection for {case}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("artifacts", "source", "preservation"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()
    report = runpy.run_path(str(ROOT / "scripts/proofs/report-bounded-scalars.py"))
    identity = report["bind"](args.artifacts, PROFILE)
    crossed = deepcopy(identity)
    crossed["artifacts"][0]["sha256"] = "0" * 64
    reject("crossed funded artifact", report["funded_reference"], crossed)
    with TemporaryDirectory(dir=ROOT / "build/experiments") as work:
        receipt = json.loads(report["RECEIPT"].read_bytes())
        receipt["inclusionHeight"] += 1
        altered = Path(work) / "receipt.json"
        altered.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
        reject("changed inclusion height", report["funded_reference"], identity, altered)
    check_artifacts(report["bind"], args.artifacts)
    check_reports(report["assemble"], report["proof_profile"], json.loads(args.source.read_bytes()),
                  json.loads(args.preservation.read_bytes()), identity)
    print("BoundedScalars report rejection checks passed")


if __name__ == "__main__":
    main()
