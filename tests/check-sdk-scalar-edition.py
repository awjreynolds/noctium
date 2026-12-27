#!/usr/bin/env python3
"""Check one replay against the reviewed ScalarWitness development edition."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/proofs/check-sdk-scalar-edition.py"
CHECKER = runpy.run_path(str(CLI))
REGISTRATION = runpy.run_path(str(CLI.with_name("check-sdk-scalar-registration.py")))
DEPLOYED = runpy.run_path(str(CLI.with_name("check-sdk-scalar-deployed-identity.py")))
if not __debug__:
    raise RuntimeError("Run edition checks with Python assertions enabled")


def run(args, code):
    result = subprocess.run([sys.executable, "-B", CLI, *args], capture_output=True)
    assert result.returncode == code, (result.returncode, result.stderr)
    if code:
        assert not result.stdout and result.stderr.startswith(b"ScalarWitness edition refused:")
    else:
        assert not result.stderr and result.stdout == CHECKER["CURRENT_RECORD"].read_bytes()
    return result.stdout


def check_record(record):
    assert record["operation"] == "TypedWitness.ScalarWitness.claim"
    assert record["releaseApproved"] is False and record["artifacts"]["nativeCircuitQualified"] is False
    assert record["assurance"]["abi-witness"] == "development-proof"
    abi = record["abiWitness"]
    assert abi["proofDeclaration"] == "Noctium.SDKScalarConformance.agreement"
    assert abi["scope"] == "scalar-conformance" and abi["status"] == "development-proof"
    for filename, key in (("conformance", "reportSha256"), ("readback", "readbackSha256")):
        CHECKER["checked"](ROOT / f"docs/development/sdk-scalar-{filename}.json", abi[key])
    assert record["assurance"]["elaboration"] == "development-proof"
    assert record["elaboration"] == {
        "role": "elaboration",
        "status": "development-proof",
        "proofDeclaration": "Noctium.SDKScalarRegistration.preservation",
        "scope": "scalar-registration",
        "reportSha256": REGISTRATION["REPORT"],
        "replaySha256": REGISTRATION["REPLAY_RECEIPT_SHA256"],
    }
    for filename, key in (("RETAINED", "reportSha256"), ("REPLAY_RECEIPT", "replaySha256")):
        CHECKER["checked"](ROOT / REGISTRATION[filename], record["elaboration"][key])
    assert "deployed-identity" not in record["assurance"]
    bundle = json.loads(CHECKER["checked"](ROOT / DEPLOYED["BUNDLE"], DEPLOYED["PINS"][DEPLOYED["BUNDLE"]]))
    key, = (entry["sha256"] for entry in bundle["entries"] if entry["role"] == "verifierKey")
    assert record["bundle"] == {"manifestSha256": DEPLOYED["PINS"][DEPLOYED["BUNDLE"]], "verifierKeySha256": key,
                                "parametersSha256": DEPLOYED["FINALITY"]["SRS"]}
    assert record["assurance"]["artifact-bytes"] == "fixture-identity"
    assert record["openGates"] == ["policy-review", "processor", "host", "deployment"]
    assert set(record["proofs"]) == {"functional", "native-soundness", "native-completeness", "privacy"}
    boundary = record["boundary"]
    assert boundary["totalRoots"] == 46
    selected = boundary["selectedRoots"]
    assert len(selected["sdk.scalar-abi"]) == 9 and len(selected["sdk.scalar-statement"]) == 5
    assert "Noctium.SDKScalarABI.accepted_of_frame" in selected["sdk.scalar-abi"]
    assert "Noctium.SDKScalarStatement.accepted_transcript" in selected["sdk.scalar-statement"]
    sample = record["processorComparison"]
    assert (sample["k"], sample["caseCount"], sample["statementWidth"]) == (9, 3, 22)
    assert (sample["changes"], sample["refusals"]) == (50, 49)


def check_inputs(scratch, record, directory, artifacts, boundaries, fixture):
    copy = scratch / "emission"
    names = record["artifacts"]["sha256"]
    assert len(names) == 6
    for name in names:
        (copy / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(artifacts / name, copy / name)
    args = (directory, copy, boundaries, fixture)
    run(args, 0)
    for name in names:
        path = copy / name
        data = path.read_bytes()
        path.write_bytes(data + b" ")
        run(args, 2)
        path.write_bytes(data)
    ts = next(name for name in names if name.endswith(".ts"))
    (copy / ts).unlink()
    run(args, 2)
    (copy / ts).symlink_to((artifacts / ts).resolve())
    run(args, 2)

    reports = shutil.copytree(directory, scratch / "reports")
    shutil.copyfile(reports / "pair-witness/proof-profile.json", reports / "proof-profile.json")
    run((reports, artifacts, boundaries, fixture), 2)
    changed = scratch / "changed.json"
    report = json.loads(boundaries.read_bytes())
    for channel in record["boundary"]["selectedRoots"]:
        stale = [item for item in report["evidence"] if item["channel"] != channel]
        changed.write_text(json.dumps({**report, "evidence": stale}))
        run((directory, artifacts, changed, fixture), 2)
    for key in ("callSha256", "impactSha256", "verifierKeySha256", "k", "proofStatement", "changes"):
        sample = json.loads(fixture.read_bytes())
        if key == "changes":
            sample[key][0][3] = not sample[key][0][3]
        elif key == "proofStatement":
            sample[key][:2] = reversed(sample[key][:2])
        elif key == "k":
            sample[key] += 1
        else:
            sample[key] = "0" * 64
        changed.write_text(json.dumps(sample, separators=(",", ":"), sort_keys=True))
        run((directory, artifacts, boundaries, changed), 2)


def check_written(scratch, args):
    written = scratch / "written.json"
    result = subprocess.run([sys.executable, "-B", CLI, "--write", written, *args], capture_output=True, check=True)
    data = written.read_bytes()
    assert json.loads(result.stdout) == {"record": str(written), "sha256": CHECKER["digest"](data),
                                         "comparedWithEarlier": True}
    commit = CHECKER["NAMED"]["head"](ROOT)
    current = json.loads(CHECKER["CURRENT_RECORD"].read_bytes())
    assert data == CHECKER["encode"]({**current, "commit": commit})
    run(("--write", written, *args), 2)


def check_elaboration_identity(args):
    verify = CHECKER["verify"]
    coverage = CHECKER["COVERAGE"]
    reviewed = coverage["review"](args[0])
    row, = (item for item in reviewed["operations"] if item["operation"] == CHECKER["OP"])
    role, = (item for item in row["roles"] if item["role"] == "elaboration")
    with patch.dict(coverage, review=lambda _: reviewed):
        for key in ("reportSha256", "replaySha256"):
            with patch.dict(role, {key: "0" * 64}):
                try:
                    verify(*args)
                except ValueError as error:
                    assert "edition changed" in str(error)
                else:
                    raise AssertionError(f"accepted a crossed elaboration {key}")


def check_bundle(args):
    verify = CHECKER["verify"]
    build = CHECKER["DEPLOYED"]
    identity = build["identity"]
    for key in ("bundleManifestSha256", "parametersSha256"):
        with patch.dict(build, identity=lambda *names: {**identity(*names), key: "0" * 64}):
            try:
                verify(*args)
            except ValueError as error:
                assert "edition changed" in str(error), (key, str(error))
            else:
                raise AssertionError(f"accepted a crossed bundle {key}")


def check_local_pins(scratch, record, args):
    # Substitute an isolated source directory for the extra edition inputs.
    # Keep the reviewed pin and all four live replay arguments unchanged.
    verify = CHECKER["verify"]
    for name in CHECKER["SUPPLEMENT"]:
        (scratch / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, scratch / name)
    with patch.dict(verify.__globals__, ROOT=scratch):
        assert verify(*args) == CHECKER["CURRENT_RECORD"].read_bytes()
        for name in ("Noctium/TypeScriptBinding.lean", "proofs/SDKScalarABI.lean", "runtime/tests/witness_checker.rs",
                     "sdk/typescript/src/binding.ts", "sdk/typescript/src/transaction-host.ts"):
            path = scratch / name
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            try:
                verify(*args)
            except ValueError as error:
                assert "edition changed" in str(error)
            else:
                raise AssertionError(f"accepted stale source {name}")
            path.write_bytes(original)
    promoted = scratch / "promoted.json"
    promoted.write_text(json.dumps({**record, "releaseApproved": True}, sort_keys=True, indent=2) + "\n")
    with patch.dict(verify.__globals__, CURRENT_RECORD=promoted):
        try:
            verify(*args)
        except ValueError as error:
            assert "differs from reviewed evidence" in str(error)
        else:
            raise AssertionError("accepted unreviewed promotion")


if __name__ == "__main__":
    inputs = tuple(map(Path, sys.argv[1:]))
    reviewed = json.loads(run(inputs, 0))
    check_record(reviewed)
    check_elaboration_identity(inputs)
    check_bundle(inputs)
    with tempfile.TemporaryDirectory(prefix="scalar-edition-", dir=ROOT / "build/experiments") as tmp:
        check_inputs(Path(tmp), reviewed, *inputs)
        check_local_pins(Path(tmp), reviewed, inputs)
        check_written(Path(tmp), inputs)
    print("ScalarWitness development edition verified", CHECKER["CURRENT_RECORD_PIN"])
