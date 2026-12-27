#!/usr/bin/env python3
"""Check how offline SDK coverage presents and binds the scalar registration fixture."""

import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/proofs/sdk-operation-coverage.py"
COVERAGE = runpy.run_path(str(CLI))
REGISTRATION = runpy.run_path(str(CLI.with_name("check-sdk-scalar-registration.py")))
OPERATION = "TypedWitness.ScalarWitness.claim"
SOURCE = "proofs/SDKScalarRegistration.lean"
DRIVER = "scripts/proofs/SDKScalarRegistration.lean"
TITLE = "Scalar registration"
SCOPE = "scalar-registration"
HEADING = f"## {TITLE}\n"
LINK = f"[{TITLE}](#{SCOPE})"


def run(directory, policy, output, *, registration=False):
    command = [sys.executable, "-B", str(CLI), str(directory), "--policy", policy,
               "--format", output]
    if registration:
        command.append("--scalar-registration")
    result = subprocess.run(command, capture_output=True, text=True)
    expected = 1 if policy == "sdk-strict-v1" else 0
    assert result.returncode == expected, (command, result.returncode, result.stderr)
    return result


def check_outputs(directory, baseline):
    strict = "sdk-strict-v1"
    development = "sdk-development-v1"
    default_json = run(directory, strict, "json")
    default_markdown = run(directory, strict, "markdown")
    opt_json = run(directory, strict, "json", registration=True)
    opt_markdown = run(directory, strict, "markdown", registration=True)
    dev_json = run(directory, development, "json", registration=True)
    dev_markdown = run(directory, development, "markdown", registration=True)

    assert not dev_json.stderr and not dev_markdown.stderr
    assert dev_json.stdout == opt_json.stdout and dev_markdown.stdout == opt_markdown.stdout
    assert default_json.stderr == default_markdown.stderr == opt_json.stderr == opt_markdown.stderr
    findings = default_json.stderr.splitlines()
    assert all(line.startswith(strict + " ") for line in findings)
    assert len([line for line in findings if " gate/" in line]) == 24

    assert json.loads(default_json.stdout) == baseline
    assert baseline["releaseApproved"] is False
    assert default_json.stdout == opt_json.stdout and default_markdown.stdout == opt_markdown.stdout
    trace, = (item for item in baseline["supportingTraces"] if item["scope"] == SCOPE)
    assert trace["replaySha256"] == REGISTRATION["REPLAY_RECEIPT_SHA256"]
    assert trace["supportSha256"][REGISTRATION["REPLAY_RECEIPT"]] == trace["replaySha256"]
    assert trace["scope"] == SCOPE and trace["operations"] == [OPERATION]
    assert trace["source"] == SOURCE and trace["frameSource"] == REGISTRATION["BODY"]["FRAME"]

    raw = (ROOT / REGISTRATION["RETAINED"]).read_bytes()
    retained = json.loads(raw)
    assert retained["operation"] == OPERATION
    assert type(retained["entrypointIndex"]) is int and retained["entrypointIndex"] == 0
    assert trace["reportSha256"] == REGISTRATION["REPORT"] == hashlib.sha256(raw).hexdigest()
    assert trace["modelSha256"] == REGISTRATION["MODEL"] == retained["trustedModelSha256"]
    assert trace["proofExportSha256"] == REGISTRATION["PROOFS"] == retained["proofExportSha256"]
    assert trace["sourceSha256"] == REGISTRATION["INPUTS"][SOURCE]
    assert trace["frameSourceSha256"] == REGISTRATION["BODY"]["FRAME_SHA256"]
    role = retained["roleRecord"]
    assert role["obligationDeclaration"] == "Noctium.SDKScalarRegistration.Preservation"
    assert role["proofDeclaration"] == "Noctium.SDKScalarRegistration.preservation"
    assert trace["evidence"] == [{
        "declaration": role["proofDeclaration"],
        "proposition": role["policyNormalizedProposition"],
        "axioms": role["axioms"],
    }]

    markdown = opt_markdown.stdout
    assert markdown.count(HEADING) == markdown.count(LINK) == 1
    before, _, section = markdown.partition(HEADING)
    assert trace["replaySha256"] in section
    for row in baseline["operations"]:
        operation = row["operation"]
        operation_section = before.split(f"## {operation}\n", 1)[1].split("\n## ", 1)[0]
        assert (LINK in operation_section) == (operation == OPERATION)
    assert OPERATION in section and SOURCE in section and trace["frameSource"] in section
    assert "fixture only" in section and "source decoders are trusted" in section
    assert "No release role is discharged." in section
    for field in ("sourceSha256", "frameSourceSha256", "reportSha256", "modelSha256", "proofExportSha256"):
        assert trace[field] in section
    for path, pin in trace["supportSha256"].items():
        assert pin == hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        assert f"`{path}` SHA-256 `{pin}`." in section
    assert f"### `{role['proofDeclaration']}`" in section
    assert "Axioms used include " + ", ".join(role["axioms"]) + "." in section
    assert f"```lean\n{role['policyNormalizedProposition']}\n```" in section
    return trace


def check_rejections(index, trace):
    verify = COVERAGE["scalar_registration_trace"]

    def reject(rows, root, label):
        try:
            verify(rows, root)
        except ValueError:
            return
        raise AssertionError(f"registration accepted {label}")

    row = index[OPERATION]
    crossed = index["ConstructorPreflight.inspect"]
    assert verify(index, ROOT) == trace
    for field in ("operation", "declaration", "source", "sourceSha256", "circuit", "binding", "plan", "zkir"):
        reject({**index, OPERATION: {**row, field: crossed[field]}}, ROOT, f"crossed {field}")
    for value in (1, False, 0.0):
        reject({**index, OPERATION: {**row, "index": value}}, ROOT, f"entrypoint index {value!r}")
    artifacts = row["artifactSha256"]
    assert len(artifacts) == 6 and OPERATION + ".witness.control.json" in artifacts
    for name in artifacts:
        changed = {**artifacts, name: "0" * 64}
        reject({**index, OPERATION: {**row, "artifactSha256": changed}}, ROOT, f"changed artifact {name}")

    files = set(REGISTRATION["INPUTS"]) | {REGISTRATION["REPLAY_RECEIPT"]}
    for metadata in (REGISTRATION["BODY"], REGISTRATION["AGREEMENT"]):
        files.update(metadata[field] for field in ("SOURCE", "FRAME", "RETAINED"))
        files.update(metadata["SUPPORT"])
    with tempfile.TemporaryDirectory(prefix="sdk-registration-coverage.", dir=ROOT / "build/experiments") as work:
        shadow = Path(work)
        for name in files:
            copy = shadow / name
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, copy)
        assert verify(index, shadow) == trace
        for name in (REGISTRATION["RETAINED"], REGISTRATION["REPLAY_RECEIPT"], SOURCE, DRIVER):
            path = shadow / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            reject(index, shadow, f"changed {name}")
            path.unlink()
            reject(index, shadow, f"missing {name}")
            path.write_bytes(original)
        assert verify(index, shadow) == trace


def main():
    if not __debug__:
        raise RuntimeError("Run coverage checks with Python assertions enabled")
    if len(sys.argv) != 2:
        raise SystemExit("usage: check-sdk-registration-coverage.py REPORT_DIRECTORY")
    directory = Path(sys.argv[1])
    baseline = COVERAGE["review"](directory)
    trace = check_outputs(directory, baseline)
    index = {row["operation"]: row for row in baseline["operations"]}
    check_rejections(index, trace)
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as work:
        shadow = Path(work) / "profile"
        shutil.copytree(directory, shadow)
        path = shadow / "sdk-scalar-registration-replay.json"
        path.write_bytes((ROOT / REGISTRATION["REPLAY_RECEIPT"]).read_bytes())
        assert COVERAGE["review"](shadow) == baseline
        receipt = json.loads(path.read_bytes())
        for fields, accepted in (({"commit": "1" * 40}, True), ({"commit": "uncommitted"}, False),
                                 ({"commit": "1" * 40, "diagnosticSha256": "0" * 64}, False)):
            path.write_bytes(COVERAGE["CONFORMANCE"]["NAMED"]["render"]({**receipt, **fields}))
            try:
                assert COVERAGE["review"](shadow) == baseline and accepted, f"accepted {fields}"
            except ValueError:
                assert not accepted, f"refused {fields}"
        path.write_bytes((ROOT / REGISTRATION["REPLAY_RECEIPT"]).read_bytes())
        pair = shadow / "sdk-pair-registration-replay.json"
        pair.write_bytes((ROOT / COVERAGE["PAIR_REGISTRATION"]["REPLAY_RECEIPT"]).read_bytes())
        assert COVERAGE["review"](shadow) == baseline
        pair.write_bytes(path.read_bytes())
        try:
            COVERAGE["review"](shadow)
        except ValueError:
            pass
        else:
            raise AssertionError("scalar receipt substituted for the pair receipt")
        pair.unlink()
        path.write_bytes((ROOT / REGISTRATION["RETAINED"]).read_bytes())
        try:
            COVERAGE["review"](shadow)
        except ValueError:
            pass
        else:
            raise AssertionError("conditional proof substituted for the compiler replay receipt")
    print("SDK registration coverage checked JSON and Markdown, reported 24 open gates, "
          "and rejected crossed or missing fixture inputs.")


if __name__ == "__main__":
    main()
