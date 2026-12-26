#!/usr/bin/env python3
"""Check ScalarWitness registration with real compiler artifacts and mocked tools."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts/proofs/check-sdk-scalar-registration.py"
OPERATION = "TypedWitness.ScalarWitness.claim"
CONTROL = OPERATION + ".witness.control.json"
LEAN = ["lean", "-DElab.async=false", "-DwarningAsError=true"]
EXPORTER = "/mock/leanexport"
ANCHOR = "Noctium.SDKScalarRegistration.Preservation"
PROOF = "Noctium.SDKScalarRegistration.preservation"
EXPORTS = [b"scalar model\n", b"scalar proof\n"]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def rejects(error_type, action, label):
    try:
        action()
    except error_type:
        return
    raise AssertionError(f"accepted {label}")


def copy_files(source, target, paths):
    for path in paths:
        copy = target / path
        copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / path, copy)


def input_controls(checker, artifacts, work):
    check_inputs = checker["check_inputs"]
    check_inputs(ROOT, artifacts)
    _, files = checker["SDK"]["emitted_operation"](artifacts, OPERATION)
    assert len(files) == 6 and CONTROL in files
    copy = work / "artifacts"
    copy_files(artifacts, copy, files)
    rejects(ValueError, lambda: check_inputs(ROOT, copy), "missing registry")
    copy_files(artifacts.parent, work, ["sdk-registry.json"])
    check_inputs(ROOT, copy)
    for name in files:
        target = copy / name
        original = target.read_bytes()
        replacement = (copy / (OPERATION + ".witness.json")).read_bytes() if name == CONTROL else original + b" "
        try:
            target.write_bytes(replacement)
            rejects(ValueError, lambda: check_inputs(ROOT, copy), f"crossed {name}")
        finally:
            target.write_bytes(original)

    shadow = work / "sources"
    sources = set(checker["INPUTS"])
    for metadata in (checker["BODY"], checker["AGREEMENT"]):
        sources.update(metadata["SUPPORT"])
        sources.update(metadata[key] for key in ("SOURCE", "FRAME", "RETAINED"))
    copy_files(ROOT, shadow, sources)
    check_inputs(shadow, copy)
    driver = shadow / "scripts/proofs/SDKScalarRegistration.lean"
    driver.unlink()
    rejects(ValueError, lambda: check_inputs(shadow, copy), "missing registration driver")
    copy_files(ROOT, shadow, [driver.relative_to(shadow)])
    registry = work / "sdk-registry.json"
    reviewed = registry.read_bytes()
    registry.write_bytes(reviewed + b" ")
    rejects(ValueError, lambda: check_inputs(ROOT, copy), "changed registry")
    registry.write_bytes(reviewed)
    return copy


def replay_controls(checker, artifacts, work):
    replay, check_inputs = checker["replay"], checker["check_inputs"]
    retained = (ROOT / checker["RETAINED"]).read_bytes()
    assert digest(retained) == checker["REPORT"]
    render = checker["NAMED"]["render"]
    audit = json.loads(retained)
    del audit["commit"]
    report = json.dumps(audit, sort_keys=True).encode()
    receipt = json.loads((ROOT / checker["REPLAY_RECEIPT"]).read_bytes())
    run = {**{key: receipt[key] for key in checker["NAMED"]["IDENTITY"]}, "commit": "1" * 40}
    outputs = [(ROOT / checker[key]["RETAINED"]).read_bytes() for key in ("WRAPPER", "BODY")]
    outputs.extend([checker["DIAGNOSTIC"], *EXPORTS, report])
    model_pin, proof_pin = map(digest, EXPORTS)

    def exercise(name, error_at=None, crossed=None, drift=False, error_type=ValueError):
        directory = work / name
        directory.mkdir()
        model, proof = directory / "model.ndjson", directory / "proof.ndjson"
        commands = [
            [*LEAN, "scripts/proofs/SDKScalarSourceReconstruction.lean"],
            [*LEAN, "scripts/proofs/SDKScalarBody.lean"],
            [*LEAN, "--run", "scripts/proofs/SDKScalarRegistration.lean", str(artifacts)],
            [EXPORTER, "proofs.SDKScalarRegistrationModel", "--", ANCHOR, "propext", "Classical.choice", "Quot.sound"],
            [EXPORTER, "proofs.SDKScalarRegistration", "--", PROOF],
            [sys.executable, "-B", "scripts/proofs/audit-sdk-scalar-registration.py",
             "--model-export", str(model), "--trusted-model-sha256", model_pin, "--proof-export", str(proof)],
        ]
        events = []

        def validate(root, selected):
            assert (root, selected) == (ROOT, artifacts)
            events.append("inputs")
            check_inputs(root, selected)

        def launch(command, *, cwd, check, stdout):
            index = sum(entry != "inputs" for entry in events)
            assert index < len(commands) and list(map(str, command)) == commands[index], (index, command)
            assert cwd == ROOT and check is True
            assert events[0] == "inputs", "tools ran before input validation"
            events.append(index)
            if index == error_at:
                if error_type is FileNotFoundError:
                    raise FileNotFoundError(command[0])
                raise subprocess.CalledProcessError(1, command)
            value = outputs[crossed[1]] if crossed and index == crossed[0] else outputs[index]
            if index in (3, 4):
                assert Path(stdout.name) == (model if index == 3 else proof)
                stdout.write(value)
                value = None
            else:
                assert stdout == subprocess.PIPE
            if index == 5 and drift:
                with (artifacts / CONTROL).open("ab") as changed:
                    changed.write(b" ")
            return subprocess.CompletedProcess(command, 0, value)

        with patch.dict(replay.__globals__, {"check_inputs": validate, "MODEL": model_pin, "PROOFS": proof_pin}), \
                patch.dict(checker["NAMED"], committed_identity=lambda _: run), \
                patch.object(subprocess, "run", side_effect=launch):
            if error_at is None and crossed is None and not drift:
                replay(directory, artifacts, EXPORTER)
                assert (directory / "report.json").read_bytes() == render({**audit, "commit": run["commit"]})
                assert json.loads((directory / "replay.json").read_bytes()) == {**receipt, **run}
                assert events == ["inputs", *range(6), "inputs"]
                return
            rejects(error_type, lambda: replay(directory, artifacts, EXPORTER), name)
            assert not (directory / "report.json").exists(), "failed replay wrote an accepted report"
            if drift:
                assert events == ["inputs", *range(6), "inputs"]
            else:
                failed = error_at if error_at is not None else crossed[0]
                assert events == ["inputs", *range(failed + 1)]

    exercise("accepted")
    for index in range(6):
        exercise(f"failed-tool-{index}", error_at=index, error_type=subprocess.CalledProcessError)
    for index in range(3):
        exercise(f"unavailable-driver-{index}", error_at=index, error_type=FileNotFoundError)
    for index, crossed in enumerate((1, 0, 0, 4, 3, 2)):
        exercise(f"crossed-output-{index}", crossed=(index, crossed))
    exercise("drift-after-audit", drift=True)


def main():
    artifacts = Path(sys.argv[1]).resolve(strict=True)
    checker = runpy.run_path(str(CHECKER))
    with tempfile.TemporaryDirectory(prefix="scalar-registration-driver.") as temporary:
        work = Path(temporary).resolve(strict=True)
        copy = input_controls(checker, artifacts, work)
        replay_controls(checker, copy, work)
    print("Scalar registration rejected six changed artifacts, missing tools, crossed outputs, and replay drift")


if __name__ == "__main__":
    main()
