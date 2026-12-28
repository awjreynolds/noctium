import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from refused import refused

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
REPORT = [CLI, "report"]
FIRST = "schnorr:" + "12" * 32
SECOND = "ecdsa:02" + "34" * 32
THIRD = "schnorr:" + "56" * 32


def run(*args, failure=None):
    result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if failure:
        assert refused(result) and failure in output, (failure, output)
    else:
        assert result.returncode == 0, output
    return output


def exercise(work, reports):
    project = work / "Price"
    choice = project / "authority.txt"
    assert "noctium authority" in run(CLI, "new", project)
    assert not choice.exists()
    (project / "Tests.lean").unlink()
    (project / "Brief.json").write_bytes((ROOT / "examples/SharedPrice/Brief.json").read_bytes())
    (project / "keys").mkdir()
    deploy = [CLI, "localnet", project, "--save-evidence"]
    command = [CLI, "authority", project]
    missing = run(*deploy, failure="Choose who")
    assert all(word in missing for word in ("locked", "one signer", "committee", "threshold"))
    assert "missing" in run(*command)
    if reports:
        path = work / "missing.json"
        run(*REPORT, project, "--output", path)
        assert json.loads(path.read_text())["maintenanceAuthority"]["choice"] == "missing"
    print("PASS no default and actionable deployment refusal", flush=True)
    for args in [("locked", FIRST), ("0", FIRST), ("2", FIRST), ("2", FIRST, FIRST),
                 ("1", "unknown"), ("1", FIRST[:-1]), ("1", "ecdsa:04" + "ab" * 32)]:
        run(*command, *args, failure="Choose who")
        assert not choice.exists()
    for raw in ("", "none", "0", "1 bad", "locked extra"):
        choice.write_text(raw)
        run(*deploy, failure="Choose who")
    choice.unlink()
    print("PASS invalid declarations, key formats, duplicates and thresholds", flush=True)
    for args, label in [(("locked",), "locked"), (("1", FIRST), "one signer"),
                        (("2", FIRST, SECOND, THIRD), "2 of 3 committee members")]:
        output = run(*command, *args)
        assert label in output and output == run(*command), output
        run(*command, "locked", failure="File exists")
        assert choice.read_text().split() == list(args)
        refusal = "fresh keys" if label == "locked" else "Deployment refused"
        output = run(*deploy, failure=refusal)
        costs = ("Nobody", "stop working", "retired", "migration") if label == "locked" else (
            "Users must trust", "key replacement voids the report")
        assert all(word in output[:output.index(refusal)] for word in (*costs, label)), output
        if reports:
            path = work / f"{label}.json"
            output = run(*REPORT, project, "--output", path)
            row = json.loads(path.read_text())["maintenanceAuthority"]
            assert row["committee"] == list(args[1:]) and row["choice"] == label, row
            assert row["threshold"] == (1 if label == "locked" else int(args[0]))
            assert "Declared choice only" in row["status"] and "chain readback" in row["status"]
            assert row["status"] in output and row["cost"] in output
        choice.unlink()
        print("PASS", label, "cost and deployment boundary", flush=True)
    if reports:
        run(*command, "2", FIRST, SECOND, THIRD)
        assert "Verification report matches" in run(*REPORT, project, "--check", path)
        altered = json.loads(path.read_text())
        altered["maintenanceAuthority"]["threshold"] = 1
        other = work / "threshold.json"
        other.write_text(json.dumps(altered))
        run(*REPORT, project, "--check", other, failure="report.maintenanceAuthority.threshold")
        choice.write_text(f"1 {SECOND} {FIRST} {THIRD}")
        run(*REPORT, project, "--check", path, failure="report.maintenanceAuthority.choice")
        choice.write_text(f"2 {SECOND} {FIRST} {THIRD}")
        run(*REPORT, project, "--check", path, failure="report.maintenanceAuthority.committee[0]")
        print("PASS matching report and rejection of changed threshold and key order")


scratch = ROOT / "build/experiments"
scratch.mkdir(parents=True, exist_ok=True)
with TemporaryDirectory(dir=scratch) as directory:
    exercise(Path(directory), "--commands-only" not in sys.argv)
