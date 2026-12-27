"""Exercise both coverage modes and mutations of the freshly compiled module."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

CHECKER = Path(__file__).with_name("check-operation-coverage.py")
ENTRIES = ("againRead", "againUpdate", "differentUpdate", "firstUpdate")


def run(directory, log, expected, *args):
    result = subprocess.run([sys.executable, "-B", CHECKER, directory, log, *args], capture_output=True)
    if result.returncode != expected:
        raise AssertionError((result.returncode, result.stderr.decode()))
    return result


def check(directory, log, scratch):
    baseline = run(directory, log, 0)
    strict = run(directory, log, 1, "--require-source-proofs")
    diagnostics = strict.stderr.decode().splitlines()
    expected = [f"ModuleLedger.{name}[{index}] {role}:" for index, name in enumerate(ENTRIES)
                for role in ("functional", "privacy")]
    if baseline.stdout != strict.stdout or len(diagnostics) != len(expected) or any(
            name not in line for name, line in zip(expected, diagnostics, strict=True)):
        raise AssertionError("expected identical reports and eight export-specific refusals")
    print(baseline.stdout.decode(), end="")
    artifacts = scratch / "ledger"
    shutil.copytree(directory, artifacts)
    coverage = scratch / "coverage.log"
    shutil.copyfile(log, coverage)
    manifest = artifacts / "noctium.json"
    prefix = b"NOCTIUM_SOURCE_PROOF_COVERAGE "

    rejected = 0

    def reject(path, change, reason):
        nonlocal rejected
        original = path.read_bytes()
        try:
            path.write_bytes(change(original))
            failure = run(artifacts, coverage, 2)
            if reason not in failure.stderr.decode():
                raise AssertionError(failure.stderr)
            rejected += 1
        finally:
            path.write_bytes(original)

    def mutate(path, update, reason):
        def rewrite(raw):
            record = json.loads(raw.split(prefix)[-1])
            update(record)
            return (prefix if path == coverage else b"") + json.dumps(record).encode()
        reject(path, rewrite, reason)

    for index in range(len(ENTRIES)):
        mutate(manifest, lambda m: m["contracts"][0]["entrypoints"].pop(index), "wrong export order")
        mutate(coverage, lambda c: c["entrypoints"].pop(index), "missing or extra coverage row")
    mutate(manifest, lambda m: m["contracts"][0]["entrypoints"][3].update(name="againUpdate"),
           "duplicate_entrypoint_name")
    mutate(manifest, lambda m: m["contracts"][0]["entrypoints"].append(
        dict(m["contracts"][0]["entrypoints"][1], name="extraAlias")), "wrong export order")
    mutate(manifest, lambda m: m["contracts"][0].update(constructor={}), "unexpected contract")
    mutate(manifest, lambda m: m["artifacts"].pop(), "wrong ledger file inventory")
    mutate(manifest, lambda m: m["contracts"][0]["entrypoints"].reverse(), "wrong export order")
    mutate(coverage, lambda c: c["entrypoints"][0].update(index=False), "crossed source export")
    mutate(coverage, lambda c: c["entrypoints"][3].update(entrypoint="againUpdate"), "crossed source export")
    mutate(coverage, lambda c: c["entrypoints"][1]["roles"][0].update(status="covered"),
           "unexpected proof credit")
    mutate(coverage, lambda c: c["entrypoints"][1]["roles"][1].update(role="functional"),
           "unexpected proof credit")
    reject(coverage, lambda raw: raw + raw, "expected exactly one Lean coverage report")
    reject(artifacts / "ModuleLedger.againUpdate.zkir",
           lambda _: (artifacts / "ModuleLedger.differentUpdate.zkir").read_bytes(),
           "circuit_manifest_digest_mismatch")
    reject(artifacts / "ModuleLedger.firstUpdate.impact.json",
           lambda _: (artifacts / "ModuleLedger.againUpdate.impact.json").read_bytes(), "impact_entrypoint_mismatch")
    print(f"ModuleLedger checked four exports, eight missing roles and {rejected} rejected changes.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=CHECKER.resolve().parents[2] / "build/experiments") as temp:
        check(Path(sys.argv[1]), Path(sys.argv[2]), Path(temp))
