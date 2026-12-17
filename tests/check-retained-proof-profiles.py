"""Local integration checks against fresh Foundation and optional SDK replay directories."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/proofs/verify-proof-profile.py"
VERIFY = runpy.run_path(str(CLI))


def check(operation, directory, status, *options):
    result = subprocess.run([sys.executable, "-B", str(CLI), "--operation", operation,
                             "--report-dir", str(directory), *options],
                            capture_output=True, text=True)
    if result.returncode != status:
        raise AssertionError((operation, options, result.returncode, result.stderr))
    return result


def exercise(operation, directory, other, scratch):
    report = VERIFY["verify"](operation, directory)
    check(operation, directory, 0, "--check-record")
    check(operation, directory, 0, "--require-gate", "source-functional",
          "--require-gate", "source-privacy")
    result = check(operation, directory, 1, "--require-all")
    gaps = [g for g in report["gates"] if g["status"] == "missing"]
    if not gaps or json.loads(result.stdout)["unmet"] != [g["name"] for g in gaps]:
        raise AssertionError("incorrect missing gates")
    for gate in gaps:
        failure = check(operation, directory, 1, "--require-gate", gate["name"])
        for field in (operation, report["profile"]["name"], gate["name"],
                      gate["repairAction"], gate["evidence"]):
            if field not in failure.stderr:
                raise AssertionError(field)
    check(operation, directory, 2)
    check(operation, directory, 2, "--require-gate", "unknown")
    check(operation, directory, 2, "--require-gate", "source-privacy",
          "--require-gate", "source-privacy")
    check(operation, other, 2, "--check-record")
    pair = scratch / operation
    pair.mkdir()
    for suffix in ("json", "md"):
        path = directory / ("proof-profile." + suffix)
        shutil.copyfile(path, pair / path.name)
        if suffix == "json":
            check(operation, pair, 2, "--check-record")
    markdown = pair / "proof-profile.md"
    markdown.write_bytes(markdown.read_bytes() + b" ")
    check(operation, pair, 2, "--check-record")
    gaps[0].update(status="checked", repairAction=None)
    for suffix, renderer in (("json", "render_json"), ("md", "render_markdown")):
        (pair / ("proof-profile." + suffix)).write_text(VERIFY["RENDER"][renderer](report))
    check(operation, pair, 2, "--require-gate", gaps[0]["name"])
    profile = "profiles/" + report["profile"]["name"] + "-target.json"
    sources = report["roles"][0]["provenance"]["sourceSha256"]
    for name in [profile, *sources]:
        (pair / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, pair / name)
    changed = pair / next(iter(sources))
    changed.write_bytes(changed.read_bytes() + b" ")
    try:
        VERIFY["verify"](operation, directory, pair)
    except ValueError as error:
        if str(changed) not in str(error):
            raise
    else:
        raise AssertionError("accepted changed source")
    print(f"{operation} passed, including {len(gaps)} missing gate diagnostics")


def foundation(private, bounded):
    def run(policy, status, *records, output="json"):
        command = [sys.executable, "-B", str(CLI.with_name("review-foundation-records.py")),
                   "--policy", policy, "--format", output]
        for record in records:
            command.extend(["--record", record])
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != status:
            raise AssertionError((records, result.returncode, result.stderr))
        return result

    claim = f"PrivateClaim.claim={private}"
    apply = f"BoundedScalars.apply={bounded}"
    source = run("source-v1", 0, claim, apply)
    # A registered but unrelated report must neither be required nor accepted.
    mint = f"OpenZeppelinPort.ConfidentialToken.mint={private}"
    run("source-v1", 2, claim, apply, mint)
    review_cli = runpy.run_path(str(CLI.with_name("review-foundation-records.py")))
    del review_cli["RECORD"]["PINS"]["PrivateClaim.claim"]
    try:
        review_cli["review"]([claim, apply], "source-v1")
    except ValueError as error:
        if "missing reviewed report pins" not in str(error) or "PrivateClaim.claim" not in str(error):
            raise
    else:
        raise AssertionError("accepted an unpinned required operation")
    for policy, code in [("source-v1", 0), ("strict-v1", 1)]:
        result = json.loads(run(policy, code, claim, apply).stdout)
        text = run(policy, code, claim, apply, output="markdown").stdout
        if run(policy, code, apply, claim, output="markdown").stdout != text:
            raise AssertionError("Markdown depends on submission order")
        for entry in result["records"]:
            operation = entry["operation"]
            directory = {"PrivateClaim.claim": private, "BoundedScalars.apply": bounded}[operation]
            if entry["evidence"] != VERIFY["verify"](operation, directory):
                raise AssertionError("review changed the operation evidence")
            for role in entry["evidence"]["roles"]:
                if role["proofDeclaration"] not in text or role["proposition"] not in text:
                    raise AssertionError("missing checked proposition")
            if any(gap not in text for gap in entry["unmet"]):
                raise AssertionError("Markdown omitted a required gap")
    if run("source-v1", 0, apply, claim).stdout != source.stdout:
        raise AssertionError("review depends on argument order")
    for records in [(claim,), (apply,), (claim, claim, apply), (claim, apply, f"alias={private}"),
                    (claim, f"BoundedScalars.apply={private}")]:
        run("source-v1", 2, *records)
    strict = run("strict-v1", 1, claim, apply)
    result = json.loads(strict.stdout)
    if [r["operation"] for r in result["records"]] != ["PrivateClaim.claim", "BoundedScalars.apply"]:
        raise AssertionError("incomplete registry")
    for record in result["records"]:
        expected = {g["name"] for g in record["gates"] if g["status"] == "missing"}
        expected.update("foundation/" + item["name"] for item in result["openRequirements"])
        if "foundation/source-elaboration" not in expected or set(record["unmet"]) != expected:
            raise AssertionError(record)
        for name in expected:
            if not any(record["operation"] in line and f"strict-v1 {name}: " in line
                       for line in strict.stderr.splitlines()):
                raise AssertionError(name)
    print("Foundation passed source-v1 and rejected incomplete coverage under strict-v1")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--private", type=Path, required=True)
    parser.add_argument("--bounded", type=Path, required=True)
    parser.add_argument("--scalar", type=Path)
    args = parser.parse_args()
    foundation(args.private, args.bounded)
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as tmp:
        exercise("PrivateClaim.claim", args.private, args.bounded, Path(tmp))
        exercise("BoundedScalars.apply", args.bounded, args.private, Path(tmp))
        if args.scalar:
            exercise("TypedWitness.ScalarWitness.claim", args.scalar, args.private, Path(tmp))
            check("TypedWitness.ScalarWitness.claim", args.scalar, 0,
                  "--require-gate", "decoded-operation", "--require-gate", "fixture-identity")
