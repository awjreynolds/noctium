"""Local integration checks against both fresh replay directories."""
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--private", type=Path, required=True)
    parser.add_argument("--bounded", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as tmp:
        exercise("PrivateClaim.claim", args.private, args.bounded, Path(tmp))
        exercise("BoundedScalars.apply", args.bounded, args.private, Path(tmp))
