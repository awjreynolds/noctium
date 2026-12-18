"""Verify the installed archive and bind its executable to the reviewed edition."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

from installed.archive import verify_archive

ROOT = Path(__file__).resolve().parents[3]


def verify_package(work, tarball):
    verify_archive(work, tarball)
    edition = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-edition.py"))
    record = json.loads(edition["checked"](edition["RECORD"], edition["RECORD_PIN"]))
    sdk = ROOT / "sdk/typescript"
    snapshot = work / "reviewed-sdk"
    shutil.copytree(sdk / "src", snapshot / "src")
    for name in ("package.json", "tsconfig.json"):
        shutil.copyfile(sdk / name, snapshot / name)
    source_pin = record["sourceSha256"]["sdk/typescript/src/binding.ts"]
    edition["checked"](snapshot / "src/binding.ts", source_pin)
    subprocess.run([sdk / "node_modules/.bin/tsc", "-p", snapshot / "tsconfig.json"], check=True)
    installed = work / "node_modules/@noctium/sdk/typescript/dist/binding.js"
    if installed.read_bytes() != (snapshot / "dist/binding.js").read_bytes():
        raise SystemExit("installed SDK binding differs from the reviewed edition build")


if __name__ == "__main__":
    verify_package(Path(sys.argv[1]), Path(sys.argv[2]))
