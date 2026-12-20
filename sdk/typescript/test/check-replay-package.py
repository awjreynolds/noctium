"""Verify the archive and compare the portable SDK modules and declarations with the source build."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

from installed.archive import verify_archive

ROOT = Path(__file__).resolve().parents[3]
HOST_SOURCES = ("node/index.mjs",) + tuple(
    f"{host}/{name}" for host in ("node", "web")
    for name in ("proof.mjs", "proof.d.mts", "proof-worker.mjs", "transaction.mjs")
)
TYPESCRIPT_OUTPUTS = tuple(
    module + suffix for module in ("index", "binding", "transaction", "transaction-host")
    for suffix in (".js", ".d.ts")
)


def verify_package(work, tarball):
    pins = verify_archive(work, tarball)
    for member in HOST_SOURCES:
        source = ROOT / "sdk" / member
        if pins[member] != hashlib.sha256(source.read_bytes()).hexdigest():
            raise SystemExit(f"installed SDK {member} differs from the current source")
    edition = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-edition.py"))
    record = json.loads(edition["checked"](edition["FINALITY_RECORD"], edition["FINALITY_RECORD_PIN"]))
    sdk = ROOT / "sdk/typescript"
    snapshot = work / "reviewed-sdk"
    shutil.copytree(sdk / "src", snapshot / "src")
    for name in ("package.json", "tsconfig.json"):
        shutil.copyfile(sdk / name, snapshot / name)
    for source in ("binding.ts", "transaction-host.ts"):
        source_pin = record["sourceSha256"]["sdk/typescript/src/" + source]
        edition["checked"](snapshot / "src" / source, source_pin)
    subprocess.run([sdk / "node_modules/.bin/tsc", "-p", snapshot / "tsconfig.json"], check=True)
    for name in TYPESCRIPT_OUTPUTS:
        built = snapshot / "dist" / name
        if pins["typescript/dist/" + name] != hashlib.sha256(built.read_bytes()).hexdigest():
            raise SystemExit(f"installed SDK {built.stem} differs from the reviewed edition build")


if __name__ == "__main__":
    verify_package(Path(sys.argv[1]), Path(sys.argv[2]))
