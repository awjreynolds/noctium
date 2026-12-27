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


def verify_sources(work, pins, reviewed=None):
    """Refuse archive pins that differ from this checkout's host files or a fresh TypeScript build.

    The native addon and WASM client have no source bytes to compare. verify_native builds them again.
    """
    for member in HOST_SOURCES:
        source = ROOT / "sdk" / member
        if pins[member] != hashlib.sha256(source.read_bytes()).hexdigest():
            raise SystemExit(f"installed SDK {member} differs from the current source")
    sdk = ROOT / "sdk/typescript"
    snapshot = work / "reviewed-sdk"
    shutil.copytree(sdk / "src", snapshot / "src")
    for name in ("package.json", "tsconfig.json"):
        shutil.copyfile(sdk / name, snapshot / name)
    if reviewed:
        reviewed(snapshot)
    subprocess.run([sdk / "node_modules/.bin/tsc", "-p", snapshot / "tsconfig.json"], check=True)
    build = "reviewed edition" if reviewed else "current source"
    for name in TYPESCRIPT_OUTPUTS:
        built = snapshot / "dist" / name
        if pins["typescript/dist/" + name] != hashlib.sha256(built.read_bytes()).hexdigest():
            raise SystemExit(f"installed SDK {built.stem} differs from the {build} build")


def verify_native(work, pins, member):
    """Refuse an archive whose compiled client differs from a fresh build of this checkout.

    The caller's Cargo target must belong to its own run. Another worktree can replace the
    output in a shared target before it is packed.
    """
    build = work / "reviewed-native"
    if member == "node/noctium_node.node":
        command, members = ["sdk/node/build.sh", build / member], [member]
    else:
        command = ["sdk/web/package.sh", build / "web"]
        members = ["web/noctium_witness_bg.wasm", "web/noctium_witness.js"]
    subprocess.run(["bash", *command], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    for name in members:
        if pins[name] != hashlib.sha256((build / name).read_bytes()).hexdigest():
            raise SystemExit(f"installed SDK {name} differs from a fresh build of this checkout. "
                             "Pack the SDK again")


def verify_package(work, tarball):
    edition = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-edition.py"))
    record = json.loads(edition["checked"](edition["CURRENT_RECORD"], edition["CURRENT_RECORD_PIN"]))

    def reviewed(snapshot):
        for source in ("binding.ts", "transaction-host.ts"):
            source_pin = record["sourceSha256"]["sdk/typescript/src/" + source]
            edition["checked"](snapshot / "src" / source, source_pin)

    verify_sources(work, verify_archive(work, tarball), reviewed)


if __name__ == "__main__":
    verify_package(Path(sys.argv[1]), Path(sys.argv[2]))
