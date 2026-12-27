"""Regenerate the two public interfaces against the pinned compilers."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "tests/fixtures/artifact-manifest-interface"
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"


def read_json(path):
    return json.loads(path.read_text())


def main():
    if len(sys.argv) != 4:
        raise SystemExit("usage: artifact-manifest-interface.py <compactc> <noctium> <lean-library-path>")
    compactc, noctium, lean_path = sys.argv[1:]
    version = subprocess.check_output([compactc, "--version"], text=True).strip()
    if not version.startswith("0.38.0 (d542da7d7 "):
        raise SystemExit(f"expected pinned Compact 0.38.0, got {version}")

    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="artifact-manifest-interface-", dir=experiments) as scratch:
        scratch = Path(scratch)
        compact_output = scratch / "compact"
        native_output = scratch / "native"
        subprocess.run(
            [compactc, "--feature-ledger-10", "--skip-zk", str(ROOT / "tests/compact/ArtifactManifestInterface.compact"), str(compact_output)],
            check=True,
        )
        subprocess.run(
            [noctium, "compile", str(ROOT / "tests/ArtifactManifestInterface.lean"),
             "--target", str(PROFILE), "--output", str(native_output)],
            check=True,
            env={**os.environ, "LEAN_PATH": lean_path},
        )

        actual = read_json(compact_output / "compiler/contract-info.json")
        if actual != read_json(FIXTURE / "compact-contract-info.json"):
            raise SystemExit("Compact interface differs from pinned fixture")
        for file in [
            "noctium.json",
            "ArtifactManifestInterface.readAmount.impact.json",
            "ArtifactManifestInterface.readAmount.zkir",
            "ArtifactManifestInterface.readFlag.impact.json",
            "ArtifactManifestInterface.readFlag.zkir",
        ]:
            if (native_output / file).read_bytes() != (FIXTURE / file).read_bytes():
                raise SystemExit(f"Noctium output bytes differ from pinned fixture: {file}")
    print("Compact 0.38.0 and Noctium emitted the pinned two-entrypoint interfaces and payloads")


if __name__ == "__main__":
    main()
