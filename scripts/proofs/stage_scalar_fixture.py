#!/usr/bin/env python3
"""Stage the ScalarWitness proof fixture for the Swift and Android packages.

  stage_scalar_fixture.py [--bundle-directory] PREPARED_FIXTURE NEW_DIRECTORY

PREPARED_FIXTURE is the `fixture` directory that sdk/typescript/test/prepare-qualification.py
writes. Its bundle manifest and public parameters must have the digests pinned there. The new
directory gets the bundle, the parameters and the target descriptor. With --bundle-directory the
descriptor names the absolute path of the bundle, as the Swift tests need it.
"""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import sys

ROOT = Path(__file__).resolve().parents[2]
PREPARE = runpy.run_path(str(ROOT / "sdk/typescript/test/prepare-qualification.py"))
MANIFEST = PREPARE["SCALAR"].manifest_sha
CIRCUIT = PREPARE["SCALAR"].circuit_sha
PLAN = PREPARE["SCALAR"].plan_sha
CONTROL = PREPARE["SCALAR"].control_sha
PARAMETERS = PREPARE["PARAMETERS"][PREPARE["CIRCUIT_SRS"]]


def require_digest(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        sys.exit(f"{path} does not have the pinned SHA-256 {expected}")


def stage(prepared, destination, name_bundle):
    require_digest(prepared / "bundle/manifest.json", MANIFEST)
    require_digest(prepared / "web/srs", PARAMETERS)
    destination.mkdir()
    shutil.copytree(prepared / "bundle", destination / "bundle")
    shutil.copyfile(prepared / "web/srs", destination / "srs")
    target = {"abiVersion": 1, "profile": PREPARE["PROFILE"], "k": 9, "ttl": 2000000000,
              "trustedManifestSha256": MANIFEST, "proofParametersSha256": PARAMETERS}
    if name_bundle:
        target["bundleDirectory"] = str((destination / "bundle").resolve())
    (destination / "target.json").write_text(json.dumps(target))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bundle-directory", action="store_true")
    parser.add_argument("prepared", type=Path)
    parser.add_argument("destination", type=Path)
    arguments = parser.parse_args()
    stage(arguments.prepared, arguments.destination, arguments.bundle_directory)


if __name__ == "__main__":
    main()
