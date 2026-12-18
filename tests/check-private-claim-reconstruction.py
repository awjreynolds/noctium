#!/usr/bin/env python3
"""Compare raw and exported PrivateClaim preflights using reviewed local inputs."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EXPERIMENTS = ROOT / "build/experiments"
EXPORTER = "scripts/proofs/export-private-claim-fixture.py"
REPLAY = "scripts/proofs/replay-private-claim-receipts.py"


def command(script, raw, cache, *options):
    return subprocess.run([sys.executable, "-B", script, "--raw", str(raw), "--funding-cache",
                           str(cache), *options], cwd=ROOT, timeout=30, capture_output=True)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replace_field(contents, parents, field, other):
    expected = json.loads(contents)
    owner = expected
    for parent in parents:
        owner = owner[parent]
    previous = json.dumps(owner[field]).encode()
    new = json.dumps(other).encode()
    require(new != previous, f"control must change {field}")
    pattern = rb'("' + field.encode() + rb'"\s*:\s*)' + re.escape(previous)
    result, count = re.subn(pattern, lambda match: match[1] + new, contents, count=1)
    owner[field] = other
    require(count == 1 and json.loads(result) == expected, f"control must change only {field}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path)
    parser.add_argument("funding_cache", type=Path)
    args = parser.parse_args()
    raw, cache = args.raw.resolve(strict=True), args.funding_cache.resolve(strict=True)
    preflight = command(REPLAY, raw, cache)
    require(preflight.returncode == 0 and not preflight.stderr, "raw preflight failed")
    report = json.loads(preflight.stdout)
    require(report["mode"] == "offlinePreflight" and report["executedSdk"] is False,
            "expected offline preflight report")

    # The CLI creates both directories. The temporary-directory owners clean them on exit.
    with (tempfile.TemporaryDirectory(prefix="claim-reconstruction.", dir=EXPERIMENTS) as staged,
          tempfile.TemporaryDirectory(prefix="claim-mutation-output.", dir=EXPERIMENTS) as negative):
        stage, bad_output = Path(staged), Path(negative)
        stage.rmdir()
        bad_output.rmdir()
        exported = command(EXPORTER, raw, cache, "--export", stage.name)
        require(exported.returncode == 0 and not exported.stderr, "local fixture export failed")
        metadata = json.loads(exported.stdout)
        require(metadata["checkedFiles"] == 24 and metadata["fundingCacheChecked"] is True
                and metadata["manifestSha256"] == report["manifestSha256"], "wrong exporter metadata")
        reconstructed = command(REPLAY, stage, cache)
        require(reconstructed.returncode == 0 and not reconstructed.stderr
                and reconstructed.stdout == preflight.stdout, "exported preflight metadata differs")

        controls = [
            ("execution/deployment.json", (), "address", "f1" * 32),
            ("public/specification.json", ("policy",), "networkId", "testnet"),
            ("public/specification.json", ("policy",), "profile", "midnight-ledger-8-zkir-3.1.0"),
        ]
        rejected = []
        for name, parents, field, substitute in controls:
            path = stage / name
            original = path.read_bytes()
            path.write_bytes(replace_field(original, parents, field, substitute))
            try:
                result = command(EXPORTER, stage, cache, "--export", bad_output.name)
                require(result.returncode == 1 and not result.stdout and not bad_output.exists()
                        and b"fixture validation or export failed" in result.stderr,
                        f"export did not refuse {field}")
                result = command(REPLAY, stage, cache)
                require(result.returncode == 1 and not result.stdout
                        and b"retained input verification" in result.stderr,
                        f"preflight did not refuse {field} at retained input verification")
                rejected.append(field)
            finally:
                path.write_bytes(original)

    print(json.dumps({"checkedFiles": 24, "offlinePreflightSha256": sha256(preflight.stdout).hexdigest(),
                      "byteIdenticalPreflights": True, "refusedSubstitutions": rejected}, sort_keys=True))


if __name__ == "__main__":
    main()
