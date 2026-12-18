#!/usr/bin/env python3
"""Size paired SDK emissions with a trusted, local ZKIR mock compiler.

Supply an emission root with {WitnessSource,ConstructorPreflight}/{baseline,optimized}
and a native build directory containing build-manifest.json and bin/zkir.
The caller establishes compiler provenance and mode selection separately.
This compares current circuit sizes only. It does not generate proofs or measure
proving time, deployment costs or savings relative to historical artifacts.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
PROFILE = ROOT / "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
PROFILE_PIN = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"
MACOS_ARM64_SIZER = "79af7ed59269715ffdba3f356c986c8b89dda813607ca1d6c9d16997dffe81bc"
CIRCUITS = {
    "WitnessSource": (
        "TypedWitness.ScalarWitness.claim",
        "TypedWitness.PairWitness.claim",
        "TypedWitness.PairCallArguments.claim",
        "TypedWitness.PairCaller.forward",
    ),
    "ConstructorPreflight": ("ConstructorPreflight.inspect",),
}
MODES = {"baseline": "rangeAndAssertions", "optimized": "includingComparisons"}

helpers = runpy.run_path(str(Path(__file__).with_name("check-source-operation-artifacts.py")))
bind_operation = helpers["bind_operation"]
require = helpers["require"]
sha256 = helpers["sha256"]
strict_json = helpers["strict_json"]


def checked_sizer(tool: Path, pin: str) -> tuple[Path, dict]:
    profile_bytes = PROFILE.read_bytes()
    require(sha256(profile_bytes) == PROFILE_PIN, "changed target profile")
    profile = strict_json(profile_bytes, PROFILE.name)
    native = profile["nativeSource"]
    manifest = tool / "build-manifest.json"
    build = strict_json(manifest.read_bytes(), manifest.name)
    binary = tool / "bin/zkir"
    require(re.fullmatch("[0-9a-f]{64}", pin) and sha256(binary.read_bytes()) == pin,
            "untrusted native sizer SHA-256")
    require(build.get("repository") == native["repository"]
            and build.get("revision") == native["revision"]
            and build.get("requestedVersion") == profile["zkir"]
            and build.get("binarySha256") == pin, "mismatched native build")
    version = subprocess.check_output([binary, "--version"], text=True, timeout=10).strip()
    require(version == build.get("version") == native["reportedCliVersion"],
            "unexpected native CLI version")
    return binary, {
        "sha256": pin, "revision": native["revision"], "version": version,
        "requestedVersion": profile["zkir"],
        "pinSource": "observed-macos-arm64" if pin == MACOS_ARM64_SIZER else "caller-vetted",
    }


def measure(binary: Path, directory: Path, operation: str, scratch: Path) -> dict:
    contract, entrypoint = operation.rsplit(".", 1)
    bound = bind_operation(directory, PROFILE, PROFILE_PIN, contract, entrypoint)
    circuit = directory / bound["operation"]["circuitFile"]
    relation = circuit.read_bytes()
    digest = sha256(relation)
    artifact = next(a for a in bound["artifacts"] if a["role"] == "zkir")
    require(digest == artifact["sha256"], f"changed input {circuit}")
    # mock-compile writes a .bzkir sidecar. Never read a cached sidecar or
    # write to either emission directory, even for the same input filename.
    with TemporaryDirectory(dir=scratch) as clean:
        staged = Path(clean) / circuit.name
        staged.write_bytes(relation)
        result = subprocess.run([binary, "mock-compile", staged], cwd=clean, check=True,
                                capture_output=True, text=True, timeout=60)
        sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", result.stderr)
        require(len(sizes) == 1, f"missing or ambiguous sizing for {circuit}")
        k, rows = map(int, sizes[0])
        byte_count = staged.with_suffix(".bzkir").stat().st_size
        require(k > 0 and rows > 0 and rows.bit_length() <= k and byte_count > 0,
                f"invalid native sizing for {circuit}")
        require(staged.read_bytes() == relation == circuit.read_bytes(), f"changed circuit {circuit}")
    return {"sha256": digest, "bytes": len(relation), "binaryBytes": byte_count, "k": k, "rows": rows}


def compare(emission: Path, tool: Path, pin: str) -> dict:
    binary, identity = checked_sizer(tool.resolve(strict=True), pin)
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    operations = {}
    for source, names in CIRCUITS.items():
        directories = {mode: emission / source / mode for mode in MODES}
        for directory in directories.values():
            require(directory.is_dir() and not directory.is_symlink(), f"invalid mode {directory}")
            require({p.stem for p in directory.glob("*.zkir")} == set(names),
                    f"unexpected circuit inventory in {directory}")
        for name in names:
            first, second = (d / (name + ".zkir") for d in directories.values())
            require(not first.samefile(second), f"reused mode input for {name}")
            pair = {mode: measure(binary, directory, name, scratch)
                    for mode, directory in directories.items()}
            require(pair["baseline"] == pair["optimized"], f"circuit or sizing changed for {name}")
            operations[name] = pair
    require(sha256(binary.read_bytes()) == pin, "native sizer changed during measurement")
    return {"schemaVersion": 1, "method": "zkir mock-compile", "tool": identity,
            "profileSha256": PROFILE_PIN, "modes": MODES, "operations": operations}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("emission", type=Path)
    parser.add_argument("tool", type=Path)
    parser.add_argument("--sizer-sha256", default=MACOS_ARM64_SIZER,
                        help="Independently vetted bin/zkir SHA-256. The default pins one macOS ARM64 "
                             "build. Do not derive this trust decision from the supplied build manifest.")
    args = parser.parse_args()
    try:
        report = compare(args.emission, args.tool, args.sizer_sha256)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"SDK native sizing rejected: {error}", file=sys.stderr)
        return 1
    print(json.dumps(report, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
