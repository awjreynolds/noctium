#!/usr/bin/env python3
"""Check exact ConfidentialToken.mint source and compiler output bytes.

Run from the repository root. This host check associates reviewed files only.
It does not prove compiler preservation, native correctness or deployability.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import runpy
import tempfile

TOOLS = runpy.run_path(str(Path(__file__).with_name("check-source-operation-artifacts.py")))
require = TOOLS["require"]
sha256 = TOOLS["sha256"]
strict_json = TOOLS["strict_json"]
CONTRACT = "OpenZeppelinPort.ConfidentialToken"
CIRCUIT = "OpenZeppelinPort.creditPending"
PREFIX = f"{CONTRACT}.mint"
SOURCE = "examples/openzeppelin/ConfidentialToken.lean"
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
MANIFEST = "noctium.json"
IMPACT = PREFIX + ".impact.json"
ZKIR = PREFIX + ".zkir"
WITNESS = PREFIX + ".witness.json"
CONTROL = PREFIX + ".witness.control.json"
PINS = {
    SOURCE: "5bddf8596695a64a9e183b45c5735a31e5bc8023ed129c94a573c9423a3309bb",
    PROFILE: "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
    MANIFEST: "143108c4c373c973e0bede2e28f3dbe4edac23dbd4c64bf56b740e5a927f1f53",
    IMPACT: "665f043814838dcfcbb6d2b9092c28618745745a5d45f3052252346cedf1c0b0",
    ZKIR: "b4d9c814a7ba02e90d2ae05a8b6617f16b16be9f158e4999c4e0f3a48e2a153e",
    WITNESS: "ff211cb8d3b674e734e0c33c64c5279181b957cbef76457ec29810136aafdddd",
    CONTROL: "1368771e764e41629e54739a1d62f3f3da5eba996baef68cd9ae5370faf49052",
}


def check(root: Path, artifacts: Path) -> dict[str, bytes]:
    files = {}
    for name, pin in PINS.items():
        base = root if name in (SOURCE, PROFILE) else artifacts
        _, data = TOOLS["safe_artifact"](base, name, name)
        require(sha256(data) == pin, f"pin_mismatch:{name}")
        files[name] = data

    bound = TOOLS["bind_operation"](artifacts, root / PROFILE, PINS[PROFILE], CONTRACT, "mint")
    require(bound["operation"]["circuit"] == CIRCUIT, "wrong_mint_circuit")
    for item in [bound["manifest"], *bound["artifacts"]]:
        require(item["sha256"] == PINS[item["file"]], "changed_during_binding")

    manifest = strict_json(files[MANIFEST], MANIFEST)
    plans = [p for p in manifest["hostWitnessPlans"]
             if p["contract"] == CONTRACT and p["entrypoint"] == "mint"]
    require(len(plans) == 1 and plans[0]["circuit"] == CIRCUIT and
            plans[0]["bindingFile"] == WITNESS and plans[0]["controlFile"] == CONTROL,
            "wrong_mint_witness_plan")
    witness = strict_json(files[WITNESS], WITNESS)
    control = strict_json(files[CONTROL], CONTROL)
    require(control["binding"].encode() == files[WITNESS], "wrong_control_binding")
    require(witness["circuitName"] == CIRCUIT and witness["target"] == {
        "kind": "entrypoint", "contractName": CONTRACT, "entrypoint": "mint",
        "nativeCircuitFile": ZKIR, "targetProfile": bound["targetProfile"]["name"],
    }, "wrong_witness_target")
    require(witness["nativeRelation"] == strict_json(files[ZKIR], ZKIR), "wrong_witness_relation")
    return files


def substitution_controls(files: dict[str, bytes]) -> list[str]:
    # Use a scratch copy. Test both a different valid JSON artifact and a
    # byte-only change which leaves every parsed value unchanged.
    scratch = Path("build/experiments")
    scratch.mkdir(parents=True, exist_ok=True)
    rejected = []
    with tempfile.TemporaryDirectory(prefix="mint-pins-", dir=scratch) as directory:
        root = Path(directory)
        for name, data in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        check(root, root)
        cases = [(name, data + b"\n", name) for name, data in files.items()]
        cases.append((WITNESS, files[CONTROL], "control_as_witness"))
        for name, replacement, label in cases:
            path = root / name
            path.write_bytes(replacement)
            try:
                check(root, root)
            except ValueError as error:
                require(str(error) == f"pin_mismatch:{name}", f"wrong_rejection:{name}")
                rejected.append(label)
            else:
                raise ValueError(f"accepted_substitution:{name}")
            path.write_bytes(files[name])
    return rejected


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifacts", type=Path, required=True, help="fresh compiler output directory")
    args = parser.parse_args()
    try:
        files = check(Path.cwd(), args.artifacts)
        rejected = substitution_controls(files)
    except (OSError, ValueError) as error:
        print(json.dumps({"status": "rejected", "error": str(error)}))
        return 1
    print(json.dumps({
        "status": "passed", "operation": PREFIX, "scope": "host artifact identity",
        "sha256": {name: sha256(data) for name, data in files.items()},
        "rejectedSubstitutions": rejected, "compilerPreservationVerified": False,
        "nativeImplementationVerified": False,
        "manifestDeployable": strict_json(files[MANIFEST], MANIFEST)["deployable"],
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
