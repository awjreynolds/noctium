#!/usr/bin/env python3
"""Join one pinned SDK constructor fixture to public Rust K7 deployment bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
REGISTRY = runpy.run_path(str(HERE / "check-sdk-operation-registry.py"))
ART = REGISTRY["ART"]
require, digest = ART["require"], ART["sha256"]
CONTRACT = "ConstructorPreflight"
SEEDS = (0, 19, 65535)
# Pins from assembly::tests::constructor_deployment_bytes_match_both_targets.
ADDRESS_CORPUS = "408a26c9811c7d5dd82c274998de9c3e78706858190d1b77228bf818c3906bdc"
K7_SRS = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d"
INSPECT_VERIFIER = "214a08aeee83ecbd12810166fdedb6f5dc8b19ca79f94037d3c692a2b21ee91b"


def check_artifacts(registry, artifacts):
    raw_registry = registry.read_bytes()
    registry_sha = digest(raw_registry)
    require(registry_sha == REGISTRY["registry_pin"], "SDK registry pin mismatch")
    document = ART["strict_json"](raw_registry, "SDK registry")
    source = ART["named_inventory"](document["sources"], "source", "source")[CONTRACT]
    operations = ART["named_inventory"](source["operations"], "operation", "operation")
    initializer = operations[CONTRACT + ".constructor"]
    inspect = operations[CONTRACT + ".inspect"]
    require(initializer["kind"] == "constructor" and inspect["kind"] == "entrypoint"
            and initializer["declaration"] == inspect["declaration"] == CONTRACT,
            "SDK constructor selection mismatch")

    hashes = {}
    contents = {}
    manifest_name = "noctium.json"
    pins = {manifest_name: source["manifestSha256"]}
    pins.update({inspect[key]: source["files"][inspect[key]] for key in ("plan", "binding", "zkir")})
    for name, pin in pins.items():
        _, contents[name] = ART["safe_artifact"](artifacts, name, "constructor_artifact")
        hashes[name] = digest(contents[name])
        require(hashes[name] == pin, f"SDK constructor artifact mismatch: {name}")

    manifest = ART["strict_json"](contents[manifest_name], manifest_name)
    plan = ART["strict_json"](contents[inspect["plan"]], inspect["plan"])
    selected = ART["named_inventory"](manifest["contracts"], "name", "contract")[CONTRACT]
    schema = REGISTRY["encoded"](selected["constructor"])
    require(schema == REGISTRY["encoded"](plan["constructor"])
            and digest(schema) == initializer["schemaSha256"],
            "SDK embedded constructor schema mismatch")
    profile = REGISTRY["target"].read_bytes()
    require(digest(profile) == document["targetSha256"] == REGISTRY["target_pin"],
            "SDK target profile pin mismatch")
    target = ART["strict_json"](profile, "SDK target profile")
    require(target == manifest["targetProfile"] == plan["targetProfile"],
            "SDK embedded target profile mismatch")
    return {"registrySha256": registry_sha, "constructorSchemaSha256": digest(schema),
            "artifactSha256": hashes, "targetProfile": {"name": target["name"], "sha256": digest(profile)}}


def check_frames(frames):
    corpus = hashlib.sha256()
    count = 1 << 16
    with frames.open("rb") as stream:
        for seed in range(count):
            expected = b'{"seedValue":"%d"}\n' % seed
            record = stream.read(len(expected))
            require(record == expected, f"Noncanonical SDK constructor frame for seed {seed}")
            corpus.update(record)
        require(not stream.read(1), "Unexpected data after the final SDK constructor frame")
    return {"rows": count, "sha256": corpus.hexdigest()}


def check_deploy_actions(actions):
    require({path.name for path in actions.iterdir()} == {f"{seed}.deploy.bin" for seed in SEEDS},
            "SDK constructor deployment file inventory mismatch")
    addresses = hashlib.sha256()
    rows = []
    for seed in SEEDS:
        name = f"{seed}.deploy.bin"
        _, tagged = ART["safe_artifact"](actions, name, "deployment")
        address = hashlib.sha256(tagged).digest()
        addresses.update(address)
        rows.append({"seedValue": str(seed), "taggedDeployBytes": len(tagged),
                     "taggedDeploySha256": address.hex(), "contractAddress": address.hex()})
    require(addresses.hexdigest() == ADDRESS_CORPUS, "SDK constructor deployment address corpus mismatch")
    return {"addressCorpusSha256": addresses.hexdigest(), "cases": rows}


def report(registry, artifacts, frames, actions):
    return {
        "schemaVersion": 1,
        "scope": "Development replay of the pinned SDK initializer and public tagged deploy actions.",
        "operation": CONTRACT + ".constructor",
        "releaseCredit": False,
        **check_artifacts(registry, artifacts),
        "typescriptFrames": check_frames(frames),
        "rustReplay": {
            "test": "assembly::tests::constructor_deployment_bytes_match_both_targets",
            "k": 7,
            "srsSha256": K7_SRS,
            "inspectVerifierSha256": INSPECT_VERIFIER,
        },
        "taggedDeployActions": check_deploy_actions(actions),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("registry", "artifacts", "frames", "actions"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path, help="compare fresh results to a retained evidence file")
    args = parser.parse_args()
    try:
        result = report(args.registry, args.artifacts, args.frames, args.actions)
        data = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
        if args.verify:
            require(args.verify.read_bytes() == data, "Retained SDK initializer deployment evidence differs")
        if args.output:
            with args.output.open("xb") as output:
                output.write(data)
        else:
            print(data.decode(), end="")
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
