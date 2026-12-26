#!/usr/bin/env python3
"""Fund and audit the three pinned ConstructorPreflight deployments on one new Ledger 10 node."""
import argparse
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
COUNTER = runpy.run_path(str(HERE / "replay-private-counter-finality.py"))
AUDIT = COUNTER["AUDIT"]
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
BUILDER = runpy.run_path(str(HERE / "check-sdk-initializer-deployment.py"))
DEPLOYMENTS = ROOT / "docs/development/sdk-initializer-deployment.json"
DEPLOYMENT_PIN = "ffc55858ec8e59f4fa09769cf59b9414cc3936a422d0d3e041dda25ebcb9c7bc"
CARGO = ["cargo", "+1.100.0", "test", "--locked", "--offline",
         "--manifest-path", "runtime/Cargo.toml",
         "--features", "localnet", "--test", "sdk_initializer_finality"]
CASE = "sdk_initializer_funded_finality"
GENERATED_CASE = "sdk_generated_inspection_funded_finality"
GENERATED_DRIVER = "dist/inspect-live.mjs"
# The live driver's local runtime import closure and Node package resolution metadata.
GENERATED_PINS = {
    "package.json": "1239d4d885dcad42201a27ed9324f8f0f760b78700d8db9ced39a511cffe7eae",
    "dist/ConstructorPreflight.inspect.js": "b2319982d14b92b276bffece4362d86891b38de40cb5f031f32ced124263e75a",
    GENERATED_DRIVER: "7c84510f3ec37b4b6e852e8e4a5108f77e200703f2913557cb1e0a701d22e2e8",
    "node_modules/@noctium/sdk/package.json": "d847535b5fe9250b0fcb1954f097d7a9c653e0570e16b9ded1b213038a09d4af",
    "node_modules/@noctium/sdk/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "node_modules/@noctium/sdk/dist/binding.js": "7d45c1f44936ccc17af35a5ce07c16f595b14f5e230fe139b6e65fd12b75240d",
}
# Tagged ContractState bytes decoded from the three pinned deploy actions before funding.
STATES = {
    "0": (1520, "30a8f43684efad1a13025e34b946662517dfce74bb34580a617894a2b0a1bad6"),
    "19": (1528, "e9ca3441bea7869e2452de89c235eab69f93403587a8bc0d91cf631cfa401a27"),
    "65535": (1532, "8a28474157238a02bfcb01d2cda57d8b4043011e9b84681a62f4e1dde574ef17"),
}


# Independently replace only the spent cell in each pinned deployment.
SPENT = {
    "0": (1528, "b7f3c5defd58fc829364e1c20a366993b634e253467df82767d10128b6f55caa"),
    "19": (1528, "7afa5b1e8888195ad45fbff83cbec256f327b381c711bb01ad97277d4da298f1"),
    "65535": (1532, "fde78599915d595a79c09f5277359d8836a883e98255ff0efef8f3ea4fe59684"),
}


def require(condition, stage):
    if not condition:
        raise ValueError("unexpected initializer " + stage)


def pinned_actions():
    raw = DEPLOYMENTS.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DEPLOYMENT_PIN, "deployment evidence")
    return json.loads(raw)["taggedDeployActions"]


def operation(inspect):
    return "ConstructorPreflight.inspect" if inspect else "ConstructorPreflight.constructor"


def transcript_digest(entry):
    def inclusion(row):
        return [row[key] for key in ("transactionId", "height", "blockHash", "contractStateSha256")]

    seed = entry["seedValue"]
    transcript = ["inspect-v1", entry["receipt"]["contractAddress"], seed,
                  inclusion(entry["receipt"]), "permission", inclusion(entry["call"]), seed, "spent"]
    return hashlib.sha256(json.dumps(transcript, separators=(",", ":")).encode()).hexdigest()


def validate(report, *, inspect=False, generated=False):
    require(type(report) is dict, "identity")
    IDENTITY["check_compiler"](report)
    return validate_finality({key: value for key, value in report.items() if key != "compilerDigest"},
                             inspect=inspect, generated=generated)


def validate_finality(report, *, inspect=False, generated=False):
    inspect = inspect or generated
    fields = {"operation", "deploymentEvidenceSha256", "genesis", "releaseCredit", "start", "deployments"}
    if generated:
        fields.add("generatedClientSha256")
    require(type(report) is dict and set(report) == fields
            and report["operation"] == operation(inspect)
            and report["deploymentEvidenceSha256"] == DEPLOYMENT_PIN
            and report["genesis"] == AUDIT["GENESIS"] and report["releaseCredit"] is False, "identity")
    if generated:
        require(report["generatedClientSha256"] == GENERATED_PINS, "report generated client hashes")
    start = report["start"]
    previous = AUDIT["start_height"](start)
    entries = report["deployments"]
    cases = pinned_actions()["cases"]
    require(type(entries) is list, "deployment list")
    rows = []
    events = {"receipt": ("Deploy", STATES)}
    if inspect:
        events["call"] = ("Call", SPENT)
    entry_fields = {"seedValue", *events}
    if generated:
        entry_fields.add("transcriptSha256")
    for entry, case in zip(entries, cases, strict=True):
        require(type(entry) is dict and set(entry) == entry_fields
                and entry["seedValue"] == case["seedValue"], "seed")
        for field, (event, pins) in events.items():
            row = entry[field]
            require(type(row) is dict and set(row) == AUDIT["FIELDS"] | {"contractStateBytes"}
                    and row["contractAddress"] == case["contractAddress"], "contract")
            size, state = pins[case["seedValue"]]
            require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == size, "state size")
            AUDIT["validate_row"]({key: row[key] for key in AUDIT["FIELDS"]}, event, state)
            require(previous < int(row["height"]) and
                    {start["blockHash"], AUDIT["GENESIS"]}.isdisjoint({row["blockHash"], row["finalizedHash"]}),
                    "transaction order")
            previous = int(row["finalizedHeight"])
            rows.append(row)
        if generated:
            require(entry["transcriptSha256"] == transcript_digest(entry), "generated client transcript")
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
    return rows


def generated_hashes(client):
    hashes = {}
    for path, expected in GENERATED_PINS.items():
        actual = hashlib.sha256((client / path).read_bytes()).hexdigest()
        require(actual == expected, f"generated client hash for {path}")
        hashes[path] = actual
    return hashes


def prepare_generated(client, env):
    tests = ROOT / "sdk/typescript/test"
    driver = client / GENERATED_DRIVER
    shutil.copyfile(tests / "generated/inspect-live.mjs", driver)
    generated_hashes(client)
    subprocess.run(["node", tests / "inspect-live-host.mjs", driver],
                   cwd=ROOT, env=env, check=True, stdout=sys.stderr, timeout=120)
    env["NOCTIUM_INSPECT_CLIENT"] = str(driver)


def prepare(work, env, *, inspect=False, generated=False):
    inspect = inspect or generated
    cache = Path(env.get("NOCTIUM_CHECKOUT", ROOT))
    USE_CHECKOUT_TARGET(ROOT, env)
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    srs = cache / "build/verified-params/bls_midnight_2p9"
    assets = work / "assets"
    subprocess.run(["bash", HERE / "build-sdk-initializer-finality.sh", assets, srs],
                   cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE, timeout=1200)
    compiler = IDENTITY["committed_compiler"](ROOT).digest
    actions = assets / "initializer-deployment/deploy-actions"
    env.update(NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS=str(actions),
               NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=str(assets / "ctor"),
               NOCTIUM_CONSTRUCTOR_PROOF_SRS=str(srs))
    run_test("sdk_initializer_action_preflight", env)
    if inspect:
        run_test("sdk_inspection_preflight", env)
    if generated:
        prepare_generated(assets / "inspect-abi/client", env)
    return compiler


def run_test(name, env):
    result = subprocess.run([*CARGO, name, "--", "--exact", "--ignored", "--nocapture",
                             "--format", "pretty", "--color", "never"],
                            cwd=ROOT, env=env, check=True, text=True, stdout=subprocess.PIPE, timeout=1200)
    require(result.stdout.splitlines().count(f"test {name} ... ok") == 1, "Rust test selection")


def settle(work, env, compiler, *, inspect=False, generated=False):
    inspect = inspect or generated
    case = "sdk_inspection_funded_finality" if inspect else CASE
    metadata = {}
    if generated:
        client = work / "assets/inspect-abi/client"
        require(env.get("NOCTIUM_INSPECT_CLIENT") == str(client / GENERATED_DRIVER), "staged generated client")
        metadata["generatedClientSha256"] = generated_hashes(client)
        case = GENERATED_CASE
    actions = work / "assets/initializer-deployment/deploy-actions"
    require(BUILDER["check_deploy_actions"](actions) == pinned_actions(), "deploy actions")
    evidence = work / "deployments.json"
    env.update(NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS=str(actions),
               NOCTIUM_CONSTRUCTOR_FINALITY=str(evidence),
               NOCTIUM_CONSTRUCTOR_DUST_CACHE=str(work / "params"))
    with COUNTER["CHAIN"]["disposable_node"]("noctium-initializer-", separate_relay_bridge=True) as url:
        start = AUDIT["capture_start"](url)
        env["NOCTIUM_CONSTRUCTOR_NODE"] = url
        run_test(case, env)
        report = {"operation": operation(inspect), "compilerDigest": compiler,
                  "deploymentEvidenceSha256": DEPLOYMENT_PIN, "genesis": AUDIT["GENESIS"], "releaseCredit": False, "start": start,
                  "deployments": json.loads(evidence.read_bytes(), object_pairs_hook=AUDIT["unique"]),
                  **metadata}
        rows = validate(report, inspect=inspect, generated=generated)
        COUNTER["check_chain"](rows, start)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--inspect", action="store_true", help="also prove and finalize one inspection per seed")
    parser.add_argument("--generated", action="store_true", help="drive inspection with the generated SDK client")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true")
    with tempfile.TemporaryDirectory(dir=base, prefix="initializer-finality.") as directory:
        work = Path(directory)
        compiler = prepare(work, env, inspect=args.inspect, generated=args.generated)
        if args.preflight:
            return
        report = settle(work, env, compiler, inspect=args.inspect, generated=args.generated)
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    main()
