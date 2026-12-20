#!/usr/bin/env python3
"""Fund and audit the three pinned ConstructorPreflight deployments on one new Ledger 9 node."""
import argparse
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COUNTER = runpy.run_path(str(HERE / "replay-private-counter-finality.py"))
AUDIT = COUNTER["AUDIT"]
BUILDER = runpy.run_path(str(HERE / "check-sdk-initializer-deployment.py"))
DEPLOYMENTS = ROOT / "docs/development/sdk-initializer-deployment.json"
DEPLOYMENT_PIN = "ffc55858ec8e59f4fa09769cf59b9414cc3936a422d0d3e041dda25ebcb9c7bc"
CARGO = ["cargo", "+1.100.0", "test", "--locked", "--offline",
         "--manifest-path", "runtime/Cargo.toml", "--no-default-features",
         "--features", "localnet,zkir-321", "--test", "sdk_initializer_finality"]
CASE = "sdk_initializer_funded_finality"
# Tagged ContractState bytes decoded from the three pinned deploy actions before funding.
STATES = {
    "0": (1520, "30a8f43684efad1a13025e34b946662517dfce74bb34580a617894a2b0a1bad6"),
    "19": (1528, "e9ca3441bea7869e2452de89c235eab69f93403587a8bc0d91cf631cfa401a27"),
    "65535": (1532, "8a28474157238a02bfcb01d2cda57d8b4043011e9b84681a62f4e1dde574ef17"),
}


def require(condition, stage):
    if not condition:
        raise ValueError("unexpected initializer " + stage)


def pinned_actions():
    raw = DEPLOYMENTS.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DEPLOYMENT_PIN, "deployment evidence")
    return json.loads(raw)["taggedDeployActions"]


def validate(report):
    require(type(report) is dict and set(report) ==
            {"operation", "deploymentEvidenceSha256", "genesis", "releaseCredit", "start", "deployments"}
            and report["operation"] == "ConstructorPreflight.constructor"
            and report["deploymentEvidenceSha256"] == DEPLOYMENT_PIN
            and report["genesis"] == AUDIT["GENESIS"] and report["releaseCredit"] is False, "identity")
    start = report["start"]
    previous = AUDIT["start_height"](start)
    entries = report["deployments"]
    cases = pinned_actions()["cases"]
    require(type(entries) is list, "deployment list")
    rows = []
    for entry, case in zip(entries, cases, strict=True):
        require(type(entry) is dict and set(entry) == {"seedValue", "receipt"}
                and entry["seedValue"] == case["seedValue"], "seed")
        row = entry["receipt"]
        require(type(row) is dict and set(row) == AUDIT["FIELDS"] | {"contractStateBytes"}
                and row["contractAddress"] == case["contractAddress"], "deployment")
        size, state = STATES[case["seedValue"]]
        require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == size, "state size")
        AUDIT["validate_row"]({key: row[key] for key in AUDIT["FIELDS"]}, "Deploy", state)
        require(previous < int(row["height"]) and
                {start["blockHash"], AUDIT["GENESIS"]}.isdisjoint({row["blockHash"], row["finalizedHash"]}),
                "deployment order")
        previous = int(row["finalizedHeight"])
        rows.append(row)
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
    return rows


def prepare(work, env):
    cache = Path(env.get("NOCTIUM_CHECKOUT", ROOT))
    env.setdefault("CARGO_TARGET_DIR", str(cache / "runtime/target"))
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    srs = cache / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p7"
    assets = work / "assets"
    subprocess.run(["bash", HERE / "build-sdk-initializer-finality.sh", assets, srs],
                   cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE, timeout=1200)
    actions = assets / "initializer-deployment/deploy-actions"
    env["NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS"] = str(actions)
    run_test("sdk_initializer_action_preflight", env)


def run_test(name, env):
    result = subprocess.run([*CARGO, name, "--", "--exact", "--ignored", "--nocapture",
                             "--format", "pretty", "--color", "never"],
                            cwd=ROOT, env=env, check=True, text=True, stdout=subprocess.PIPE, timeout=1200)
    require(result.stdout.splitlines().count(f"test {name} ... ok") == 1, "Rust test selection")


def settle(work, env):
    actions = work / "assets/initializer-deployment/deploy-actions"
    require(BUILDER["check_deploy_actions"](actions) == pinned_actions(), "deploy actions")
    evidence = work / "deployments.json"
    env.update(NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS=str(actions),
               NOCTIUM_CONSTRUCTOR_FINALITY=str(evidence),
               NOCTIUM_CONSTRUCTOR_DUST_CACHE=str(work / "params"))
    with COUNTER["CHAIN"]["disposable_node"]("noctium-initializer-", separate_relay_bridge=True) as url:
        start = AUDIT["capture_start"](url)
        env["NOCTIUM_CONSTRUCTOR_NODE"] = url
        run_test(CASE, env)
        report = {"operation": "ConstructorPreflight.constructor", "deploymentEvidenceSha256": DEPLOYMENT_PIN,
                  "genesis": AUDIT["GENESIS"], "releaseCredit": False, "start": start,
                  "deployments": json.loads(evidence.read_bytes(), object_pairs_hook=AUDIT["unique"])}
        rows = validate(report)
        COUNTER["check_chain"](rows, start)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true")
    with tempfile.TemporaryDirectory(dir=base, prefix="initializer-finality.") as directory:
        work = Path(directory)
        prepare(work, env)
        if args.preflight:
            return
        report = settle(work, env)
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    main()
