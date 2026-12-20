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


def validate(report, *, inspect=False):
    require(type(report) is dict and set(report) ==
            {"operation", "deploymentEvidenceSha256", "genesis", "releaseCredit", "start", "deployments"}
            and report["operation"] == operation(inspect)
            and report["deploymentEvidenceSha256"] == DEPLOYMENT_PIN
            and report["genesis"] == AUDIT["GENESIS"] and report["releaseCredit"] is False, "identity")
    start = report["start"]
    previous = AUDIT["start_height"](start)
    entries = report["deployments"]
    cases = pinned_actions()["cases"]
    require(type(entries) is list, "deployment list")
    rows = []
    events = {"receipt": ("Deploy", STATES)}
    if inspect:
        events["call"] = ("Call", SPENT)
    for entry, case in zip(entries, cases, strict=True):
        require(type(entry) is dict and set(entry) == {"seedValue", *events}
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
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
    return rows


def prepare(work, env, *, inspect=False):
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
    if inspect:
        env.update(NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=str(assets / "ctor"),
                   NOCTIUM_CONSTRUCTOR_PROOF_SRS=str(srs))
        run_test("sdk_inspection_preflight", env)


def run_test(name, env):
    result = subprocess.run([*CARGO, name, "--", "--exact", "--ignored", "--nocapture",
                             "--format", "pretty", "--color", "never"],
                            cwd=ROOT, env=env, check=True, text=True, stdout=subprocess.PIPE, timeout=1200)
    require(result.stdout.splitlines().count(f"test {name} ... ok") == 1, "Rust test selection")


def settle(work, env, *, inspect=False):
    actions = work / "assets/initializer-deployment/deploy-actions"
    require(BUILDER["check_deploy_actions"](actions) == pinned_actions(), "deploy actions")
    evidence = work / "deployments.json"
    env.update(NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS=str(actions),
               NOCTIUM_CONSTRUCTOR_FINALITY=str(evidence),
               NOCTIUM_CONSTRUCTOR_DUST_CACHE=str(work / "params"))
    with COUNTER["CHAIN"]["disposable_node"]("noctium-initializer-", separate_relay_bridge=True) as url:
        start = AUDIT["capture_start"](url)
        env["NOCTIUM_CONSTRUCTOR_NODE"] = url
        run_test("sdk_inspection_funded_finality" if inspect else CASE, env)
        report = {"operation": operation(inspect), "deploymentEvidenceSha256": DEPLOYMENT_PIN,
                  "genesis": AUDIT["GENESIS"], "releaseCredit": False, "start": start,
                  "deployments": json.loads(evidence.read_bytes(), object_pairs_hook=AUDIT["unique"])}
        rows = validate(report, inspect=inspect)
        COUNTER["check_chain"](rows, start)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--inspect", action="store_true", help="also prove and finalize one inspection per seed")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true")
    with tempfile.TemporaryDirectory(dir=base, prefix="initializer-finality.") as directory:
        work = Path(directory)
        prepare(work, env, inspect=args.inspect)
        if args.preflight:
            return
        report = settle(work, env, inspect=args.inspect)
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    main()
