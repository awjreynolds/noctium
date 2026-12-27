#!/usr/bin/env python3
"""Deploy the three reviewed pair bundles on a fresh, isolated Ledger 10 node."""
import argparse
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
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
INIT = runpy.run_path(str(HERE / "replay-sdk-initializer-finality.py"))
COUNTER, AUDIT = INIT["COUNTER"], INIT["AUDIT"]
IDENTITY = INIT["IDENTITY"]
SDK = INIT["BUILDER"]["REGISTRY"]
require, digest = SDK["require"], SDK["digest"]
CASE = "localnet::tests::sdk_pair_deployment::sdk_pair_deployed_identity"
COMPOSE = "localnet::tests::sdk_pair_deployment::sdk_pair_funded_composition"
RESUME = "localnet::tests::sdk_pair_deployment::sdk_pair_resume_callee"
COLD_AUDIT = "localnet::tests::sdk_pair_deployment::sdk_pair_state_audit"
JOURNAL_ENV = "NOCTIUM_SDK_PAIR_JOURNAL"
RESTART_ENV = "NOCTIUM_SDK_PAIR_RESTART"
EVIDENCE_ENV = "NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE"
RECOVERY = {
    "boundary": "calleeAccepted", "lostCasReply": True, "privateCommits": 1, "terminalExchanges": 0,
}
INTERRUPTED = {**RECOVERY, "writerExit": "SIGKILL", "checkpoint": "afterCasSyncBeforeReply"}
PREFLIGHT = "localnet::tests::sdk_pair_deployment::sdk_pair_deployment_bundle_preflight"
CARGO = [*INIT["CARGO"][:-2], "--lib"]
HEADER = {
    "schemaVersion": 1, "profile": "midnight-ledger-10-zkir-4.0.0-rc.2",
    "genesis": AUDIT["GENESIS"], "networkId": "undeployed", "releaseCredit": False,
    "runtimeCodeFingerprint": CHAIN["RUNTIME"]["code"],
    "runtimeMetadataFingerprint": CHAIN["RUNTIME"]["metadata"],
}
# Bundle manifest and installed V3 verifier for each reviewed operation.
PINS = {
    "TypedWitness.PairWitness.claim": (
        "026d5bca4da503a689518ca897c2e63cc007d60ffa0b71d50da2c78897d14c99",
        "88e32ef60dfa70767f56528cbe9ea659b4a9e8aeaf93c81ccde9e8e703da1abe"),
    "TypedWitness.PairCallArguments.claim": (
        "b3d86a823db85b9d52dfc76bb1140c41c5ebf707b44b3cd25f2ccb4656e327eb",
        "3bc10c07d8b3a3156ac39d6b291888549e825a4c874f0feffc91cf213452bca3"),
    "TypedWitness.PairCaller.forward": (
        "1aece0bd16f237e039832a5dc23b69b7c03db2687cc37ea4e329036ed8565e70",
        "265bfa262023386eadac0a04662b70a84cf4a2289fbc890667f835966eff0369"),
}


def load(path):
    return SDK["ART"]["strict_json"](path.read_bytes(), path.name)


def check_config(path):
    config = load(path)
    require(set(config) == set(PINS), "wrong pair bundle inventory")
    for op, (manifest, verifier) in PINS.items():
        item = config[op]
        require(set(item) == {"bundle", "manifestSha256"} and item["manifestSha256"] == manifest,
                "wrong pair manifest")
        bundle = Path(item["bundle"])
        require(bundle.is_absolute() and not bundle.is_symlink(), "wrong bundle path")
        for name, pin in (("manifest.json", manifest), ("keys/entrypoint.verifier", verifier)):
            require(digest(SDK["ART"]["safe_artifact"](bundle, name, "pair bundle")[1]) == pin,
                    f"changed {op} {name}")
    return config


def validate(report, source, *, composed=False):
    extra = {"call", "callee", "result"} if composed else set()
    IDENTITY["check_compiler"](report)
    require(set(report) == set(HEADER) | {"start", "compilerDigest", "deployments", "registrySha256"} | extra
            and all(type(report[k]) is type(v) and report[k] == v for k, v in HEADER.items())
            and report["registrySha256"] == SDK["registry_pin"], "wrong pair deployment network or profile")
    start = report["start"]
    previous = AUDIT["start_height"](start)
    rows = []
    operations = list(PINS)[1:] if composed else list(PINS)
    require(type(report["deployments"]) is list, "pair deployment list")
    require(len(report["deployments"]) == len(operations), "pair deployment count")
    for operation, entry in zip(operations, report["deployments"], strict=True):
        manifest, verifier = PINS[operation]
        contract, name = operation.rsplit(".", 1)
        expected = {
            "operation": operation, "contractName": contract, "entrypoint": name,
            "manifestSha256": manifest, "compilerManifestSha256": source["manifestSha256"],
            "sourceSha256": source["sourceSha256"], "circuitSha256": source["files"][operation + ".zkir"],
            "planSha256": source["files"][operation + ".impact.json"],
            "verifierKeySha256": verifier, "installedVerifierSha256": verifier,
            "state": {"total": "0"} if name == "claim" else {"route": rows[-1]["contractAddress"]},
        }
        require(set(entry) == set(expected) | {"receipt"} and all(entry[k] == v for k, v in expected.items()),
                f"wrong deployed operation, state or key for {operation}")
        row = entry["receipt"]
        require(set(row) == AUDIT["FIELDS"] | {"contractStateBytes", "intentId"}
                and type(row["contractStateBytes"]) is int and row["contractStateBytes"] > 0
                and COUNTER["digest"](row["intentId"]), "unexpected deployment receipt")
        AUDIT["validate_row"]({key: row[key] for key in AUDIT["FIELDS"]}, "Deploy", row["contractStateSha256"])
        require(previous < int(row["height"]) and
                {start["blockHash"], AUDIT["GENESIS"]}.isdisjoint({row["blockHash"], row["finalizedHash"]}),
                "deployment order")
        previous = int(row["finalizedHeight"])
        rows.append(row)
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
        require(first["contractAddress"] != second["contractAddress"] and first["intentId"] != second["intentId"],
                "reused deployment address or intent")
    if composed:
        return check_composition(rows, report)
    return rows


def check_recovered(report, expected, validate_included):
    recovery = report.get("recovery")
    require(isinstance(recovery, dict) and set(recovery) == set(expected)
            and all(type(recovery[key]) is type(value) and recovery[key] == value
                    for key, value in expected.items()), "wrong pair recovery summary")
    included = {key: value for key, value in report.items() if key not in ("inclusionAudit", "recovery")}
    rows = validate_included(included)
    require(report.get("inclusionAudit") == inclusion_audit(SDK["encoded"](included)),
            "the separate reader did not confirm this composed call")
    return rows


def validate_recovered(report, source, *, interrupted=False):
    return check_recovered(report, INTERRUPTED if interrupted else RECOVERY,
                           lambda included: validate(included, source, composed=True))


def check_composition(rows, report):
    arguments, caller = rows
    call, callee = report["call"], report["callee"]
    require(set(call) == set(caller) and call["contractAddress"] == caller["contractAddress"]
            and type(call["contractStateBytes"]) is int
            and call["contractStateBytes"] == caller["contractStateBytes"]
            and COUNTER["digest"](call["intentId"]), "unexpected primary call receipt")
    AUDIT["validate_row"]({k: call[k] for k in AUDIT["FIELDS"]}, "Call", caller["contractStateSha256"])
    require(int(call["height"]) > int(caller["finalizedHeight"])
            and {call["blockHash"], call["finalizedHash"]}.isdisjoint(
                {report["start"]["blockHash"], AUDIT["GENESIS"]}), "unexpected composition height")
    for deploy in rows:
        AUDIT["distinct_receipts"](deploy, call)
        require(deploy["intentId"] != call["intentId"], "reused deployment intent")
    require(set(callee) == {"contractAddress", "contractStateBytes", "contractStateSha256"}
            and callee["contractAddress"] == arguments["contractAddress"]
            and type(callee["contractStateBytes"]) is int and callee["contractStateBytes"] > 0
            and COUNTER["digest"](callee["contractStateSha256"])
            and callee["contractStateSha256"] not in {row["contractStateSha256"] for row in rows}
            and report["result"] == {"total": "14", "route": arguments["contractAddress"]},
            "unexpected composed call successor")
    # One transaction affects two contracts. Verify both snapshots at the same inclusion.
    return [*rows, call, {**call, **callee}]


def run_case(case, env):
    private = case in (COMPOSE, RESUME)
    options = {"stderr": subprocess.DEVNULL} if private else {}
    try:
        result = subprocess.run(
            [*CARGO, case, "--", "--exact", "--ignored", "--nocapture", "--color", "never"],
            cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE,
            text=True, timeout=1200, **options)
    except (OSError, subprocess.SubprocessError, UnicodeError):
        if private:
            raise ValueError(f"{case.rsplit('::', 1)[-1]} failed") from None
        raise
    require(result.stdout.splitlines().count(f"test {case} ... ok") == 1, "wrong Rust test selection")


def inclusion_audit(confirmed):
    """Name the separate reader and the exact bytes that it compared with the node."""
    return {"case": COLD_AUDIT, "inclusionSha256": digest(confirmed)}


def cold_audit(work, env, report):
    # Give the observer exactly the parsed submission evidence, independent
    # of any later changes to the submitter's output file.
    path = work / "public-inclusion.json"
    path.write_bytes(SDK["encoded"](report))
    run_case(COLD_AUDIT, {**env, EVIDENCE_ENV: str(path)})
    return path


def confirm_snapshot(path, expected):
    try:
        matches = not path.is_symlink() and path.read_bytes() == expected
    except OSError:
        matches = False
    require(matches, "changed cold-audited pair evidence")


def restart_binary(env):
    # Launch the writer directly so the parent never signals Cargo.
    build = subprocess.run([*CARGO, "--no-run", "--message-format=json"], env=env,
                           cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    candidates = [Path(row["executable"]) for row in map(json.loads, build.stdout.splitlines())
                  if row.get("reason") == "compiler-artifact" and row.get("executable")
                  and row["profile"]["test"] is True and row["target"]["name"] == "noctium_runtime"
                  and Path(row["manifest_path"]) == ROOT / "runtime/Cargo.toml"]
    require(len(candidates) == 1, "expected one runtime test binary")
    binary = candidates[0]
    require(binary.is_absolute() and binary.is_file() and not binary.is_symlink()
            and os.access(binary, os.X_OK), "missing runtime test executable")
    return binary


def interrupt_writer(binary, env):
    driver = runpy.run_path(str(HERE / "pair-cas-interruption.py"))
    driver["interrupt"](binary, RESUME, env)


def resume_callee(path, env, report, binary=None):
    expected = SDK["encoded"](report)
    restart = {**env, EVIDENCE_ENV: str(path)}
    stages = ("drop-cas", "commit", "terminal")
    if binary is not None:
        confirm_snapshot(path, expected)
        interrupt_writer(binary, {**restart, RESTART_ENV: "kill-cas"})
        stages = ("commit", "terminal")
    for stage in stages:
        confirm_snapshot(path, expected)
        run_case(RESUME, {**restart, RESTART_ENV: stage})
    confirm_snapshot(path, expected)


def run(work, config, registry, env, preflight, *, composed=False, interrupted=False):
    require(not interrupted or composed, "writer interruption requires a composed call")
    env = {key: value for key, value in env.items() if key not in (JOURNAL_ENV, RESTART_ENV)}
    raw = registry.read_bytes()
    require(digest(raw) == SDK["registry_pin"], "unexpected SDK registry")
    source = SDK["inventory"](json.loads(raw)["sources"], "source", "SDK source")["WitnessSource"]
    settings = check_config(config)
    compiler = IDENTITY["bundled_compiler"](
        ROOT, {operation: item["bundle"] for operation, item in settings.items()})
    staged = work / "config.json"
    staged.write_bytes(SDK["encoded"](settings))
    cache = Path(env.get("NOCTIUM_CHECKOUT", ROOT))
    USE_CHECKOUT_TARGET(ROOT, env)
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    env["NOCTIUM_SDK_PAIR_DEPLOY_CONFIG"] = str(staged)
    run_case(PREFLIGHT, env)
    if composed:
        run_case("localnet::tests::sdk_pair_deployment::sdk_pair_funded_witness_preflight", env)
    binary = restart_binary(env) if interrupted else None
    if preflight:
        return
    evidence = work / "deployments.json"
    if composed:
        journal = Path(tempfile.mkdtemp(dir=work.resolve(), prefix="callee-journal."))
        private_env = {JOURNAL_ENV: str(journal)}
    else:
        private_env = {}
    with COUNTER["CHAIN"]["disposable_node"]("noctium-sdk-pair-", separate_relay_bridge=True) as url:
        start = AUDIT["capture_start"](url)
        env.update(NOCTIUM_SDK_PAIR_DEPLOY_NODE=url, NOCTIUM_SDK_PAIR_DEPLOY_CACHE=str(work / "params"))
        env[EVIDENCE_ENV] = str(evidence)
        run_case(COMPOSE if composed else CASE, {**env, **private_env})
        report = load(evidence)
        extra = {"call", "callee", "result"} if composed else set()
        require(set(report) == set(HEADER) | {"deployments"} | extra, "unexpected pair evidence fields")
        report.update(start=start, compilerDigest=compiler, registrySha256=SDK["registry_pin"])
        rows = validate(report, source, composed=composed)
        COUNTER["check_chain"](rows, start)
        if composed:
            snapshot = cold_audit(work, env, report)
            resume_callee(snapshot, {**env, **private_env}, report, binary)
            report["inclusionAudit"] = inclusion_audit(snapshot.read_bytes())
            report["recovery"] = (INTERRUPTED if interrupted else RECOVERY).copy()
            validate_recovered(report, source, interrupted=interrupted)
        require(check_config(staged) == settings and registry.read_bytes() == raw, "changed replay inputs")
    return report


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("config", type=Path)
    parser.add_argument("registry", type=Path)
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--composed", action="store_true")
    parser.add_argument("--kill-after-cas", action="store_true",
                        help="interrupt the composed writer after durable CAS and before acknowledgement")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments", prefix="pair-finality.") as directory:
        result = run(Path(directory), args.config, args.registry, dict(os.environ, CARGO_NET_OFFLINE="true"),
                     args.preflight, composed=args.composed, interrupted=args.kill_after_cas)
    if result is not None:
        print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))
