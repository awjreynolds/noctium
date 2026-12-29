#!/usr/bin/env python3
"""Audit a local two-writer pair call on Ledger 10 outside SDK registry qualification."""
import argparse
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
PAIR = runpy.run_path(str(HERE / "replay-sdk-pair-finality.py"))
INTERRUPTER = runpy.run_path(str(HERE / "pair-cas-interruption.py"))
SDK, COUNTER, AUDIT, HEADER = (PAIR[key] for key in ("SDK", "COUNTER", "AUDIT", "HEADER"))
ART = SDK["ART"]
require, digest = PAIR["require"], PAIR["digest"]

MODULE = "localnet::tests::sdk_pair_deployment::"
PREFLIGHT = MODULE + "sdk_pair_dual_preflight"
COMPOSE = MODULE + "sdk_pair_funded_dual_composition"
RESUME = MODULE + "sdk_pair_resume_dual"
CONFIG_ENV = "NOCTIUM_SDK_PAIR_DEPLOY_CONFIG"
PRIVATE_CONFIG_ENV = "NOCTIUM_PRIVATE_PAIR_CONFIG"
NODE_ENV = "NOCTIUM_SDK_PAIR_DEPLOY_NODE"
CACHE_ENV = "NOCTIUM_SDK_PAIR_DEPLOY_CACHE"
JOURNAL_ENV = PAIR["JOURNAL_ENV"]
EVIDENCE_ENV = PAIR["EVIDENCE_ENV"]
STAGE_ENV = "NOCTIUM_SDK_PAIR_DUAL_STAGE"
STAGES = ("lost", "commit", "terminal")
CALLEE = "TypedWitness.PairCallArguments.claim"
CALLER = "TypedWitness.PairPrivateCaller.forward"
CALLER_MANIFEST = "b600245b81e7599ffc1c2ea73ecb8267ec8b1d5f626ea9128d75ccecf5ac009e"
RECOVERY = {
    "boundary": "callerCasSynced",
    "lostCasReply": True,
    "privateCommits": 2,
    "lostExchanges": 1,
    "commitExchanges": 2,
    "terminalExchanges": 0,
}
INTERRUPTED = {
    **RECOVERY, "writerExit": "SIGKILL", "checkpoint": "afterCallerCasSyncBeforeReply",
}
COMPOSE_FIELDS = set(HEADER) | {"deployments", "call", "callee", "result"}


def bundle_evidence(settings, manifest_pin, operation, source_file):
    require(set(settings) == {"bundle", "manifestSha256"}
            and settings["manifestSha256"] == manifest_pin, f"wrong {operation} bundle pin")
    bundle = Path(settings["bundle"])
    require(bundle.is_absolute() and not bundle.is_symlink(), f"wrong {operation} bundle path")
    raw = ART["safe_artifact"](bundle, "manifest.json", "bundle")[1]
    require(digest(raw) == manifest_pin, f"changed {operation} bundle manifest")
    manifest = ART["strict_json"](raw, "bundle manifest")
    entries = SDK["inventory"](manifest["entries"], "name", "bundle artifact")
    for entry in entries.values():
        path = entry["path"]
        content = ART["safe_artifact"](bundle, path, "bundle artifact")[1]
        require(len(content) == entry["size"] and digest(content) == entry["sha256"],
                f"changed {operation} bundle artifact {path}")
    contract, entrypoint = operation.rsplit(".", 1)
    return {
        "operation": operation, "contractName": contract, "entrypoint": entrypoint,
        "manifestSha256": manifest_pin, "compilerManifestSha256": entries["noctium.json"]["sha256"],
        "sourceSha256": entries[source_file]["sha256"],
        "circuitSha256": entries[operation + ".zkir"]["sha256"],
        "planSha256": entries[operation + ".impact.json"]["sha256"],
        "verifierKeySha256": entries["entrypoint.verifier"]["sha256"],
        "installedVerifierSha256": entries["entrypoint.verifier"]["sha256"],
    }


def deployment_evidence(config, private_config, source):
    settings = PAIR["check_config"](config)
    private = PAIR["load"](private_config)
    require(set(private) == {CALLER}, "wrong private pair bundle inventory")
    manifest, verifier = PAIR["PINS"][CALLEE]
    callee = bundle_evidence(settings[CALLEE], manifest, CALLEE, "contracts/WitnessSource.lean")
    require(callee["compilerManifestSha256"] == source["manifestSha256"]
            and callee["sourceSha256"] == source["sourceSha256"]
            and callee["circuitSha256"] == source["files"][CALLEE + ".zkir"]
            and callee["planSha256"] == source["files"][CALLEE + ".impact.json"]
            and callee["verifierKeySha256"] == verifier, "callee differs from pinned SDK fixture")
    caller = bundle_evidence(private[CALLER], CALLER_MANIFEST, CALLER, "tests/PairPrivateCaller.lean")
    return callee, caller


def validate(report, deployments):
    PAIR["IDENTITY"]["check_compiler"](report)
    require(set(report) == COMPOSE_FIELDS | {"start", "compilerDigest", "registrySha256"}
            and all(type(report[key]) is type(value) and report[key] == value
                    for key, value in HEADER.items())
            and report["registrySha256"] == SDK["registry_pin"], "wrong pair deployment network or profile")
    start = report["start"]
    previous = AUDIT["start_height"](start)
    entries = report["deployments"]
    require(type(entries) is list and len(entries) == 2, "expected two pair deployments")
    rows = []
    for entry, expected in zip(entries, deployments, strict=True):
        state = {"route": rows[-1]["contractAddress"]} if rows else {"total": "0"}
        require(type(entry) is dict and set(entry) == set(expected) | {"state", "receipt"}
                and all(entry[key] == value for key, value in expected.items())
                and entry["state"] == state, f"wrong deployed operation, state or key for {expected['operation']}")
        row = entry["receipt"]
        require(type(row) is dict and set(row) == AUDIT["FIELDS"] | {"contractStateBytes", "intentId"}
                and type(row["contractStateBytes"]) is int and row["contractStateBytes"] > 0
                and COUNTER["digest"](row["intentId"]), "unexpected deployment receipt")
        AUDIT["validate_row"]({key: row[key] for key in AUDIT["FIELDS"]}, "Deploy", row["contractStateSha256"])
        require(previous < int(row["height"])
                and {start["blockHash"], AUDIT["GENESIS"]}.isdisjoint({row["blockHash"], row["finalizedHash"]}),
                "deployment order")
        previous = int(row["finalizedHeight"])
        rows.append(row)
    first, second = rows
    AUDIT["distinct_receipts"](first, second)
    require(first["contractAddress"] != second["contractAddress"] and first["intentId"] != second["intentId"],
            "reused deployment address or intent")
    return PAIR["check_composition"](rows, report)


def validate_recovered(report, deployments, *, interrupted=False):
    return PAIR["check_recovered"](report, INTERRUPTED if interrupted else RECOVERY,
                                   lambda included: validate(included, deployments))


def run_case(case, env, *, marker=None):
    # The live writer and restart tests handle private state. Publish only their verified evidence.
    name = case.rsplit("::", 1)[-1]
    try:
        result = subprocess.run(
            [*PAIR["CARGO"], case, "--", "--exact", "--ignored", "--nocapture", "--color", "never"],
            cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            text=True, timeout=1200)
    except (OSError, subprocess.SubprocessError, UnicodeError):
        raise ValueError(f"{name} failed") from None
    lines = result.stdout.splitlines()
    require(lines.count(f"test {case} ... ok") == 1, f"wrong Rust test selection for {name}")
    if marker is not None:
        markers = [line for line in lines if line.startswith("NOCTIUM_SDK_PAIR_DUAL_")]
        require(markers == [marker], f"wrong restart marker for {env[STAGE_ENV]}")


def check_files(snapshots):
    for path, data in snapshots.items():
        require(not path.is_symlink() and path.is_file() and path.read_bytes() == data,
                f"changed replay input or evidence {path.name}")


def run(work, config, registry, private_config, env, preflight=False, *, interrupt_writer=False):
    stale = {NODE_ENV, CACHE_ENV, JOURNAL_ENV, EVIDENCE_ENV, STAGE_ENV, PAIR["RESTART_ENV"]}
    env = {key: value for key, value in env.items() if key not in stale}
    snapshots = {path: path.read_bytes() for path in (config, registry, private_config)}
    require(digest(snapshots[registry]) == SDK["registry_pin"], "unexpected SDK registry")
    record = ART["strict_json"](snapshots[registry], "SDK registry")
    source = SDK["inventory"](record["sources"], "source", "SDK source")["WitnessSource"]

    staged = work / "config.json"
    private_staged = work / "private-config.json"
    for destination, data in ((staged, snapshots[config]), (private_staged, snapshots[private_config])):
        destination.write_bytes(data)
        snapshots[destination] = data
    deployments = deployment_evidence(staged, private_staged, source)
    check_files(snapshots)
    identity = PAIR["IDENTITY"]
    for config_path in (staged, private_staged):
        settings = PAIR["load"](config_path)
        identity["bundled_compiler"](ROOT, {op: item["bundle"] for op, item in settings.items()})
    compiler = identity["compiler_digest"](ROOT, "HEAD", "contracts/WitnessSource.lean", "tests/PairPrivateCaller.lean")
    env.update({CONFIG_ENV: str(staged), PRIVATE_CONFIG_ENV: str(private_staged)})
    cache = Path(env.get("NOCTIUM_CHECKOUT", ROOT))
    USE_CHECKOUT_TARGET(ROOT, env)
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    PAIR["run_case"](PAIR["PREFLIGHT"], env)
    PAIR["run_case"](MODULE + "sdk_pair_funded_witness_preflight", env)
    run_case(PREFLIGHT, env)
    check_files(snapshots)
    require(deployment_evidence(staged, private_staged, source) == deployments, "changed pair bundles")
    binary = PAIR["restart_binary"](env) if interrupt_writer else None
    if preflight:
        return None

    evidence = work / "deployments.json"
    journal = work / "journal"
    journal.mkdir(mode=0o700)
    with COUNTER["CHAIN"]["disposable_node"]("noctium-private-pair-", separate_relay_bridge=True) as url:
        start = AUDIT["capture_start"](url)
        env.update({NODE_ENV: url, CACHE_ENV: str(work / "params"), JOURNAL_ENV: str(journal),
                    EVIDENCE_ENV: str(evidence)})
        run_case(COMPOSE, env)
        snapshots[evidence] = evidence.read_bytes()
        report = ART["strict_json"](snapshots[evidence], "pair deployment evidence")
        require(set(report) == COMPOSE_FIELDS, "unexpected pair evidence fields")
        report.update(start=start, compilerDigest=compiler, registrySha256=SDK["registry_pin"])
        rows = validate(report, deployments)
        COUNTER["check_chain"](rows, start)
        check_files(snapshots)
        audited_data = SDK["encoded"](report)
        audited = PAIR["cold_audit"](work, {key: value for key, value in env.items()
                                           if key != JOURNAL_ENV}, report)
        snapshots[audited] = audited_data
        recovery_env = {**env, EVIDENCE_ENV: str(audited)}
        stages = STAGES
        if binary is not None:
            check_files(snapshots)
            INTERRUPTER["interrupt"](binary, RESUME, {**recovery_env, STAGE_ENV: "kill"})
            stages = STAGES[1:]
        for stage in stages:
            check_files(snapshots)
            run_case(RESUME, {**recovery_env, STAGE_ENV: stage},
                     marker="NOCTIUM_SDK_PAIR_DUAL_" + stage.upper())
        check_files(snapshots)
        require(deployment_evidence(staged, private_staged, source) == deployments, "changed pair bundles")
    recovery = INTERRUPTED if interrupt_writer else RECOVERY
    result = {**report, "inclusionAudit": PAIR["inclusion_audit"](audited_data), "recovery": recovery.copy()}
    validate_recovered(result, deployments, interrupted=interrupt_writer)
    return result


def main():
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("config", type=Path)
    parser.add_argument("registry", type=Path)
    parser.add_argument("private_config", type=Path)
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--interrupt-writer", action="store_true",
                        help="kill the writer after durable caller CAS and before acknowledgement")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    try:
        with tempfile.TemporaryDirectory(dir=base, prefix="private-pair-finality.") as directory:
            report = run(Path(directory), args.config, args.registry, args.private_config,
                         dict(os.environ, CARGO_NET_OFFLINE="true"), args.preflight,
                         interrupt_writer=args.interrupt_writer)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
    if report is not None:
        print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
