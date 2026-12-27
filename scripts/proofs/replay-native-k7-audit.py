#!/usr/bin/env python3
"""Compare fresh native K9 recoveries on separate disposable development ledgers.

Source scripts/noctium-dev-env.sh, set NOCTIUM_REPLAY_PARAMETERS to the trusted
funding cache, then run this script. --preflight builds without starting a ledger.
Any other call needs the signed source part of the ScalarWitness review.
--swift adds macOS ARM64 and --android adds an Android ARM64 emulator. The
optional hosts reload after an acknowledged submit by default. Add
--drop-package-submit with both hosts to discard each call submit reply.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TESTS = ROOT / "sdk/typescript/test"
sys.path.insert(0, str(TESTS))
try:
    import scalar_review
finally:
    sys.path.remove(str(TESTS))

CPP = runpy.run_path(str(Path(__file__).with_name("replay-cpp-scalar-recovery.py")))
CHAIN = CPP["BOUNDED"]
FINALITY = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-finality.py")))
SELECTOR = "rust_typed_witness_k7_finalizes_and_commits"
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
ENTRYPOINT = "TypedWitness.ScalarWitness.claim"
MANIFEST = CPP["FIXTURE"]["MANIFEST"]
CIRCUIT = CPP["FIXTURE"]["CIRCUIT"]
IMPACT = CPP["FIXTURE"]["PLAN"]
CONTROL = CPP["FIXTURE"]["CONTROL"]
SRS = FINALITY["SRS"]
STATE_BYTES = FINALITY["STATE_BYTES"]
PARAMETERS = {f"bls_midnight_2p{k}": pin for k, pin in CPP["ESCROW"]["SRS"].items()}
PARAMETERS |= CPP["ESCROW"]["DUST"]
COMMON = dict(profile=PROFILE, entrypoint=ENTRYPOINT, k=9, manifestSha256=MANIFEST,
              parametersSha256=SRS, circuitSha256=CIRCUIT)
MAX_DUST = str(10**22)
CALLBACKS = ["cache", "cache", "lookup", "cache", "lookup"]
BASE = ("rust", "cpp")
OPTIONAL = {"swift": "macOS arm64", "android": "AOSP Android 35 ARM64 emulator"}


def require(condition, stage):
    if not condition:
        raise ValueError(f"unexpected scalar witness {stage}")


def project(report, call_key="call"):
    """Validate the two full native receipts before selecting the auditor's closed schema."""
    fields = FINALITY["FIELDS"]
    pair = {}
    intents = set()
    for key, source in (("deployment", "deployment"), ("call", call_key)):
        row = report[source]
        require(type(row) is dict and row.keys() == fields | {"intentId", "contractStateBytes"},
                "native receipt fields")
        require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == STATE_BYTES,
                "canonical state size")
        intent = row["intentId"]
        require(type(intent) is str and re.fullmatch("[0-9a-f]{64}", intent) and intent not in intents,
                "intent identity")
        intents.add(intent)
        pair[key] = {field: row[field] for field in fields}
    return FINALITY["validate"](pair)


def host_pair(host, report, *, drop_package_submit=False):
    if host in OPTIONAL:
        # Package-specific runners enforce the test selector and recovery checks.
        fields = {"deployment", "call"}
        if drop_package_submit:
            fields.update(("submitReplyDiscarded", "callSubmitDispatches"))
            require(type(report) is dict and report.get("submitReplyDiscarded") is True and
                    type(report.get("callSubmitDispatches")) is int and report["callSubmitDispatches"] == 1,
                    "package submit loss")
        require(type(report) is dict and set(report) == fields, "mobile receipts")
        return project(report)
    require(type(report) is dict and all(type(report.get(k)) is type(v) and report[k] == v
                                          for k, v in COMMON.items()), "operation")
    pair = project(report, "receipt" if host == "rust" else "call")
    call = pair["call"]
    if host == "rust":
        require(report["providerCalls"] == CALLBACKS and report["impactSha256"] == IMPACT
                and report["witnessControlSha256"] == CONTROL and report["genesis"] == FINALITY["GENESIS"],
                "Rust corpus")
        recovery = report["recovery"]
        require(recovery["boundary"] == "clientDroppedBeforeSubmitAck" and recovery["journalReloaded"] is True
                and type(recovery["broadcasts"]) is int and recovery["broadcasts"] == 1
                and recovery["submittedSha256"] == recovery["recoveredSha256"] == call["transactionId"],
                "Rust recovery")
        require(report.get("approvalDenied") is True, "Rust signing refusal")
        require(report.get("maxDust") == MAX_DUST, "Rust fee limit")
        require(report["privateCommitAfterFinality"] is True and type(report["privateCommits"]) is int
                and report["privateCommits"] == 1 and report["privateRevision"] == "r2"
                and report["privateValue"] == report["sourceResult"] == "14"
                and report["exactState"] == {"bytes": STATE_BYTES, "sha256": call["contractStateSha256"]},
                "Rust effects")
    elif host == "cpp":
        require(type(report["abiVersion"]) is int and report["abiVersion"] == 1
                and report["contractAddress"] == call["contractAddress"]
                and report["recoveredTransactionId"] == call["transactionId"]
                and type(report["providerCallCount"]) is int and report["providerCallCount"] == len(CALLBACKS)
                and all(report[key] is True for key in
                        ("recoveredAfterLostAck", "sameTransactionBytes", "sourcePrivateValueMatched")),
                "C++ recovery")
    else:
        raise ValueError("unknown native host")
    return pair


def distinct(pairs):
    require(set(BASE) <= set(pairs) <= set(BASE) | OPTIONAL.keys(), "host coverage")
    for key in ("transactionId", "extrinsicHash"):
        require(len({row[key] for pair in pairs.values() for row in pair.values()}) == 2 * len(pairs),
                "independent transactions")
    require(len({pair["call"]["contractAddress"] for pair in pairs.values()}) == len(pairs),
            "independent contracts")


def audit(runners, auditor, srs, *, drop_package_submit=False):
    require(type(drop_package_submit) is bool, "audit package recovery flag")
    require(not drop_package_submit or OPTIONAL.keys() <= runners.keys(), "audit package recovery selection")
    # Each chain is still running for the separate verifier and its public RPC reads.
    starts, pairs = {}, {}
    require(set(BASE) <= set(runners) <= set(BASE) | OPTIONAL.keys(), "runner selection")
    for host in (*BASE, *OPTIONAL):
        if host not in runners:
            continue
        print(f"Starting {host} ledger", file=sys.stderr, flush=True)
        with CHAIN["disposable_node"](f"noctium-k7-{host}-") as endpoint:
            start = FINALITY["capture_start"](endpoint)
            print(f"Running {host} recovery", file=sys.stderr, flush=True)
            pair = host_pair(host, runners[host](endpoint), drop_package_submit=drop_package_submit)
            print(f"Verifying {host} receipts", file=sys.stderr, flush=True)
            pairs[host] = FINALITY["verify"](endpoint, pair, auditor, srs, start=start)
            starts[host] = start
    distinct(pairs)
    if len(pairs) > len(BASE):
        # Keep lost submission acknowledgements and normal submit+reload separate.
        recovery = {
            key: dict(boundary="lostSubmitAcknowledgement", callbacks=len(CALLBACKS))
            for key in BASE
        }
        for key in OPTIONAL.keys() & pairs.keys():
            recovery[key] = dict(platform=OPTIONAL[key], seedless=True, boundary="acknowledgedSubmit")
            if drop_package_submit:
                recovery[key].update(boundary="lostSubmitAcknowledgement", callSubmitDispatches=1)
        return dict(starts=starts, receipts=pairs, recovery=recovery, recoveredSameTransaction=True,
                    privateValueMatchedAfterFinality=True)
    return dict(starts=starts, receipts=pairs, callbacksPerHost=len(CALLBACKS),
                recoveredSameTransactionAfterLostAcknowledgement=True, privateValueMatchedAfterFinality=True)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verified_bundle():
    bundle = Path(os.environ.get("NOCTIUM_TYPED_WITNESS_BUNDLE",
                                 CPP["BUNDLE"])).resolve()
    require(bundle.is_dir(), f"bundle: {bundle} is missing. Set NOCTIUM_TYPED_WITNESS_BUNDLE to the scalar bundle")
    require(digest(bundle / "manifest.json") == MANIFEST, "manifest")
    manifest = json.loads((bundle / "manifest.json").read_bytes(), object_pairs_hook=FINALITY["unique"])
    for entry in manifest["entries"]:
        require(digest(bundle / entry["path"]) == entry["sha256"], "bundle payload")
    entries = {entry["role"]: entry["sha256"] for entry in manifest["entries"]}
    for role, pin in (("circuit", CIRCUIT), ("plan", IMPACT), ("witnessControl", CONTROL)):
        require(entries[role] == pin, f"{role} pin")
    return bundle


def parameters(names=None):
    """Check every named parameter file before a build. Return its directory and digests."""
    source = Path(os.environ.get("NOCTIUM_REPLAY_PARAMETERS", ""))
    require(source.is_absolute() and source.is_dir(),
            "parameters: set NOCTIUM_REPLAY_PARAMETERS to an existing absolute path")
    pins = {name: PARAMETERS[name] for name in names or PARAMETERS}
    problems = [f"{name} (SHA-256 {pin}) is " + ("different" if (source / name).is_file() else "missing")
                for name, pin in pins.items()
                if not (source / name).is_file() or digest(source / name) != pin]
    require(not problems, f"parameters in {source}: " + ", ".join(problems))
    return source.resolve(), pins


def prepare_inputs(work, names=None):
    source, pins = parameters(names)
    bundle = verified_bundle()
    params = work / "params"
    for name, pin in pins.items():
        data = (source / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == pin, "proof parameters")
        target = params / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    return bundle, params


def build(target, command, kind, name):
    result = subprocess.run(
        ["cargo", "+1.100.0", command, "--offline", "--locked", "--manifest-path", "runtime/Cargo.toml",
         "--features", "localnet", "--message-format=json",
         f"--{kind}", name, *(["--no-run"] if command == "test" else [])],
        env=dict(os.environ, CARGO_TARGET_DIR=str(target)), cwd=ROOT, timeout=1200, check=True,
        capture_output=True)
    rows = (json.loads(line) for line in result.stdout.splitlines())
    executables = [Path(row["executable"]) for row in rows if row.get("executable")
                    and row["target"]["name"] == name and kind in row["target"]["kind"]]
    require(len(executables) == 1, "executable count")
    executable = executables[0]
    require(executable.resolve(strict=True).is_relative_to(target), "isolated build")
    return executable


def rust_report(output):
    lines = output.splitlines()
    require(lines.count(f"test {SELECTOR} ... ok".encode()) == 1, "Rust selector")
    reports = [json.loads(line, object_pairs_hook=FINALITY["unique"]) for line in lines if line.startswith(b"{")]
    require(len(reports) == 1, "Rust report count")
    return reports[0]


def prepare_optional(work, bundle, params, selected, binaries, *, drop_package_submit=False):
    runners = {}
    require(set(selected) <= OPTIONAL.keys(), "optional selection")
    for host in OPTIONAL:
        if host not in selected:
            continue
        root = work / host
        root.mkdir()
        module = runpy.run_path(str(Path(__file__).with_name(f"native_k7_{host}.py")))
        print(f"Preparing {host} package", file=sys.stderr, flush=True)
        mode = "prepare_lost_submit" if drop_package_submit else "prepare"
        run, files = module[mode](root, bundle, params)
        if drop_package_submit:
            expected = {"swift": {"swiftLossRuntime", "swiftLossTests"},
                        "android": {"androidLossAar", "androidLossApk"}}
            require(set(files) == expected[host], "package loss binaries")
        require(callable(run) and files and all(name.startswith(host) and name not in binaries
                                                and path.is_file() for name, path in files.items()),
                "optional binaries")
        binaries.update(files)
        runners[host] = run
    require(set(runners) == set(selected), "optional coverage")
    return runners


def replay(work, preflight, selected=(), *, drop_package_submit=False):
    require(type(drop_package_submit) is bool, "replay package recovery flag")
    require(not drop_package_submit or set(selected) == OPTIONAL.keys(), "replay package recovery selection")
    bundle, params = prepare_inputs(work)
    print("Preparing native runners and receipt auditor", file=sys.stderr, flush=True)
    target = work / "cargo"
    auditor = build(target, "build", "example", "sdk_scalar_receipt_audit")
    rust = build(target, "test", "test", "typed_witness_localnet")
    cpp = work / "cpp"
    cpp.mkdir()
    run_cpp = CPP["prepare"](cpp, bundle=bundle, parameter_cache=params, target_dir=target)
    binaries = {"rust": rust, "cpp": cpp / "host", "auditor": auditor,
                "runtime": cpp / "runtime" / CPP["LIBRARY"]}
    optional = prepare_optional(work, bundle, params, selected, binaries, drop_package_submit=drop_package_submit)
    pins = {key: digest(path) for key, path in binaries.items()}
    summary = dict(COMMON, impactSha256=IMPACT, witnessControlSha256=CONTROL,
                   genesis=CHAIN["GENESIS"], binaries=pins, preflightOnly=preflight)
    if preflight:
        return summary
    summary["sourceReviewSha256"] = scalar_review.reviewed_sources()
    journal = work / "rust-journal"
    journal.mkdir(mode=0o700)

    def run_rust(endpoint):
        env = dict(os.environ, NOCTIUM_TYPED_WITNESS_BUNDLE=str(bundle),
                   NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256=MANIFEST, NOCTIUM_TYPED_WITNESS_NODE=endpoint,
                   NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE=str(params), NOCTIUM_TYPED_WITNESS_JOURNAL=str(journal))
        # The Rust selector's raw stdout contains private state. Never forward diagnostics.
        result = subprocess.run([rust, "--ignored", "--exact", SELECTOR, "--nocapture", "--color", "never"],
                                cwd=ROOT, env=env, timeout=480, capture_output=True, check=True)
        return rust_report(result.stdout)

    verified = audit({"rust": run_rust, "cpp": run_cpp, **optional}, auditor, params / "bls_midnight_2p9",
                     drop_package_submit=drop_package_submit)
    require(pins == {key: digest(path) for key, path in binaries.items()}, "build stability")
    return summary | verified


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--preflight", action="store_true", help="only verify inputs and build local executables")
    for host, platform in OPTIONAL.items():
        parser.add_argument("--" + host, action="store_true", help="also require " + platform)
    parser.add_argument("--drop-package-submit", action="store_true",
                        help="require both package tests to drop the only call submit reply")
    args = parser.parse_args()
    if args.drop_package_submit and not (args.swift and args.android):
        parser.error("--drop-package-submit requires --swift and --android")
    selected = [host for host in OPTIONAL if getattr(args, host)]
    try:  # Later errors can hold private output. These name public files only.
        parameters()
        verified_bundle()
        if not args.preflight:
            scalar_review.reviewed_sources()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    signal.signal(signal.SIGTERM, CPP["terminate"])
    os.umask(0o077)
    for key in ("CARGO_BUILD_BUILD_DIR", "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH",
                "DYLD_INSERT_LIBRARIES", "LD_LIBRARY_PATH", "LD_PRELOAD"):
        os.environ.pop(key, None)
    os.environ.update(CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="native-k7.", dir=scratch) as directory:
        print(json.dumps(replay(Path(directory), args.preflight, selected,
                                drop_package_submit=args.drop_package_submit), sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError, TypeError, subprocess.SubprocessError):
        sys.exit("Native K9 build or public audit failed")
