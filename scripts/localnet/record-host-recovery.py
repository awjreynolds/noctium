"""Run one ScalarWitness bundle on the Rust and Chrome hosts, and record both recoveries.

Both hosts deploy, call and recover on the same disposable development ledger. The record holds
digests that this program measures itself, and it is written only when the node confirms every
transaction and state and `check-host-recovery.py` accepts the comparison.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
indexed = runpy.run_path(str(ROOT / "scripts/localnet/record-browser-indexer-state.py"))
live = indexed["live"]
ReplayError, digest = live["ReplayError"], live["replay"]["digest_path"]
recovery = runpy.run_path(str(ROOT / "scripts/localnet/check-host-recovery.py"))
PAGE = ROOT / "sdk/web/tests"
TSC = ROOT / "sdk/typescript/node_modules/.bin/tsc"
COMPILER = ROOT / ".lake/build/bin/noctium"
TARGET = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
WASM, HOST_PLAN = "noctium_witness_bg.wasm", "TypedWitness.scalarHost.control.json"
INPUTS = ROOT / "tests/fixtures/k7-rust-swift-corpus.json"
MAX_DUST = recovery["MAX_DUST"]
RUST_SOURCE = ROOT / "runtime/tests/typed_witness_localnet.rs"
RUST_TEST = "rust_typed_witness_k7_finalizes_and_commits"
CARGO = ("cargo", "+1.100.0", "test", "--locked", "--manifest-path", "runtime/Cargo.toml",
         "--features", "localnet", "--test", "typed_witness_localnet")
LIMITS = ("The hosts use separate contract addresses and transactions on one disposable "
          "development ledger. Each host declines one approval and commits twice with one private "
          "exchange. Rust drops its client before the acknowledgement and reopens its journal. The "
          "browser restarts its worker while the call is pending and refuses the finalized state "
          "with one changed bit.")


def bundle_identity(bundle):
    """Read the digests that both hosts must report from the files of the bundle itself."""
    manifest = json.loads((bundle / "manifest.json").read_bytes())
    files = {item["role"]: item for item in manifest["entries"]}
    for item in files.values():
        if digest(bundle / item["path"]) != item["sha256"]:
            raise ReplayError(f"the bundle file {item['path']} differs from its manifest")
    if manifest["profile"] != live["PROFILE"]:
        raise ReplayError(f"the bundle is for {manifest['profile']}")
    return {"k": recovery["key_size"]((bundle / files["verifierKey"]["path"]).read_bytes()),
            "manifestSha256": digest(bundle / "manifest.json"),
            "circuitSha256": files["circuit"]["sha256"], "impactSha256": files["plan"]["sha256"],
            "witnessControlSha256": files["witnessControl"]["sha256"],
            "verifierKeySha256": files["verifierKey"]["sha256"],
            "compilerDigest": manifest["compiler"]["sourceDigest"],
            "profile": manifest["profile"]}


def expected_words(host):
    """Name the value of each field that may hold text or a private result, for one host."""
    expected = json.loads(INPUTS.read_bytes())["inputs"]["expected"]
    decisions = {"brokerDecision": ("approve",), "declinedDecision": ("deny",),
                 "declinedBroadcasts": (0,), "privateCommitsBeforeFinality": (0,)}
    if host in ("browser", "fresh"):
        public = decisions | {"reason": ("finalized-state-mismatch",), "profile": (live["PROFILE"],),
                              "maxDust": (MAX_DUST,)}
        if host == "fresh":
            return public | {"entrypoint": (indexed["ENTRYPOINT"],)}
        return public | {"entrypoint": ("claim",), "result": (int(expected),)}
    return decisions | indexed["EVENTS"] | {
        "journalReloadCount": (1,),
        "entrypoint": (indexed["ENTRYPOINT"],), "profile": (live["PROFILE"],),
        "maxDust": (MAX_DUST,),
        "sourceResult": (expected,), "privateValue": (expected,), "privateRevision": ("r2",),
        "providerCalls": ("cache", "lookup"), "boundary": ("clientDroppedBeforeSubmitAck",)}


def rust_call(arguments, endpoint, identity, scratch):
    """Run the funded Rust test and return the report that it printed."""
    journal = scratch / "journal"
    journal.mkdir(mode=0o700)
    settings = {"BUNDLE": arguments.bundle.resolve(), "NODE": endpoint, "JOURNAL": journal,
                "MANIFEST_SHA256": identity["manifestSha256"],
                "PARAMETER_CACHE": arguments.parameters.resolve()}
    result = subprocess.run(
        [*CARGO, RUST_TEST, "--", "--ignored", "--exact", "--nocapture"], cwd=ROOT,
        env={**os.environ,
             **{f"NOCTIUM_TYPED_WITNESS_{name}": str(value) for name, value in settings.items()}},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False, timeout=1500)
    if result.returncode or "test result: ok. 1 passed" not in result.stdout:
        cause = indexed["public_cause"](result.stdout, [RUST_SOURCE])
        raise ReplayError(f"the Rust host failed: {cause}")
    reports = live["test_reports"](result.stdout)
    if len(reports) != 1:
        raise ReplayError(f"the Rust host printed {len(reports)} reports")
    indexed["require_public"]("Rust", reports[0], expected_words("Rust"))
    return reports[0]


def web_directory(arguments, identity, k, web):
    """Put the test page, the bundle and its trusted pins beside a copy of the web package."""
    shutil.copytree(arguments.package, web)
    for name in ("browser-localnet.ts", "witness-smoke.ts", "witness-smoke.html"):
        shutil.copy(PAGE / name, web)
    subprocess.run([TSC, "--strict", "--target", "ES2022", "--module", "ES2022",
                    "--moduleResolution", "bundler", "--lib", "ES2022,ESNext.Disposable,WebWorker",
                    web / "witness-smoke.ts"], cwd=ROOT, check=True, timeout=300)
    with tempfile.TemporaryDirectory() as folder:
        emitted = Path(folder) / "emitted"
        subprocess.run([COMPILER, "compile", indexed["SOURCE"], "--target", TARGET, "--emit",
                        "control", "--output", emitted], cwd=ROOT, check=True, timeout=600)
        shutil.copy(emitted / HOST_PLAN, web / "plan.json")
    shutil.copytree(arguments.bundle, web / "bundle")
    parameters = arguments.parameters / f"bls_midnight_2p{k}"
    shutil.copy(parameters, web / "srs")
    write = live["replay"]["write_json"]
    write(web / "target.json", {
        "abiVersion": 1, "profile": live["PROFILE"], "k": k, "ttl": int(time.time()) + 3600,
        "trustedManifestSha256": identity["manifestSha256"],
        "proofParametersSha256": digest(parameters)})
    write(web / "client.json", {
        "abiVersion": 1, "capabilities": {"chain": "localnet", "funding": "development",
                                          "signing": "approval", "journal": "browser"},
        "policy": {"networkId": "undeployed", "genesis": live["GENESIS"],
                   "specVersion": 3000000, "transactionVersion": 4, "profile": live["PROFILE"],
                   "maxDust": MAX_DUST}})


def both_workers(report, name):
    """Add one number of both workers, or return None when one of them did not report it."""
    counts = report.get("workerCounts")
    if type(counts) is not dict or counts.keys() != {"a", "b"}:
        return None
    numbers = [row.get(name) for row in counts.values()]
    return sum(numbers) if all(type(number) is int for number in numbers) else None


def race_report(arguments, endpoint, identity):
    """Let two Chrome workers finish one call, and return the report of their page."""
    result = subprocess.run(
        [sys.executable, PAGE / "run-localnet.py", "--web", arguments.web,
         "--provider", arguments.provider, "--parameters", arguments.parameters,
         "--chrome", arguments.chrome, "--endpoint", endpoint, "--race"],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False, timeout=600)
    if result.returncode:
        cause = indexed["public_cause"](result.stdout, indexed["PAGES"])
        raise ReplayError(f"the race of two Chrome workers failed: {cause}")
    report = json.loads(result.stdout)
    compare("race", report, {name: identity[name] for name in
                             ("k", "profile", "manifestSha256", "circuitSha256", "verifierKeySha256")})
    return report


def race_record(report):
    """Return the checked record of a race in which only one worker stored the private value."""
    race = {name: report.get(name) for name in ("workerIds", "broadcasts", "staleWriter",
            "sealedAfterSha256", "submittedSha256", "cachedSha256")}
    race.update(cachedBroadcasts=both_workers(report, "broadcasts"),
                cachedPrivateCommits=both_workers(report, "privateCommits"))
    race.update(privateCommits=report["casCreated"], sealedBeforeSha256=report["transactionDigest"],
                receiptId=report["receipt"]["transactionId"])
    recovery["check_race"](race)
    return race


def worker_race(arguments, endpoint, identity):
    """Run the race of two Chrome workers and return its checked record."""
    return race_record(race_report(arguments, endpoint, identity))


def confirm(endpoint, host, transactions):
    """Compare each receipt with the finalized chain, and return the states that the node holds."""
    indexed["check_inclusion"](endpoint, {"finality": transactions})
    observed = {}
    for name, receipt in transactions.items():
        state = bytes.fromhex(live["rpc"](
            endpoint, "midnight_contractState", receipt["contractAddress"],
            f"0x{receipt['blockHash']}").removeprefix("0x"))
        observed[name] = {"bytes": len(state), "sha256": hashlib.sha256(state).hexdigest()}
        if observed[name]["sha256"] != receipt["contractStateSha256"]:
            raise ReplayError(f"the node holds another state for the {host} {name}")
    return observed


def read_back(endpoint, transactions):
    """Read the transactions from the events that the node finalized, not from the receipts."""
    first = min(int(receipt["height"]) for receipt in transactions.values())
    rows = live["observe"](endpoint, first - 1)["transactions"]
    found = {}
    for name, receipt in transactions.items():
        same = [row for row in rows if row["transactionId"] == receipt["transactionId"]]
        if len(same) != 1:
            raise ReplayError(f"the node has {len(same)} finalized rows for the {name}")
        found[name] = same[0]
    return found


def compare(host, report, expected):
    """Refuse a host report that names other files than the ones measured here."""
    crossed = sorted(name for name, value in expected.items() if report.get(name) != value)
    if crossed:
        raise ReplayError(f"the {host} host used another {', '.join(crossed)}")


def join(arguments, identity, rust, browser, measured):
    """Describe both halves of one bundle, after matching each with the measured digests."""
    k, verifier = identity["k"], identity["verifierKeySha256"]
    parameters = digest(arguments.parameters / f"bls_midnight_2p{k}")
    private = {name: expected_words("Rust")[name][0] for name in ("sourceResult", "privateValue")}
    [result] = expected_words("browser")["result"]
    compare("Rust", rust, identity | private | {
        "parametersSha256": parameters, "genesis": live["GENESIS"]})
    compare("browser", browser, {"k": k, "verifierKeySha256": verifier,
                                 "circuitSha256": identity["circuitSha256"], "result": result, "parametersSha256": parameters,
                                 "manifestSha256": identity["manifestSha256"],
                                 "profile": identity["profile"]})
    return {"issue": 1657, "k": k,
            "qualification": "One funded bundle on the Rust and Chrome hosts of one ledger",
            "compilerDigest": identity["compilerDigest"], "nodeImage": live["NODE_IMAGE"],
            **measured, "bundleManifestSha256": identity["manifestSha256"],
            "bundleCircuitSha256": identity["circuitSha256"],
            "bundleImpactSha256": identity["impactSha256"], "bundleVerifierKeySha256": verifier,
            "proofParametersSha256": parameters,
            "browserClientGenesis": live["GENESIS"], "rust": rust, "browserResult": browser,
            "limits": LIMITS}


def chrome_call(arguments, endpoint, identity, scratch):
    """Run the Chrome host and name the worker before and after its restart."""
    arguments.web = scratch / "web"
    web_directory(arguments, identity, identity["k"], arguments.web)
    browser = indexed["browser_call"](arguments, endpoint, expected_words("browser"))
    browser["workerBeforeRestart"] = browser.pop("submittedWorkerId")
    browser["workerAfterRestart"] = browser.pop("recoveredWorkerId")
    return browser


def combined(arguments, endpoint, identity, reports, measured):
    """Join both reports with the states and rows that the node holds for them."""
    rust, browser = reports
    finality = browser["localnet"]
    receipts = {"rust": {"deployment": rust["deployment"], "call": rust["receipt"]},
                "browser": {"deployment": finality["deployment"], "call": finality["receipt"]}}
    names = {"rust": "Rust", "browser": "browser"}
    states = {host: confirm(endpoint, names[host], rows) for host, rows in receipts.items()}
    observed = {host: read_back(endpoint, rows) for host, rows in receipts.items()}
    return join(arguments, identity, rust, browser, measured | {
        "nodeStates": states, "nodeTransactions": observed})


def measure(arguments, revision):
    """Identify the browser, its WebAssembly module and the provider that this run starts."""
    environment = indexed["browser_environment"](arguments.chrome)
    return {"revision": revision, "browser": environment["chrome"], "environment": environment,
            "browserWasmSha256": digest(arguments.package / WASM),
            "providerSha256": digest(arguments.provider)}


def fresh_report(result, counts, identity, parameters):
    indexed["require_public"]("fresh", result, indexed["EVENTS"] | expected_words("fresh"))
    compare("fresh", result, {"manifestSha256": identity["manifestSha256"],
            "parametersSha256": digest(parameters / f"bls_midnight_2p{identity['k']}"),
            "profile": live["PROFILE"], "entrypoint": indexed["ENTRYPOINT"]})
    if counts.get("chain.submit.v1") != 2 or not counts.get("chain.observe.v1"):
        raise ReplayError("fresh recovery requires two submissions and an observation")
    return result | {"deploymentAndCallSubmissions": counts["chain.submit.v1"],
                     "observations": counts["chain.observe.v1"]}


def fresh_call(arguments, identity):
    sys.path.insert(0, str(PAGE))
    qualify = runpy.run_path(str(PAGE / "run-localnet.py"))["qualify"]
    with tempfile.TemporaryDirectory() as folder, live["disposable_ledger"](arguments.port) as (endpoint, _):
        web = Path(folder) / "web"
        shutil.copytree(arguments.fresh_web, web)
        for name in ("fresh-reply.mjs", "fresh-transaction.mjs"):
            shutil.copy(PAGE / name, web)
        (web / "witness-smoke.html").write_text('<script type="module" src="./fresh-transaction.mjs"></script>')
        counts = {}
        result = qualify(web, arguments.provider, endpoint, arguments.parameters, arguments.chrome, False, counts)
        report = fresh_report(result, counts, identity, arguments.parameters)
        calls = report["localnet"]
        confirm(endpoint, "fresh", {"deployment": calls["deployment"], "call": calls["receipt"]})
        live["replay"]["write_json"](arguments.output.with_name("fresh-localnet.json"), report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("package", "provider", "parameters", "chrome", "bundle", "output"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--port", type=int, default=live["PORT"])
    parser.add_argument("--fresh-web", type=Path)
    arguments = parser.parse_args()
    revision = live["replay"]["committed_revision"]()
    identity, measured = bundle_identity(arguments.bundle), measure(arguments, revision)
    subprocess.run([*CARGO, "--no-run"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as folder, \
            live["disposable_ledger"](arguments.port) as (endpoint, _):
        scratch = Path(folder)
        rust = rust_call(arguments, endpoint, identity, scratch)
        browser = chrome_call(arguments, endpoint, identity, scratch)
        record = combined(arguments, endpoint, identity, (rust, browser), measured)
        browser["twoWorkers"] = worker_race(arguments, endpoint, identity)
    if arguments.fresh_web:
        fresh_call(arguments, identity)
    if live["replay"]["committed_revision"]() != revision:
        raise ReplayError("the checkout changed during the run")
    recovery["check"](record)
    live["replay"]["write_json"](arguments.output, record)
    print("Two Chrome workers shared one finalized call and one private commit")


if __name__ == "__main__":
    try:
        main()
    except (ReplayError, recovery["RecoveryError"]) as error:
        sys.exit(str(error))
