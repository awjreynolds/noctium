#!/usr/bin/env python3
"""Run the Rust, Node and Chrome hosts on fresh local nodes, and record what was counted.

run-hosts.sh builds everything and starts this program. The hosts are the existing ones: the Node
and Chrome workers of the SDK replay, and the Rust and Chrome hosts of record-host-recovery.py. A
counter outside the hosts notes each broadcast, and the node gives the finalized transactions.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
SDK = ROOT / "sdk/typescript/test"
sys.path[:0] = [str(SDK), str(ROOT / "scripts/localnet"), str(ROOT / "scripts")]
from broadcast_counter import counted
from installed.archive import verify_archive
from replay_evidence import host_height
from replay_host import replay
from replay_versions import capture_versions

RECORDER = runpy.run_path(str(ROOT / "scripts/localnet/record-host-recovery.py"))
LIVE = RECORDER["live"]
CHECK = runpy.run_path(str(ROOT / "scripts/localnet/check-host-run.py"))
NODE_CHECK = runpy.run_path(str(ROOT / "scripts/check-development-node.py"))
DISPOSABLE = runpy.run_path(str(ROOT / "scripts/proofs/replay-bounded-scalars-finality.py"))
FINALITY = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-finality.py"))
CLIENT, UNCONFIRMED = CHECK["CLIENT"], CHECK["UNCONFIRMED"]
HOST_PORT, NODE_PORT = 39944, 39945
CAUSE = 600
FAILURES = (LIVE["ReplayError"], RECORDER["recovery"]["RecoveryError"], RuntimeError, ValueError,
            KeyError, TypeError, OSError, subprocess.SubprocessError)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def count(report, *path):
    """Return the whole number that a host reported at a place, or the word for a missing count."""
    for name in path:
        report = report.get(name) if isinstance(report, dict) else None
    return report if type(report) is int else UNCONFIRMED


def app_files(web):
    """Return the digest of each file of the app that both hosts load."""
    shared = [web / "app.js", web / "recover.js", web / f"{CLIENT}.js", *web.glob("chunk-*.js")]
    return {path.name: digest(path) for path in sorted(shared)}


@contextmanager
def ledger(run, name):
    """Start a fresh node behind a counter, and keep the whole log of that counter at the end."""
    with DISPOSABLE["disposable_node"](f"noctium-{name}-", separate_relay_bridge=True, port=NODE_PORT,
                                       on_failure=NODE_CHECK["show_node"]) as node, \
            logged(run, name, HOST_PORT, NODE_PORT) as counter:
        yield SimpleNamespace(node=node, hosts=f"http://127.0.0.1:{HOST_PORT}", counter=counter)


@contextmanager
def logged(run, name, port, node_port):
    """Count until the block ends, and then put everything that was noted into the record."""
    counter = None
    try:
        with counted(port, node_port) as counter:
            yield counter
    finally:
        if counter:
            run.record["logs"][name] = counter.log()
            run.write()


class Run:
    """The record of one run. It is written after each case, so a stopped run keeps its cases."""

    def __init__(self, path, commit):
        self.path = path
        self.commit = commit
        self.record = {"commit": commit, "cases": {}, "logs": {}}

    def write(self):
        fresh = self.path.with_name(f"{self.path.name}.new")
        fresh.write_text(json.dumps(self.record, indent=1) + "\n")
        fresh.replace(self.path)

    def fail(self, holder, error):
        """Keep the cause of a failure where the checker looks for it, and show it at once."""
        holder["failed"] = f"{type(error).__name__}: {error}"[:CAUSE]
        print(f"FAILED {holder['failed']}", file=sys.stderr, flush=True)

    def case(self, name, chain, host):
        """Run one case, and add what the counter and the node saw to the counts of the host."""
        print(f"== {name}", file=sys.stderr, flush=True)
        entry = self.record["cases"][name] = {"commit": self.commit}
        counter = chain.counter
        before, failures = len(counter.sent), len(counter.failures)
        try:
            start = LIVE["finalized_height"](chain.node)
            counts, details = host()
            counter.drain()
            sent = counter.sent[before:]
            rows = LIVE["observe"](chain.node, start)["transactions"]
            entry |= {"counts": {"broadcasts": len(sent), **counts}, "sent": sent, **details,
                      "finalized": [{field: row[field] for field in CHECK["ROW"]} for row in rows]}
        except FAILURES as error:
            self.fail(entry, error)
        counter.drain()
        if counter.failures[failures:]:
            self.fail(entry, ConnectionError("; ".join(counter.failures[failures:])))
        self.write()
        return "failed" not in entry


def node_host(build, chain, lost):
    """Run the generated app in Node.js and return the report of its worker."""
    log = build.app / f"loads-{lost}.jsonl"
    log.touch(exist_ok=False)
    report = replay(
        ["node", build.app / "native.mjs"], NOCTIUM_REPLAY_ENDPOINT=chain.hosts,
        NOCTIUM_REPLAY_RUNTIME=str(build.runtime), NOCTIUM_REPLAY_ADDON=str(build.addon),
        NOCTIUM_REPLAY_WORK=str(build.app), NOCTIUM_REPLAY_FIXTURE=str(build.fixture),
        NOCTIUM_REPLAY_PARAMETERS=str(build.parameters), NOCTIUM_FRESH_APP=str(build.web / "app.js"),
        NOCTIUM_REPLAY_APP=str(build.web / "recover.js"),
        NOCTIUM_ACK_MODE="lost" if lost else "normal", NOCTIUM_LOAD_LOG=str(log),
        NODE_OPTIONS=f"--import={(build.app / 'loaded-package.mjs').as_uri()}")
    report["packageLoads"] = [json.loads(line) for line in log.read_text().splitlines()]
    return report


def served_modules(web):
    """Map browser resource paths to the served package files and their digests."""
    package = web / "node_modules/@noctium/sdk"
    modules = {"/" + path.relative_to(web).as_posix(): (path.relative_to(package).as_posix(), digest(path))
               for path in package.rglob("*") if path.is_file()}
    return modules | {"/" + path.name: ("web/" + path.name, digest(path))
                      for path in web.glob("noctium_witness*")}


def chrome_host(build, chain, lost):
    """Run the same app in Chrome and return the report of its page."""
    (build.web / "mode.json").write_text(json.dumps({"dropAck": lost, "collectRecovery": True}))
    files = served_modules(build.web)
    report = replay([sys.executable, ROOT / "sdk/web/tests/run-localnet.py", "--web", build.web,
                     "--provider", build.provider, "--parameters", build.parameters,
                     "--endpoint", chain.hosts, "--chrome", build.chrome])
    if served_modules(build.web) != files:
        raise ValueError("the served package files changed during the case")
    report["packageLoads"] = [files[path] for path in report["packageResources"]]
    return report


def public_receipts(receipts):
    """Return the public fields of each receipt that the node can confirm."""
    return {role: {field: receipt[field] for field in CHECK["RECEIPT"]}
            for role, receipt in receipts.items()}


def seen(report):
    """Return which host the worker says it is, and what it found when it started again."""
    restarted = report.get("recoveredInFreshProcess", report.get("workerRestarted"))
    return {"host": report.get("host"), "phaseAtRestart": report.get("phaseAtRestart"),
            "restarted": restarted,
            "lostStoreAnswerRecovered": report.get("lostPrivateCommitAcknowledgementRecovered")}


def package_loads(entries):
    """Keep every loaded module once and refuse a second load of different bytes."""
    loaded = {}
    for name, value in entries:
        if loaded.setdefault(name, value) != value:
            raise ValueError("a package file changed between loads")
    return loaded


def second_updates(revisions):
    """Count changes in the same namespace across the second call and its recovery."""
    first, second = (count(revisions, name) for name in ("first", "second"))
    return UNCONFIRMED if UNCONFIRMED in (first, second) else second - first


def app_case(build, chain, host, lost):
    """Run the app on one host, and check its receipts and proofs with the separate auditor."""
    files = app_files(build.web)
    start = FINALITY["capture_start"](chain.hosts)
    report = (node_host if host == "node" else chrome_host)(build, chain, lost)
    host_height({"manifestSha256": build.manifest, "planSha256": build.plan}, host, report, lost)
    receipts = {**FINALITY["validate"](report["finality"]), "secondCall": report["followupReceipt"]}
    FINALITY["verify_continuation"](chain.hosts, receipts, build.auditor, build.web / "srs", start=start)
    if app_files(build.web) != files:
        raise ValueError("the files of the app changed during the case")
    revisions = report.get("privateRevisions")
    return {"submissionsAfterRefusal": count(report, "declinedBroadcasts"),
            "secondPrivateUpdates": second_updates(revisions),
            "privateUpdates": count(report, "privateCommits"),
            "storeRetries": count(report, "storeRetries"),
            "staleWritesRefused": count(report, "staleWritesRefused")}, {
                "privateRevisions": revisions, "loaded": package_loads(report["packageLoads"]),
                "app": files, "seen": seen(report), "receipts": public_receipts(receipts)}


def run_apps(run, build):
    for lost in (False, True):
        for host, worker in (("node", "node"), ("chrome", "browser")):
            name = f"{host}-{'lost' if lost else 'normal'}"
            try:
                with ledger(run, name) as chain:
                    run.case(name, chain, lambda: app_case(build, chain, worker, lost))
            except FAILURES as error:
                run.fail(run.record["cases"].setdefault(name, {}), error)
                run.write()


def restart_counts(report, commits):
    return {"submissionsAfterRefusal": count(report, "approval", "declinedBroadcasts"),
            "privateUpdates": count(commits, "privateCommits"),
            "storeRetries": count(commits, "storeRetries")}, {}


def race_counts(report):
    """Count the refused stale writer, and add what both workers did after the finished call."""
    refused = UNCONFIRMED
    if report.get("staleWriter"):
        refused = int(report["staleWriter"]["status"] == "refused")
    totals = {name: RECORDER["both_workers"](report, name) for name in CHECK["WORKER"]}
    again = [count(totals, name) for name in ("broadcasts", "privateCommits")]
    receipts = {"deployment": report["deployment"], "call": report["receipt"]}
    return {"privateUpdates": count(report, "casCreated"), "staleWritesRefused": refused,
            "storeRetries": count(totals, "storeRetries"),
            "writesAfterRecovery": UNCONFIRMED if UNCONFIRMED in again else sum(again)}, {
                "workers": report.get("workerCounts"), "receipts": public_receipts(receipts)}


def recorder_arguments(build):
    return SimpleNamespace(bundle=build.fixture / "bundle", parameters=build.parameters,
                           package=build.package / "web", provider=build.provider, chrome=build.chrome)


def run_recovery(run, build):
    """Run Rust beside Chrome and then two Chrome workers on one node, with the existing recorder."""
    arguments = recorder_arguments(build)
    identity, found = RECORDER["bundle_identity"](arguments.bundle), {}
    with tempfile.TemporaryDirectory() as folder, ledger(run, "recovery") as chain:
        def rust():
            found["rust"] = RECORDER["rust_call"](arguments, chain.hosts, identity, Path(folder))
            return restart_counts(found["rust"], found["rust"])

        def chrome():
            found["chrome"] = RECORDER["chrome_call"](arguments, chain.hosts, identity, Path(folder))
            return restart_counts(found["chrome"]["localnet"], found["chrome"]["localnet"])

        def race():
            report = RECORDER["race_report"](arguments, chain.hosts, identity)
            found["race"] = RECORDER["race_record"](report)
            return race_counts(report)

        passed = [run.case("rust-restart", chain, rust), run.case("chrome-restart", chain, chrome)]
        if passed[1]:
            passed.append(run.case("chrome-two-workers", chain, race))
        if passed != [True] * 3:
            return
        record = RECORDER["combined"](arguments, chain.node, identity, (found["rust"], found["chrome"]),
                                      RECORDER["measure"](arguments, run.commit))
    record["browserResult"]["twoWorkers"] = found["race"]
    run.record["recovery"] = record


def node_version(run):
    """Ask a fresh node for its own version. The image digest does not name it."""
    with ledger(run, "version") as chain:
        return LIVE["rpc"](chain.node, "system_version")


def prepared_page(build):
    """Build the page of the Chrome recovery as its case does, to find a missing part before a node runs."""
    arguments = recorder_arguments(build)
    identity = RECORDER["bundle_identity"](arguments.bundle)
    RECORDER["measure"](arguments, "")
    with tempfile.TemporaryDirectory() as folder:
        RECORDER["web_directory"](arguments, identity, identity["k"], Path(folder) / "web")


def described(build):
    """Return the versions and digests of everything that the cases use."""
    compiled = build.app / "compiled/bindings/typescript" / f"{CLIENT}.ts"
    return {"programs": CHECK["PROGRAMS"], "countedBy": CHECK["COUNTED_BY"],
            "target": CHECK["target"](), "node": CHECK["published_node"](), "tools": capture_versions(),
            "build": build.digests(),
            "app": {"compiled": digest(compiled), "used": digest(build.app / compiled.name),
                    "files": app_files(build.web)}}


class Build:
    """The places that run-hosts.sh filled."""

    def __init__(self, work, chrome):
        target = Path(os.environ["CARGO_TARGET_DIR"]) / "debug"
        self.app, self.fixture = work / "app", work / "prepared/fixture"
        self.web, self.parameters = self.app / "web", work / "prepared/parameters"
        self.package = self.app / "node_modules/@noctium/sdk"
        self.addon = self.package / "node/noctium_node.node"
        self.runtime = target / f"libnoctium_runtime.{'dylib' if sys.platform == 'darwin' else 'so'}"
        self.provider = target / "examples/browser_localnet_provider"
        self.auditor = target / "examples/sdk_scalar_receipt_audit"
        self.chrome = chrome
        self.manifest = digest(self.fixture / "bundle/manifest.json")
        self.plan = digest(self.fixture / "bundle/plan/entrypoint.impact.json")

    def digests(self):
        [archive] = (self.app.parent / "package").glob("*.tgz")
        files = {"archive": archive, "addon": self.addon, "runtime": self.runtime,
                 "provider": self.provider, "auditor": self.auditor,
                 "wasm": self.web / "noctium_witness_bg.wasm"}
        return {"manifest": self.manifest, "plan": self.plan,
                "packageFiles": verify_archive(self.app, archive),
                **{name: digest(path) for name, path in files.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("work", type=Path)
    parser.add_argument("record", type=Path)
    parser.add_argument("--chrome", type=Path, required=True)
    parser.add_argument("--offline", action="store_true",
                        help="check and print what the cases would use, and start no node")
    arguments = parser.parse_args()
    run = Run(arguments.record, LIVE["replay"]["committed_revision"]())
    build = Build(arguments.work.resolve(), arguments.chrome)
    before = build.digests()
    prepared_page(build)
    run.record |= described(build)
    if arguments.offline:
        print(json.dumps(run.record, indent=1))
        return
    try:
        run.record["node"]["reported"] = node_version(run)
        run_apps(run, build)
        run_recovery(run, build)
        if (build.digests(), LIVE["replay"]["committed_revision"]()) != (before, run.commit):
            raise ValueError("the build or the checkout changed during the run")
    except FAILURES as error:
        run.fail(run.record, error)
    run.write()
    CHECK["check"](run.record, run.commit)
    print("Every case ran, and every count is the expected one")


if __name__ == "__main__":
    main()
