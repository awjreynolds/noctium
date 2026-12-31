#!/usr/bin/env python3
"""Say which results of the Rust, Node and Chrome hosts one kept run of `host-recovery` shows.

  host-results.py                          compare the page with the kept run
  host-results.py write                    write the page again
  host-results.py keep RECORD RUN COMMIT   check host-run.json of a hosted run, and keep its numbers
  host-results.py since                    name the host files that changed after the kept run

A result without a case, a check, a fitting count or a build digest is `unconfirmed`. So is every
result when the run is of another target, node, circuit or key, or of a commit outside this history
or without the host suite.
"""
from dataclasses import dataclass, replace
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts/proofs"), str(ROOT / "scripts")]
from paused_hosts import GROUP, paused_host
from record_form import COMMIT, DIGEST, misfit, read

KEPT = ROOT / "docs/compatibility/host-run.json"
PAGE = ROOT / "docs/compatibility/host-results.md"
CHECK = runpy.run_path(str(ROOT / "scripts/localnet/check-host-run.py"))
STATES = ROOT / "tests/fixtures/scalar-witness/states.json"
PROJECT = "https://github.com/awjreynolds/noctium"
RUN = re.escape(PROJECT) + "/actions/runs/[0-9]+"
HOSTS = {"rust": "Rust", "node": "Node", "chrome": "Chrome"}
SOURCES = ("Noctium", "contracts/WitnessSource.lean", "midnight-releases.json", "profiles", "runtime/src",
           "runtime/Cargo.toml", "runtime/Cargo.lock", "runtime/tests/typed_witness_localnet.rs",
           "runtime/tests/typed_witness_localnet", "runtime/tests/common", "runtime/web", "sdk/node",
           "sdk/typescript", "sdk/web", "scripts/localnet")
EMPTY = ("0" * 64, hashlib.sha256(b"").hexdigest())
RUN_CHECK, RECOVERY_CHECK = "scripts/localnet/check-host-run.py", "scripts/localnet/check-host-recovery.py"
RECORDER, DRIVER = "scripts/localnet/record-host-recovery.py", "scripts/localnet/run-hosts.py"
APP, REPORT = "sdk/typescript/test/proof/app.ts", "sdk/typescript/test/replay_evidence.py"
NODE, CHROME = ("node-normal", "node-lost"), ("chrome-normal", "chrome-lost")
BOTH = {"node": NODE, "chrome": CHROME}
RECOVERED = {"rust": ("rust-restart",), "chrome": ("chrome-restart",)}
ALL = {"rust": ("rust-restart",), "node": NODE, "chrome": (*CHROME, "chrome-restart")}
WORKERS = {"chrome": ("chrome-two-workers",)}
APP_BUILD = ("bundle", "package", "client")
USED = {"rust": ("bundle",), "node": APP_BUILD, "chrome": APP_BUILD}


@dataclass(frozen=True)
class Result:
    """One line of a ticket: the cases of each host, and the text of each check that refuses its fault.

    A line that compares its hosts needs the cases of all of them.
    """

    title: str
    issue: int
    cases: dict
    checks: tuple = ()
    missing: str = ""
    compares: bool = False


RESULTS = (
    Result("One package archive, with the same digest before and after the run", 2673, BOTH,
           ((DRIVER, "def digests("),)),
    Result("The package files that each host loaded", 2673, BOTH,
           ((RUN_CHECK, "def check_loaded("),),
           missing="Both hosts use one installed archive. The record does not name the files that each one loaded."),
    Result("The generated client is the unchanged output of the compiler", 2673, BOTH,
           ((RUN_CHECK, "def check_app("),)),
    Result("The same app files in all four app cases", 2673, BOTH,
           ((RUN_CHECK, "def check_app("),), compares=True),
    Result("The callbacks in the expected order", 2673, ALL,
           ((APP, "wrong callbacks"), (RECOVERY_CHECK, "def check_rust("))),
    Result("A declined approval is a refusal", 2673, ALL,
           ((REPORT, "def host_height("), (RECOVERY_CHECK, "def check_approval("))),
    Result("Nothing is sent after the refusal", 2673, ALL, ((RUN_CHECK, "def check_counts("),)),
    Result("A normal answer: each call is final on the node", 2673,
           {"node": NODE[:1], "chrome": CHROME[:1]}, ((RUN_CHECK, "def check_chain("),)),
    Result("A lost answer: each call is final on the node", 2673,
           {"rust": ("rust-restart",), "node": NODE[1:], "chrome": CHROME[1:]},
           ((RUN_CHECK, "def check_chain("),)),
    Result("After a restart the host finds its call again", 2673, ALL,
           ((RUN_CHECK, "def check_seen("), (RECOVERY_CHECK, "def check_rust("),
            (RECOVERY_CHECK, "def check_browser("))),
    Result("Old writes are refused", 2673, BOTH, ((RUN_CHECK, "def check_counts("),)),
    Result("One private update for the first call", 2673, ALL, ((RUN_CHECK, "def check_counts("),)),
    Result("One private update for the second call of the app", 2673, BOTH,
           ((RUN_CHECK, "def check_store("),),
           missing="The host says that the second call was stored. It does not count the updates."),
    Result("A person reviewed the run", 2673, BOTH,
           missing="The run is linked. No review of it by a person is recorded."),
    Result("The circuit size comes from the bundle", 1657, RECOVERED, ((RECORDER, "bundle_identity("),)),
    Result("The rows of the node agree with the receipts", 1657, RECOVERED,
           ((RECOVERY_CHECK, "def check_node_rows("),)),
    Result("The same final states: deployment and first call on all hosts, second call on Node and Chrome",
           1657, ALL, ((RUN_CHECK, "def check_chain("),), compares=True),
    Result("Two workers: one broadcast and one private update", 1657, WORKERS,
           ((RECOVERY_CHECK, "def check_race("),)),
    Result("Two workers: the sealed bytes stay the same", 1657, WORKERS,
           ((RECOVERY_CHECK, "browser sealed bytes"),)),
    Result("Two workers: the old writer is refused", 1657, WORKERS,
           ((RECOVERY_CHECK, "stale-revision"),)),
    Result("Two workers: a cached receipt, no second broadcast, no new private commit", 1657, WORKERS,
           ((RUN_CHECK, "def check_workers("), (RECOVERY_CHECK, "browser cached call"))),
)


def contract():
    """Return the circuit and the key of the contract that the hosts call."""
    states = read(STATES)
    return {name: states[name] for name in ("circuitSha256", "verifierKeySha256")}


def limits(record):
    """Return what the run does not show."""
    node, goal = record["node"]["ledger"], record["target"]["ledger"]
    other = f"The node ran ledger {node}, not the target {goal}."
    return [*CHECK["MEANING"], *([other] if node != goal else [])]


def kept(raw, run, commit):
    """Return the small record of a hosted run, or refuse a full record that its own check refuses."""
    record = json.loads(raw)
    CHECK["check"](record, commit)
    build, tools = record["build"], record["tools"]
    return {"run": run, "commit": commit, "recordSha256": hashlib.sha256(raw).hexdigest(),
            "target": record["target"], "node": record["node"],
            "tools": {name: tools[name] for name in ("chrome", "node", "platform", "arch")},
            "build": {"bundle": build["manifest"], "package": build["archive"],
                      "client": record["app"]["used"], **contract()},
            "counts": {name: case["counts"] for name, case in record["cases"].items()},
            "packageFiles": build["packageFiles"],
            "appEvidence": {name: {field: record["cases"][name][field] for field in ("loaded", "privateRevisions")}
                            for name in CHECK["APP_CASES"]},
            "limits": limits(record)}


@cache
def git_holds(*command):
    """Tell whether a git command succeeds in this checkout."""
    return subprocess.run(["git", *command], cwd=ROOT, capture_output=True, check=False).returncode == 0


def measured(value):
    """Tell whether a value is the digest of something."""
    return misfit(value, DIGEST, "digest") is None and value not in EMPTY


def stale(run):
    """Return each reason why the kept run says nothing about this checkout."""
    if run is None:
        return ["No run is kept."]
    form = {"run": RUN, "commit": COMMIT, "recordSha256": DIGEST}
    reasons = [f"The kept run has no correct {name}." for name, pattern in form.items()
               if misfit(run.get(name), pattern, name)]
    if run.get("recordSha256") in EMPTY:
        reasons.append("The kept run has no correct recordSha256.")
    build, node = run.get("build", {}), run.get("node", {})
    if run.get("target") != CHECK["target"]():
        reasons.append("The run is of another target.")
    if any(node.get(name) != value for name, value in CHECK["published_node"]().items()):
        reasons.append("The run used another node.")
    if any(build.get(name) != value for name, value in contract().items()):
        reasons.append("The contract has another circuit or key now.")
    if reasons:
        return reasons
    if not git_holds("merge-base", "--is-ancestor", run["commit"], "HEAD"):
        return ["The commit of the run is not in this history."]
    if not all(git_holds("cat-file", "-e", f"{run['commit']}:{path}") for path in (DRIVER, RUN_CHECK)):
        return ["The commit of the run had no host suite."]
    return reasons


def earlier(run):
    """Identify a kept run from before the package and second call measurements."""
    return not run or ("appEvidence" not in run and "packageFiles" not in run)


def results_for(run):
    """Keep the original two gaps on a page of the earlier run."""
    if earlier(run):
        return tuple(replace(row, checks=()) if row.missing else row for row in RESULTS)
    return RESULTS


def measured_case(run, name, counts):
    """Require the evidence collected by the suite of this run."""
    if name not in CHECK["APP_CASES"]:
        return misfit(counts, CHECK["CASES"][name], name) is None
    if earlier(run):
        return misfit(counts, CHECK["FIRST_CALL"], name) is None
    package = run.get("packageFiles")
    if misfit(counts, CHECK["APP"], name) or misfit(package, CHECK["PACKAGE"], "packageFiles"):
        return False
    try:
        evidence = run["appEvidence"][name]
        CHECK["check_loaded"](name, evidence["loaded"], package)
        CHECK["check_store"](name, evidence["privateRevisions"])
    except (KeyError, TypeError, SystemExit):
        return False
    return True


def ran(run, host, cases):
    """Tell whether a host has the digests of its build and every expected count of its cases."""
    build, counts = run.get("build"), run.get("counts")
    if not cases or not isinstance(build, dict) or not isinstance(counts, dict):
        return False
    return all(measured(build.get(name)) for name in USED[host]) and all(
        case in CHECK["CASES"] and measured_case(run, case, counts.get(case))
        for case in cases)


def checked(result):
    """Tell whether each named check still stands in its file."""
    return bool(result.checks) and all(text in (ROOT / path).read_text() for path, text in result.checks)


def verdict(result, host, run):
    """Return what a kept run that fits this checkout says about one result of one host."""
    if host not in result.cases:
        return "not asked"
    needed = result.cases if result.compares else {host: result.cases[host]}
    holds = checked(result) and all(ran(run, name, cases) for name, cases in needed.items())
    return "confirmed" if holds else "unconfirmed"


def counted(results):
    """Return the confirmed and all asked results of each host that is not paused."""
    return {host: (states.count("confirmed"), len(states) - states.count("not asked"))
            for host, states in results.items() if not paused_host(host)}


def table(run):
    """Return the verdicts of every host in the order of the results."""
    rows = results_for(run)
    if stale(run):
        run = {}
    return {host: [verdict(result, host, run) for result in rows] for host in HOSTS}


def link(path):
    return f"[{Path(path).name}](../../{path})"


def host_rows(run, results):
    """Return a row for each host with its program, build, operation and total."""
    build = (run or {}).get("build", {})
    short = {name: f"{name} `{build[name][:12]}`" if measured(build.get(name)) else f"{name} unconfirmed"
             for name in APP_BUILD}
    for host, (confirmed, asked) in counted(results).items():
        programs = "; ".join(dict.fromkeys(CHECK["PROGRAMS"][case] for case in ALL[host]))
        parts = ", ".join(short[name] for name in USED[host])
        yield (f"| {HOSTS[host]} | {programs} | {parts} | "
               f"[`ScalarWitness.claim`](../../contracts/WitnessSource.lean) | {confirmed} of {asked} |")


def provenance(run):
    """Return what the page says about the kept run, its age and its proof."""
    number = run["run"].rsplit("/", 1)[1]
    return [
        f"The results come from [one run]({run['run']}) of commit `{run['commit'][:12]}`. Confirmed means: the "
        "check passed in that run. [Its numbers](host-run.json) stay here.", "",
        "Another target, pinned node, circuit or key withdraws every result, and so does a commit outside this "
        "history. Later edits of a host or the compiler do not. To see them: "
        "`python3 -B scripts/host-results.py since`.", "",
        "It cannot be known offline that the link, the commit and the digest belong together. "
        f"`gh run view {number} --json displayTitle,conclusion` must give "
        f"`long-checks host-recovery {run['commit']}` and `success`. For three days after the run, "
        f"`gh run download {number}` gets `host-run.json`. Its SHA-256 must be `{run['recordSha256']}`. "
        "After that only a copy of that file shows it.", ""]


def page(run):
    """Return the page about a kept run."""
    results, reasons = table(run), stale(run)
    hosts = list(counted(results))
    lines = ["# Results of the Rust, Node and Chrome hosts", "",
             "`python3 -B scripts/host-results.py write` writes this page. Do not edit it by hand.", ""]
    if reasons:
        lines += ["Every result is unconfirmed:", "", *(f"- {reason}" for reason in reasons), ""]
    else:
        lines += provenance(run)
    lines += ["| Host | Program | Build | Operation | Confirmed |", "| --- | --- | --- | --- | --- |",
              *host_rows(run, results), "",
              "To repeat all hosts: `gh workflow run long-checks.yml -f commit=FULL_ID -f suite=host-recovery`. "
              "[What each case does](../development/long-checks.md#the-record-of-host-recovery).", "",
              f"| Result | Issue | {' | '.join(HOSTS[host] for host in hosts)} | Check |",
              f"| --- | --- |{' --- |' * len(hosts)} --- |"]
    rows = results_for(run)
    for place, result in enumerate(rows):
        states = " | ".join(results[host][place] for host in hosts)
        checks = ", ".join(dict.fromkeys(link(path) for path, _ in result.checks)) or "none"
        lines.append(f"| {result.title} | [#{result.issue}]({PROJECT}/issues/{result.issue}) | {states} | {checks} |")
    lines += ["", "## Without a check", "",
              *(f"- {result.title}. {result.missing}" for result in rows if not result.checks), "",
              "## Limits", "", *(f"- {limit}" for limit in (run or {}).get("limits", ())),
              f"- Paused and not counted: {', '.join(GROUP['hosts'])}. [Paused hosts](../development/paused-hosts.md)."]
    return "\n".join(lines) + "\n"


def current():
    """Return the kept run, or None without one."""
    return read(KEPT) if KEPT.exists() else None


def keep(path, run, commit):
    """Write the small record of a full record that passes its check."""
    if not re.fullmatch(RUN, run):
        raise SystemExit(f"host results: this is no link to a run: {run}")
    read(path)
    small = kept(path.read_bytes(), run, commit)
    if reasons := stale(small):
        raise SystemExit(f"host results: {' '.join(reasons)}")
    KEPT.write_text(json.dumps(small, indent=1) + "\n")


def main():
    match sys.argv[1:]:
        case []:
            if not PAGE.exists() or PAGE.read_text() != page(current()):
                raise SystemExit("host results: the page differs from the kept run. Use: host-results.py write")
            print(f"The page of the hosts fits the kept run: {counted(table(current()))}")
        case ["write"]:
            PAGE.write_text(page(current()))
        case ["keep", record, run, commit]:
            keep(Path(record), run, commit)
        case ["since"] if current():
            subprocess.run(["git", "diff", "--stat", current()["commit"], "HEAD", "--", *SOURCES],
                           cwd=ROOT, check=True)
        case _:
            raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
