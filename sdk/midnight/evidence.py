#!/usr/bin/env python3
"""Check the archived applications and the retained record of their simulator replay."""

import argparse
import hashlib
import json
import platform
import re
import subprocess
from pathlib import Path

SDK = Path(__file__).resolve().parent
ROOT = SDK.parents[1]
RETAINED = SDK / "evidence.json"
# Update this pin only together with a new record from check.sh --record.
RETAINED_SHA256 = "48e65341aeffdd4c55fa0c1bed060f35e6a2bbf11e45dcc909786e55a2aece8e"
ARCHIVES = json.loads((SDK / "archives.json").read_bytes())
INPUTS = [
    "examples/midnight/BBoard.lean",
    "examples/midnight/Counter.lean",
    "lean-toolchain",
    "profiles/midnight-ledger-9-zkir-3.2.1-target.json",
    "sdk/midnight/archives.json",
    "sdk/midnight/bboard/browser.mjs",
    "sdk/midnight/bboard/build-ui.mjs",
    "sdk/midnight/bboard/check.mjs",
    "sdk/midnight/bboard/cli.mjs",
    "sdk/midnight/bboard/index.d.ts",
    "sdk/midnight/bboard/offline.html",
    "sdk/midnight/bboard/offline.jsx",
    "sdk/midnight/bboard/runtime.js",
    "sdk/midnight/check.sh",
    "sdk/midnight/counter/check.mjs",
    "sdk/midnight/counter/index.d.ts",
    "sdk/midnight/counter/runtime.js",
    "sdk/midnight/install.mjs",
    "sdk/midnight/no-network.mjs",
]
COMPILER = ["Noctium", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean", "lake-manifest.json"]
PACKAGES = ["compact-runtime", "ledger-v8", "onchain-runtime-v3"]
VERSIONS = {
    "counter": {
        "compact-runtime": "0.15.0",
        "ledger-v8": "8.0.3",
        "onchain-runtime-v3": "3.0.0",
    },
    "bboard": {
        "compact-runtime": "0.16.0",
        "ledger-v8": "8.1.0",
        "onchain-runtime-v3": "3.0.0",
    },
}
# Every test in the archived contract suites, in file order.
TESTS = {
    "counter": [
        "generates initial ledger state deterministically",
        "properly initializes ledger state and private state",
        "increments the counter correctly",
    ],
    "bboard": [
        "generates initial ledger state deterministically",
        "properly initializes ledger state and private state",
        "lets you set a message",
        "lets you take down a message",
        "lets you post another message after taking down the first",
        "lets a different user post a message after taking down the first",
        "doesn't let the same user post twice",
        "doesn't let different users post twice",
        "doesn't let users take down someone elses posts",
    ],
}
ALTERED = {
    "counter": ["Counter.increment.impact.json", "noctium.json"],
    "bboard": [
        "MidnightExamples.BBoard.post.impact.json",
        "MidnightExamples.BBoard.takeDown.impact.json",
        "noctium.json",
    ],
}
OCCUPIED = "failed assert: Attempted to post to an occupied board"
EMPTY = "failed assert: Attempted to take down post from an empty board"
NOT_OWNER = "failed assert: Attempted to take down post, but not the current owner"
REJECTIONS = [
    {"round": sequence, "case": case, "error": error, "keyRequests": requests}
    for sequence in (1, 2)
    for case, error, requests in (
        ("removal from an empty board", EMPTY, 0),
        ("duplicate post by the owner", OCCUPIED, 0),
        ("duplicate post by another user", OCCUPIED, 0),
        ("removal by another user", NOT_OWNER, 1),
    )
]
CLI_OUTPUT = {"counter": ["Wallet Setup", "Goodbye."], "bboard": ["Build a fresh wallet"]}
STARTUP = {
    "counterCli": "original preview entry point reached its wallet menu and exited",
    "bboardCli": "original run function reached its wallet menu and exited; launchers not run",
    "bboardUi": "built only; not started in a browser",
}
NOT_RUN = [
    "Ledger 9 deployment",
    "Docker-backed counter test-api suite",
    "finalized state",
    "proof generation or verification",
    "transaction submission",
    "wallet or network connection",
]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(condition: object, message: str) -> None:
    if not condition:
        raise SystemExit(f"Midnight application evidence: {message}")


def output(*command: str, cwd: Path = ROOT) -> str:
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def archive(name: str, app: Path, *, pristine: bool = False) -> dict:
    """Compare every tracked byte of a checkout with its recorded digests."""
    pin = ARCHIVES[name]
    require(output("git", "rev-parse", "HEAD", cwd=app) == pin["commit"], f"{name} commit changed")
    if pristine:
        extra = output("git", "status", "--porcelain", "--ignored", cwd=app)
        require(not extra, f"{name} checkout is not pristine: {extra}")
    tracked = output("git", "ls-tree", "-r", "--name-only", "-z", "HEAD", cwd=app)
    digests = {}
    for file in sorted(filter(None, tracked.split("\0"))):
        path = app / file
        require(path.is_file() and not path.is_symlink(), f"{name} is missing {file}")
        digests[file] = sha256(path.read_bytes())
    for file, digest in pin["locksAndTests"].items():
        require(digests.get(file) == digest, f"{name} changed {file}")
    listing = "".join(f"{digest}  {file}\n" for file, digest in digests.items())
    observed = {"commit": pin["commit"], "files": len(digests), "sha256": sha256(listing.encode())}
    expected = {key: pin[key] for key in observed}
    require(observed == expected, f"{name} sources differ from their recorded digest")
    return observed


def read_tests(path: Path) -> list[dict]:
    report = json.loads(path.read_bytes())
    require(report["success"] is True, f"{path.name} reports a failed suite")
    return [
        {"name": test["title"], "status": test["status"]}
        for suite in report["testResults"]
        for test in suite["assertionResults"]
    ]


def application(name: str, work: Path) -> dict:
    results = work / "results"
    log = (results / f"{name}-cli.log").read_text()
    for text in CLI_OUTPUT[name]:
        require(text in log, f"{name} CLI never printed {text!r}")
    altered = (results / f"{name}-altered.log").read_text().splitlines()
    modules = work / name / "node_modules/@midnight-ntwrk"
    installed = work / name / f"contract/src/managed/{name}/contract/index.js"
    record = {
        "archive": archive(name, work / name),
        "packages": {
            package: json.loads((modules / package / "package.json").read_bytes())["version"]
            for package in PACKAGES
        },
        "artifacts": {
            str(path.relative_to(work / f"{name}-compiled")): sha256(path.read_bytes())
            for path in sorted((work / f"{name}-compiled").rglob("*"))
            if path.is_file()
        },
        "simulatorModule": sha256(installed.read_bytes()),
        "refusedAlteredArtifacts": [line.removeprefix("Rejected altered ") for line in altered],
        "tests": read_tests(results / f"{name}-tests.json"),
    }
    if name == "bboard":
        built = work / name / "bboard-ui/dist-offline/index.html"
        require(built.is_file(), "the original UI was not built")
        record["rejections"] = json.loads((results / "bboard-rejections.json").read_bytes())
    return record


def record(work: Path) -> dict:
    """Summarize a finished check.sh --record run."""
    changed = output("git", "status", "--porcelain", "--", *COMPILER)
    require(not changed, f"commit compiler changes before recording: {changed}")
    lean = re.search(r"version ([^\s,]+)", output("lake", "env", "lean", "--version"))
    require(lean, "cannot read the Lean version")
    return {
        "issue": 2667,
        "scope": "Ledger 8 simulator only",
        "tools": {
            "platform": f"{platform.system()} {platform.machine()}",
            "lean": lean[1],
            "node": output("node", "--version"),
            "npm": output("npm", "--version"),
        },
        "compilerTree": output("git", "rev-parse", "HEAD:Noctium"),
        "inputs": {file: sha256((ROOT / file).read_bytes()) for file in INPUTS},
        "applications": {name: application(name, work) for name in ARCHIVES},
        "startup": STARTUP,
        "notRun": NOT_RUN,
    }


def validate(data: dict) -> None:
    """Reject a record whose inputs moved or whose results fall short of the replay."""
    text = json.dumps(data)
    require(not re.search(r"/Users/|/home/|/private/|/tmp/", text), "record has a local path")
    require(data["scope"] == "Ledger 8 simulator only", "scope changed")
    require(data["startup"] == STARTUP, "startup results changed")
    require(data["notRun"] == NOT_RUN, "the list of omitted checks changed")
    require(sorted(data["inputs"]) == INPUTS, "the input list changed")
    for file, digest in data["inputs"].items():
        require(sha256((ROOT / file).read_bytes()) == digest, f"{file} changed after the replay")
    require(sorted(data["applications"]) == sorted(ARCHIVES), "the application list changed")
    for name, app in data["applications"].items():
        pin = {key: ARCHIVES[name][key] for key in ("commit", "files", "sha256")}
        require(app["archive"] == pin, f"{name} ran other sources")
        require(app["packages"] == VERSIONS[name], f"{name} ran other package versions")
        expected = [{"name": test, "status": "passed"} for test in TESTS[name]]
        require(app["tests"] == expected, f"{name} tests are missing, renamed or not passed")
        require(app["refusedAlteredArtifacts"] == ALTERED[name], f"{name} altered plans changed")
        require(set(ALTERED[name]) <= set(app["artifacts"]), f"{name} artifacts are missing")
    require(data["applications"]["bboard"]["rejections"] == REJECTIONS, "bboard rejections changed")


def comparable(data: dict) -> dict:
    """Drop the fields that may differ between hosts or equivalent compiler revisions."""
    return {key: value for key, value in data.items() if key not in ("tools", "compilerTree")}


def check(replay: Path | None) -> None:
    retained = RETAINED.read_bytes()
    require(sha256(retained) == RETAINED_SHA256, "the retained record changed")
    validate(json.loads(retained))
    if replay:
        fresh = json.loads(replay.read_bytes())
        validate(fresh)
        same = comparable(fresh) == comparable(json.loads(retained))
        require(same, "the fresh replay differs from the retained record")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    archived = commands.add_parser("archive", help="check a checkout against archives.json")
    archived.add_argument("name", choices=ARCHIVES)
    archived.add_argument("checkout", type=Path)
    archived.add_argument("--pristine", action="store_true", help="also refuse untracked files")
    recorded = commands.add_parser("record", help="write evidence.json for a finished replay")
    recorded.add_argument("work", type=Path)
    checked = commands.add_parser("check", help="check the retained record")
    checked.add_argument("--replay", type=Path, help="also compare a fresh evidence.json")
    args = parser.parse_args()
    if args.command == "archive":
        observed = archive(args.name, args.checkout, pristine=args.pristine)
        print(f"{args.name}: {observed['files']} files match sha256 {observed['sha256']}")
    elif args.command == "record":
        data = record(args.work)
        validate(data)
        (args.work / "evidence.json").write_text(json.dumps(data, indent=2) + "\n")
        print(f"Recorded {args.work.name}/evidence.json")
    else:
        check(args.replay)
        print("Retained Counter and BBoard simulator record matches its inputs and results")


if __name__ == "__main__":
    main()
