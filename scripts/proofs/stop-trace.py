#!/usr/bin/env python3
"""Join the accepted rule, the proof, the hostile values and the live run of the emergency stop.

  stop-trace.py              check docs/development/stop-trace.json, without a network
  stop-trace.py write LIVE   write it from the record of replay-either-key-localnet.sh
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
TRACE = "docs/development/stop-trace.json"
KERNEL = "docs/development/either-key-second-kernel.json"
HOSTILE = "docs/development/either-key-hostile.json"
CONTRACT = "examples/EitherKey/Contract.lean"
PROOF = "proofs/EitherKeyProof.lean"
FILES = (CONTRACT, *(f"proofs/EitherKey{part}.lean" for part in (
    "Rules", "Source", "Bytes", "BytesFront", "BytesBack", "Kernel", "View", "Circuit", "Reader",
    "Proof")))
ACCEPTED = "examples/EitherKey/CLAIM.md"
CLAIM = "a24d105d57f3911038865d5208e9cdce879d2d1496f0d941ecfd049a33ecfbc0"
VERIFIER = "248de60d9b22ddd4eca92640cf613fc586104962123068f7e6ceb3cff6d03d91"
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
LITERAL = runpy.run_path(str(ROOT / "scripts/proofs/write-either-key-bytes.py"))
HOSTILES = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-hostile.py"))
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-second-kernel.py"))
STATEMENT = CHECKER["PRINTED"].split(" : ")[1].removesuffix(" := _\n")
DIGEST, COMMIT = "[0-9a-f]{64}", "[0-9a-f]{40}"
KEY_REFUSED = "EitherKey: the installed verifier key differs from the offline expectation"
STATE_REFUSED = "EitherKey: the first state differs from the offline expectation"
READBACK = {"height": int, "block": DIGEST, "transaction": DIGEST, "readAtHeight": int,
            "readAtBlock": DIGEST, "stateSha256": DIGEST, "verifierSha256": DIGEST}
STOP = {"address": DIGEST, "stop": READBACK, "secondStop": "StaleState/ReadMismatch/104",
        "deploy": READBACK | {"refused": {"verifierKey": KEY_REFUSED} | dict.fromkeys(
            ("stopped", "fingerprintA", "fingerprintB"), STATE_REFUSED)}}
LIVE = {"commit": COMMIT, "node": ".+@sha256:" + DIGEST, "profile": re.escape(PROFILE),
        "contractSha256": DIGEST, "circuitSha256": DIGEST, "circuitBytes": int,
        "planSha256": DIGEST, "manifestSha256": DIGEST,
        "expected": {"verifierSha256": DIGEST, "stateSha256": DIGEST},
        "stops": {"A": STOP, "B": STOP}}
UNCHECKED = ("planSha256, manifestSha256", "addresses, blocks and transactions",
             "heights and state digests, except their agreement with each other")


def require(holds, reason):
    if not holds:
        raise SystemExit(f"stop trace: {reason}")


def digest(data):
    return sha256(data).hexdigest()


def read(root, name):
    return json.loads((root / name).read_text())


def fit(value, form, place="live"):
    """Refuse a value with another form: a missing or added entry, another type or another text."""
    if isinstance(form, dict):
        require(isinstance(value, dict), f"{place} is missing")
        missing = sorted(form.keys() - value.keys())
        require(not missing, f"{place}.{missing and missing[0]} is missing")
        require(form.keys() == value.keys(), f"{place} has another entry")
        for key, item in form.items():
            fit(value[key], item, f"{place}.{key}")
    elif form is int:
        require(type(value) is int and value > 0, f"{place} is no positive number")
    else:
        require(isinstance(value, str) and re.fullmatch(form, value), f"{place} has another text")


def readbacks(live):
    """Refuse a run whose installed key or first state is not the one expected before the start."""
    expected = live["expected"]
    require(expected["verifierSha256"] == VERIFIER, "the expected key is not the key of the circuit")
    first, second = live["stops"]["A"], live["stops"]["B"]
    for name, stop in live["stops"].items():
        for entry in (deploy := stop["deploy"], call := stop["stop"]):
            require(entry["verifierSha256"] == expected["verifierSha256"],
                    f"stop {name}: the installed key is not the expected key")
            require(entry["height"] <= entry["readAtHeight"], f"stop {name}: a read before its block")
        require(deploy["stateSha256"] == expected["stateSha256"],
                f"stop {name}: the first state is not the expected first state")
        require(call["stateSha256"] != deploy["stateSha256"], f"stop {name}: the stop changed nothing")
        require(deploy["readAtHeight"] < call["height"],
                f"stop {name}: the readback is not before the first call")
    require(first["stop"]["stateSha256"] == second["stop"]["stateSha256"],
            "the two codes end in different states")
    require(first["address"] != second["address"], "both codes stopped one contract")
    require(first["stop"]["readAtHeight"] < second["deploy"]["height"], "the two runs overlap")


def assumptions(claim):
    """Return the sentences of the signed claim that say what is trusted and not promised."""
    sections = dict(part.split("\n", 1) for part in claim.split("\n## ")[1:])
    limits = [line[2:] for line in sections["What is not promised"].splitlines() if line[:2] == "- "]
    return re.split(r"(?<=\.) ", sections["What you trust"].strip()) + limits


def proved(root):
    """Return the bytes of the circuit that the theorem of this checkout names."""
    texts = {name: (root / "proofs" / name).read_text() for name in LITERAL["IMPORTED"]}
    stated = f"theorem rules : {STATEMENT.removeprefix('EitherKeyRules.')} :=\n"
    require(stated in (root / PROOF).read_text(), f"{PROOF} states another theorem")
    return LITERAL["read_literal"](texts)


def build(root, live):
    """Return the trace of one live run and this repository, or refuse them."""
    fit(live, LIVE)
    readbacks(live)
    claim = (root / ACCEPTED).read_text().partition("\n---\n")[0]
    require(digest(claim.encode()) == CLAIM, f"{ACCEPTED} is not the accepted claim")
    circuit = {"file": "EitherKey.stop.zkir", "bytes": live["circuitBytes"], "sha256": live["circuitSha256"]}
    require("`{file}`, {bytes:,} bytes, SHA-256 {sha256},".format(**circuit) in claim,
            "the run installed another circuit than the claim names")
    literal = proved(root)
    require((len(literal), digest(literal)) == (circuit["bytes"], circuit["sha256"]),
            "the theorem names another circuit")
    files = {name: digest((root / name).read_bytes()) for name in FILES}
    require(files[CONTRACT] == live["contractSha256"], "the run installed another contract")
    kernel, hostile = read(root, KERNEL), read(root, HOSTILE)
    require(kernel["theorem"] == CHECKER["THEOREM"], "the second checker read another theorem")
    require(kernel["axioms"].split() == sorted(CHECKER["AXIOMS"]), "the theorem has other axioms")
    HOSTILES["check_record"](hostile, literal, root)
    require(f"- {hostile['changedCases']:,} changed values for this contract" in claim
            and f"({hostile['casesWithControlContract']:,} cases together" in claim,
            "the hostile test has another number of values than the claim")
    counts = ("commit", "testFiles", "changedCases", "casesWithControlContract", "differences")
    image, found = live["node"].split("@")
    nodes = [row for row in read(root, "midnight-releases.json")["releases"]
             if row.get("images", {}).get(image) == found]
    require(len(nodes) == 1, "the node is no published version")
    target = read(root, f"profiles/{PROFILE}-target.json")
    return {"commit": live["commit"], "operation": "EitherKey.stop", "files": files,
            "circuit": circuit, "theorem": {
                "name": kernel["theorem"], "statement": STATEMENT, "axioms": kernel["axioms"].split(),
                "secondChecker": kernel},
            "hostile": {"record": HOSTILE, "sha256": digest((root / HOSTILE).read_bytes())}
            | {key: hostile[key] for key in counts},
            "target": {key: target[key] for key in ("ledger", "zkir")},
            "node": {key: nodes[0][key] for key in ("version", "ledger")},
            "assumptions": assumptions(claim), "live": live,
            "claim": {"file": ACCEPTED, "sha256": CLAIM}}


def differences(found, expected, place=""):
    """Name each place where a record differs from what this repository gives."""
    if isinstance(found, dict) and isinstance(expected, dict):
        for key in sorted(found.keys() | expected.keys()):
            yield from differences(found.get(key), expected.get(key), f"{place}.{key}".lstrip("."))
    elif json.dumps(found) != json.dumps(expected):
        yield place


def at_commit(root, commit, files):
    """Refuse files that differ from those of a commit. Return whether this clone has the commit."""
    shown = {name: subprocess.run(["git", "-C", str(root), "show", commit + name], check=False,
                                  capture_output=True) for name in ("^{commit}", *map(":".__add__, files))}
    if shown["^{commit}"].returncode:
        return False
    for name, found in files.items():
        require(digest(shown[f":{name}"].stdout) == found,
                f"{name} is another file than in commit {commit[:9]}")
    return True


def check(root, trace):
    """Refuse a trace that this repository does not give. Return what was not checked."""
    expected = build(root, trace.get("live"))
    changed = list(differences(trace, expected))
    require(not changed, f"the record differs from this repository in {', '.join(changed)}")
    files, hostile = trace["files"], trace["hostile"]
    commits = {trace["commit"]: files, trace["theorem"]["secondChecker"]["commit"]: files}
    commits[hostile["commit"]] = commits.get(hostile["commit"], {}) | hostile["testFiles"]
    absent = [commit for commit, held in commits.items() if not at_commit(root, commit, held)]
    return [*UNCHECKED, *(f"commit {commit}, which this clone does not have" for commit in absent)]


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "write":
        trace = build(ROOT, read(ROOT, sys.argv[2]))
        unchecked = check(ROOT, trace)
        require(not any(row.startswith("commit") for row in unchecked), "a named commit is missing")
        (ROOT / TRACE).write_text(json.dumps(trace, indent=2, ensure_ascii=False) + "\n")
    elif len(sys.argv) == 1:
        trace = read(ROOT, TRACE)
        unchecked = check(ROOT, trace)
    else:
        raise SystemExit(__doc__)
    heights = " and ".join(str(stop["stop"]["height"]) for stop in trace["live"]["stops"].values())
    print(f"PASS the rule, {trace['theorem']['name']}, {trace['hostile']['changedCases']} hostile "
          f"values and the stops in blocks {heights} name one operation and one circuit, "
          f"{trace['circuit']['sha256']}")
    print("Not checked without a new run: " + "; ".join(unchecked))


if __name__ == "__main__":
    main()
