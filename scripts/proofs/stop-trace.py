#!/usr/bin/env python3
"""Join the accepted rule, the proof, the hostile values and the live run of the emergency stop.

  stop-trace.py              check docs/development/stop-trace.json, without a network
  stop-trace.py stale        name each record to renew before the step from next to main
  stop-trace.py try LIVE     check the record of replay-either-key-localnet.sh
  stop-trace.py write LIVE   check it and write it to docs/development/stop-trace.json
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from record_form import COMMIT, DIGEST, Least, fit, read
import rebuild_stop_state

ROOT = Path(__file__).resolve().parents[2]
TRACE = "docs/development/stop-trace.json"
KERNEL = "docs/development/either-key-second-kernel.json"
TWO_CODES = "docs/development/two-code-second-kernel.json"
HOSTILE = "docs/development/either-key-hostile.json"
CONTRACT = "examples/EitherKey/Contract.lean"
PROOF = "proofs/EitherKeyProof.lean"
FILES = (CONTRACT, *(f"proofs/EitherKey{part}.lean" for part in (
    "Rules", "Source", "Bytes", "BytesFront", "BytesBack", "Kernel", "View", "Circuit", "Reader",
    "Proof")))
PLAN_FILES = ("proofs/EitherKeyPlan.lean", "tests/EitherKey/PlanRefusals.lean",
              "tests/EitherKey/PlanFields.lean",
              "scripts/proofs/check-either-key-plan.sh")
RESTS = {
    KERNEL: (PROOF, (
        ("tests/either-key-vocabulary.txt and " + KERNEL,
         "bash scripts/proofs/replay-either-key.sh --kernel --record"),
        (TRACE, f"python3 -B scripts/proofs/stop-trace.py write <(jq .live {TRACE})"))),
    TWO_CODES: ("tests/TwoPersonAttempts.lean", (
        (TWO_CODES, "bash scripts/proofs/replay-cell-calls.sh --kernel --record"),
        ("examples/TwoPersonBlind/CLAIM.md",
         "perl -pi -e \"s/(Noctium commit )[0-9a-f]{9}/\\${1}$(jq -r '.commit[:9]' "
         f"{TWO_CODES})/\" examples/TwoPersonBlind/CLAIM.md")))}
SHOWN = 8
ACCEPTED = "examples/EitherKey/CLAIM.md"
CLAIM = "316351831ff8761c22c82a8998960112a70cdd1f084518bab9f6f1285fcd39b5"
VERIFIER = "248de60d9b22ddd4eca92640cf613fc586104962123068f7e6ceb3cff6d03d91"
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
LITERAL = runpy.run_path(str(ROOT / "scripts/proofs/write-either-key-bytes.py"))
HOSTILES = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-hostile.py"))
IMPORTS = runpy.run_path(str(ROOT / "scripts/lean_imports.py"))
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-second-kernel.py"))
STATEMENT = CHECKER["PRINTED"].split(" : ")[1].removesuffix(" := _\n")
NODE = "midnightntwrk/midnight-node"
VERIFIER_FILE = "tests/fixtures/stop-state/verifier-key.bin"
PLAN_FILE = "tests/fixtures/stop-plan/EitherKey.stop.impact.json"
FINGERPRINTS = "docs/development/either-key-state-digests.json"
KEY_REFUSED = "EitherKey: the installed verifier key differs from the offline expectation"
STATE_REFUSED = "EitherKey: the first state differs from the offline expectation"
READBACK = {"height": Least(1), "block": DIGEST, "transaction": DIGEST, "readAtHeight": Least(1),
            "readAtBlock": DIGEST, "stateSha256": DIGEST, "verifierSha256": DIGEST}
STOP = {"address": DIGEST, "stop": READBACK, "secondStop": "StaleState/ReadMismatch/104",
        "deploy": READBACK | {"refused": {"verifierKey": KEY_REFUSED} | dict.fromkeys(
            ("stopped", "fingerprintA", "fingerprintB"), STATE_REFUSED)}}
LIVE = {"commit": COMMIT, "node": f"{NODE}@sha256:{DIGEST}", "profile": re.escape(PROFILE),
        "contractSha256": DIGEST, "circuitSha256": DIGEST, "circuitBytes": Least(1),
        "planSha256": DIGEST, "manifestSha256": DIGEST,
        "expected": {"verifierSha256": DIGEST, "stateSha256": DIGEST},
        "stops": {"A": STOP, "B": STOP}}
FRESH = LIVE | {"fingerprints": {"A": DIGEST, "B": DIGEST}}
SECOND_KERNEL = {"commit": COMMIT, "theorem": re.escape(CHECKER["THEOREM"]), "exportSha256": DIGEST,
                 "declarations": Least(1), "axioms": re.escape(" ".join(sorted(CHECKER["AXIOMS"])))}
UNCHECKED = (
    "that the run happened",
    "at which commit the plan theorem was proved, only that its files are those of this checkout",
    "manifestSha256",
    "the counts and names that come from a run, so a record edited by hand is not found",
    "addresses, blocks and transactions, except that no value stands for two things",
    "heights, except their order",
    f"the two fingerprints, which come from the run, or from its log in {FINGERPRINTS}")


def require(holds, reason):
    if not holds:
        raise SystemExit(f"stop trace: {reason}")


def digest(data):
    return sha256(data).hexdigest()


def rebuilt_states(key, fingerprints):
    """Rebuild both contract states from Midnight's source, without a record or our runtime."""
    codes = [bytes.fromhex(fingerprints[name]) for name in "AB"]
    return [digest(rebuild_stop_state.stop(key, *codes, stopped=stopped))
            for stopped in (False, True)]


def one_meaning(live):
    """Refuse one value for two things, and two blocks at one height."""
    entries = [stop[event] for stop in live["stops"].values() for event in ("deploy", "stop")]
    blocks = {(entry[height], entry[block]) for entry in entries
              for height, block in (("height", "block"), ("readAtHeight", "readAtBlock"))}
    heights, hashes = zip(*blocks, strict=True)
    require(len(blocks) == len(set(heights)) == len(set(hashes)),
            "a height names two blocks, or a block has two heights")
    single = [stop["address"] for stop in live["stops"].values()]
    single += [entry["transaction"] for entry in entries] + [*hashes]
    single += [live[f"{name}Sha256"] for name in ("contract", "circuit", "plan", "manifest")]
    single += {entry["stateSha256"] for entry in entries} | {VERIFIER}
    single += live.get("fingerprints", {}).values()
    twice = sorted({value for value in single if single.count(value) > 1})
    require(not twice, f"{twice and twice[0]} stands for two things")


def readbacks(live, states):
    """Refuse a run whose key or states are not those of the circuit and of the rebuilt states."""
    before, after = states
    expected = live["expected"]
    require(expected["verifierSha256"] == VERIFIER,
            "the expected key is not the key of the circuit")
    require(expected["stateSha256"] == before, "the expected first state is not the rebuilt one")
    for name, stop in live["stops"].items():
        for entry in (deploy := stop["deploy"], call := stop["stop"]):
            require(entry["verifierSha256"] == VERIFIER,
                    f"stop {name}: the installed key is not the expected key")
            require(entry["height"] <= entry["readAtHeight"],
                    f"stop {name}: a read before its block")
        require(deploy["stateSha256"] == before,
                f"stop {name}: the first state is not the rebuilt one")
        require(call["stateSha256"] == after, f"stop {name}: the end state is not the rebuilt one")
        require(deploy["readAtHeight"] < call["height"],
                f"stop {name}: the readback is not before the first call")
    first, second = live["stops"]["A"], live["stops"]["B"]
    require(first["stop"]["readAtHeight"] < second["deploy"]["height"], "the two runs overlap")


def assumptions(claim):
    """Return the sentences of the signed claim that say what is trusted and not promised."""
    sections = dict(part.split("\n", 1) for part in claim.split("\n## ")[1:])
    limits = [line[2:] for line in sections["What is not promised"].splitlines()
              if line[:2] == "- "]
    return re.split(r"(?<=\.) ", sections["What you trust"].strip()) + limits


def proved(root):
    """Return the bytes of the circuit that the theorem of this checkout names."""
    texts = {name: (root / "proofs" / name).read_text() for name in LITERAL["IMPORTED"]}
    stated = f"theorem rules : {STATEMENT.removeprefix('EitherKeyRules.')} :=\n"
    require(stated in (root / PROOF).read_text(), f"{PROOF} states another theorem")
    return LITERAL["read_literal"](texts)


def repository(root):
    """Read what this checkout says about the stop, and refuse records that do not fit it."""
    claim = (root / ACCEPTED).read_text().partition("\n---\n")[0]
    require(digest(claim.encode()) == CLAIM, f"{ACCEPTED} is not the accepted claim")
    literal = proved(root)
    circuit = {"file": "EitherKey.stop.zkir", "bytes": len(literal), "sha256": digest(literal)}
    require("`{file}`, {bytes:,} bytes, SHA-256 {sha256},".format(**circuit) in claim,
            "the theorem names another circuit than the claim")
    kernel, hostile = read(root / KERNEL), read(root / HOSTILE)
    fit(kernel, SECOND_KERNEL, "second checker")
    HOSTILES["check_record"](hostile, literal, root)
    require(f"- {hostile['changedCases']:,} changed values for this contract" in claim
            and f"({hostile['casesWithControlContract']:,} cases together" in claim,
            "the hostile test has another number of values than the claim")
    counts = ("commit", "testFiles", "changedCases", "casesWithControlContract", "differences")
    target = read(root / f"profiles/{PROFILE}-target.json")
    require(f", for Ledger {target['ledger']}." in claim, "the target has another ledger than the claim")
    nodes = {f"{NODE}@{row['images'][NODE]}": {key: row[key] for key in ("version", "ledger")}
             for row in read(root / "midnight-releases.json")["releases"] if NODE in row.get("images", {})}
    network = re.search(r"That network ran Ledger ([^ ;]+);", claim)[1]
    plan = digest((root / PLAN_FILE).read_bytes())
    key = (root / VERIFIER_FILE).read_bytes()
    require(digest(key) == VERIFIER, f"{VERIFIER_FILE} is not the key of the circuit")
    known = read(root / FINGERPRINTS)
    logged = {name: known[f"fingerprint{name}"] for name in "AB"}
    return {"key": key, "fingerprints": logged, "nodes": nodes, "network": network, "plan": plan, "fixed": {
        "operation": "EitherKey.stop", "circuit": circuit,
        "files": {name: digest((root / name).read_bytes()) for name in (*FILES, *PLAN_FILES)},
        "theorem": {"name": kernel["theorem"], "statement": STATEMENT,
                    "axioms": kernel["axioms"].split(), "secondChecker": kernel},
        "hostile": {"record": HOSTILE, "sha256": digest((root / HOSTILE).read_bytes())}
        | {key: hostile[key] for key in counts},
        "target": {key: target[key] for key in ("ledger", "zkir")},
        "assumptions": assumptions(claim),
        "claim": {"file": ACCEPTED, "sha256": CLAIM}}}


def build(facts, live):
    """Return the trace of one live run in this repository, or refuse the run."""
    own = isinstance(live, dict) and "fingerprints" in live
    fit(live, FRESH if own else LIVE, "live")
    fingerprints = live["fingerprints"] if own else facts["fingerprints"]
    readbacks(live, rebuilt_states(facts["key"], fingerprints))
    one_meaning(live)
    fixed = facts["fixed"]
    require((live["circuitBytes"], live["circuitSha256"])
            == (fixed["circuit"]["bytes"], fixed["circuit"]["sha256"]),
            "the run installed another circuit")
    require(fixed["files"][CONTRACT] == live["contractSha256"],
            "the run installed another contract")
    require(live["planSha256"] == facts["plan"], "the run used another plan")
    require(live["node"] in facts["nodes"], "the node is no published version")
    require(facts["nodes"][live["node"]]["ledger"] == facts["network"],
            "the node has another ledger than the claim")
    return fixed | {"commit": live["commit"], "node": facts["nodes"][live["node"]], "live": live}


def differences(found, expected, place="record"):
    """Name each place where a record differs from what this repository gives."""
    if isinstance(found, dict) and isinstance(expected, dict):
        yield from (f"{place}.{key}" for key in sorted(found.keys() ^ expected.keys()))
        for key in sorted(found.keys() & expected.keys()):
            yield from differences(found[key], expected[key], f"{place}.{key}")
    elif json.dumps(found) != json.dumps(expected):
        yield place


def compare(facts, trace):
    """Refuse a trace that these facts and its own live run do not give."""
    require(isinstance(trace, dict), "the record is no object")
    changed = list(differences(trace, build(facts, trace.get("live"))))
    require(not changed, f"another value than this repository gives: {', '.join(changed)}")


def at_commit(root, commit, files):
    """Refuse files that differ from those of a commit. Return whether this clone has the commit."""
    shown = {name: subprocess.run(["git", "-C", str(root), "show", commit + name], check=False,
                                  capture_output=True)
             for name in ("^{commit}", *map(":".__add__, files))}
    if shown["^{commit}"].returncode:
        return False
    for name, found in files.items():
        require(digest(shown[f":{name}"].stdout) == found,
                f"{name} is another file than in commit {commit[:9]}")
    return True


def stale(root, record):
    """Say which files below a theorem changed after its export was recorded, and how to renew."""
    theorem, renewals = RESTS[record]
    commit = read(root / record)["commit"]
    files = [*IMPORTS["below"](root, theorem), *IMPORTS["SETTINGS"]]
    compared = subprocess.run(["git", "-C", str(root), "diff", "--name-only", commit, "--", *files],
                              check=False, capture_output=True, text=True)
    require(not compared.returncode,
            f"{record}: git cannot compare with commit {commit}: {compared.stderr.strip()}")
    changed = compared.stdout.splitlines()
    if not changed:
        return None
    more = f" and {len(changed) - SHOWN} more" if len(changed) > SHOWN else ""
    return "\n".join((
        f"{record} was made at {commit[:9]}, and {', '.join(changed[:SHOWN])}{more} changed below "
        f"{theorem} after that. Renew once, before the step from next to main: commit first, run "
        "these in this order and read the difference:",
        *(f"  {names}\n    {command}" for names, command in renewals)))


def annotation(text):
    """Return a text as one warning line that GitHub shows on the pull request."""
    escaped = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return f"::warning title=Renew before the step to main::{escaped}"


def notes(root):
    """Return a note for each record whose theorem rests on files that changed."""
    found = [text for record in RESTS if (text := stale(root, record))]
    return [*map(annotation, found)] if os.environ.get("GITHUB_ACTIONS") == "true" else found


def check(root, trace):
    """Refuse a trace that this repository does not give. Return what was not checked."""
    compare(repository(root), trace)
    files, hostile = trace["files"], trace["hostile"]
    proofs = {name: files[name] for name in FILES if name != CONTRACT}
    commits = {}
    for commit, held in ((trace["commit"], {CONTRACT: files[CONTRACT]}),
                         (trace["theorem"]["secondChecker"]["commit"], proofs),
                         (hostile["commit"], hostile["testFiles"])):
        commits[commit] = commits.get(commit, {}) | held
    absent = [commit for commit, held in commits.items() if not at_commit(root, commit, held)]
    return [*UNCHECKED, *(f"commit {commit}, which this clone does not have" for commit in absent)]


def new_trace(root, live):
    """Return the trace of a run whose commits are all in this clone."""
    trace = build(repository(root), live)
    unchecked = check(root, trace)
    require(not any(row.startswith("commit") for row in unchecked), "a named commit is missing")
    return trace, unchecked


def main():
    if sys.argv[1:] == ["stale"]:
        sys.stdout.writelines(f"{note}\n" for note in notes(ROOT))
        return
    if len(sys.argv) == 3 and sys.argv[1] in ("try", "write"):
        trace, unchecked = new_trace(ROOT, read(Path(sys.argv[2])))
        if sys.argv[1] == "write":
            (ROOT / TRACE).write_text(json.dumps(trace, indent=2, ensure_ascii=False) + "\n")
    elif len(sys.argv) == 1:
        trace = read(ROOT / TRACE)
        unchecked = check(ROOT, trace)
    else:
        raise SystemExit(__doc__)
    heights = " and ".join(str(stop["stop"]["height"]) for stop in trace["live"]["stops"].values())
    print(f"PASS the rule, {trace['theorem']['name']}, {trace['hostile']['changedCases']} hostile "
          f"values and the stops in blocks {heights} name one operation and one circuit, "
          f"{trace['circuit']['sha256']}")
    print("Not checked: " + "; ".join(unchecked))


if __name__ == "__main__":
    main()
