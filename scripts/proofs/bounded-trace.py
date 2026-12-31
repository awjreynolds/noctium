#!/usr/bin/env python3
"""Check the record of the three ledger runs of step R9d-Bounded, without a network.

  bounded-trace.py join REPORT LIVE   join the two receipts and the GuardedWitness report
  bounded-trace.py try LIVE           check the record of replay-bounded-localnet.sh
  bounded-trace.py write LIVE         check it, then write the two receipts and their digests
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from record_form import COMMIT, DIGEST, Least, fit, read

ROOT = Path(__file__).resolve().parents[2]
GUARDED = runpy.run_path(str(ROOT / "scripts/proofs/replay-guarded-witness-finality.py"))
SCALARS, ESCROW = GUARDED["BOUNDED"], GUARDED["ESCROW"]
CHAIN = SCALARS["CHAIN"]
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
PINS = {name: pin for name, pin in SCALARS["PINS"].items() if name != "profileSha256"}
SOURCE = "examples/BoundedScalars.lean"
GUARDED_CIRCUIT = "runtime/tests/fixtures/guarded-witness/321/GuardedWitness.claim.zkir"
EMISSIONS = "scripts/proofs/reviewed-emissions.json"
RECEIPTS = {"scalars": "docs/development/bounded-scalars-funded-receipt.json",
            "escrow": "docs/development/eligibility-escrow-funded-receipt.json"}
HEIGHT = "[1-9][0-9]{0,18}"
UNCHECKED = ("that the runs happened or that a call is final",
             "that the first GuardedWitness client was dropped, which only the test of the run sees",
             "the bundle manifests", "the states of the contracts",
             "addresses, blocks and transactions, except that no value stands for two things",
             "heights, except their order")
LATER = "the compiler digest of the BoundedScalars receipt, which write compares"


def require(holds, reason):
    if not holds:
        raise SystemExit(f"bounded trace: {reason}")


def compiler_digest(*contracts):
    """Return the digest of the compiler of this commit, for these contracts or for proofs."""
    identity = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
    return identity["compiler_digest"](ROOT, "HEAD", *contracts)


def file_digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def scalars_form(commit):
    return PINS | {
        "address": DIGEST, "compilerDigest": DIGEST, "compilerRevision": commit,
        "finalTotal": 510, "genesis": CHAIN["GENESIS"], "inclusionHash": DIGEST,
        "inclusionHeight": Least(1), "initialTotal": 0, "intentId": DIGEST,
        "manifestSha256": DIGEST, "profile": re.escape(PROFILE), "rejectedBeforeSubmission": True,
        "rejectedExpected": 509, "stateSha256": DIGEST, "transactionId": DIGEST}


def guarded_form():
    def receipt(event):
        return {"blockHash": DIGEST, "height": HEIGHT, "finalizedHash": DIGEST,
                "finalizedHeight": HEIGHT, "extrinsicHash": DIGEST, "extrinsicIndex": Least(0),
                "transactionId": DIGEST, "intentId": DIGEST, "contractAddress": DIGEST,
                "event": event, "contractStateBytes": Least(1), "contractStateSha256": DIGEST}
    plan = read(ROOT / EMISSIONS)["guarded"]["pins"]["GuardedWitness.claim.impact.json"]
    return {"entrypoint": r"GuardedWitness\.claim", "manifestSha256": DIGEST,
            "circuitSha256": file_digest(GUARDED_CIRCUIT),
            "impactSha256": plan["sha256"],
            "parametersSha256": PINS["srsSha256"], "genesis": CHAIN["GENESIS"],
            "deployment": receipt("Deploy")}, receipt("Call")


def escrow_form(commit, compiler):
    bundles = {
        role: {"circuitSha256": circuit, "compilerDigest": compiler, "compilerRevision": commit,
               "impactSha256": plan, "manifestSha256": DIGEST, "srsSha256": ESCROW["SRS"][k],
               "verifierKeySha256": DIGEST}
        for role, (_, k, circuit, plan) in ESCROW["RELATIONS"].items()}
    replayed = ("registryNativeCheckRejected", "registryStateUnchanged",
                "vaultNativeCheckRejected", "vaultStateUnchanged")
    return {
        "bundles": bundles,
        "chain": {"genesis": CHAIN["GENESIS"], "networkId": "undeployed",
                  "profile": re.escape(PROFILE), "specVersion": CHAIN["SPEC_VERSION"],
                  "transactionVersion": CHAIN["TRANSACTION_VERSION"]},
        "event": "Call", "extrinsicHash": DIGEST, "extrinsicIndex": Least(0),
        "finalizedHash": DIGEST, "finalizedHeight": Least(1), "inclusionHash": DIGEST,
        "inclusionHeight": Least(1), "intentId": DIGEST,
        "leanVerifiedStatements": {"registry": {"fields": 40, "sha256": DIGEST},
                                   "vault": {"fields": 87, "sha256": DIGEST}},
        "metadataSha256": CHAIN["RUNTIME"]["metadata"],
        "postFinalReplay": dict.fromkeys(replayed, True),
        "registryAddress": DIGEST, "registryStateSha256": DIGEST,
        "runtimeCodeHash": CHAIN["RUNTIME"]["code"], "transactionId": DIGEST,
        "vaultAddress": DIGEST, "vaultStateSha256": DIGEST}


def check_guarded(report):
    """Refuse a report whose two calls are not those of the replay, in order on one contract."""
    form, call = guarded_form()
    require(isinstance(report, dict) and isinstance(report.get("calls"), list)
            and len(report["calls"]) == 2, "guarded does not hold two calls")
    fit({key: value for key, value in report.items() if key != "calls"}, form, "guarded")
    for place, (expected, revision) in enumerate((("7", "r2"), ("0", "r3"))):
        fit(report["calls"][place], {"expected": expected, "privateRevision": revision,
                                     "receipt": call}, f"guarded.calls.{place}")
    rows = [report["deployment"], *(entry["receipt"] for entry in report["calls"])]
    require(len({row["contractAddress"] for row in rows}) == 1,
            "a guarded call went to another contract")
    require(rows[1]["contractStateSha256"] not in (
        rows[0]["contractStateSha256"], rows[2]["contractStateSha256"]),
        "the first guarded call left the state of another entry")
    previous = 0
    for row in rows:
        height, finalized = int(row["height"]), int(row["finalizedHeight"])
        require(previous < height <= finalized, "the guarded receipts are not in order")
        require(height != finalized or row["blockHash"] == row["finalizedHash"],
                "a height names two blocks")
        previous = finalized
    return rows


def fixed_digests():
    """Return the digests that this checkout gives, not a run."""
    form, _ = guarded_form()
    circuits = [digest for relation in ESCROW["RELATIONS"].values() for digest in relation[2:]]
    return {*PINS.values(), *CHAIN["RUNTIME"].values(), *ESCROW["SRS"].values(), *circuits,
            CHAIN["GENESIS"], form["circuitSha256"], form["impactSha256"]}


def one_meaning(live, rows):
    """Refuse one digest that stands for two things."""
    scalars, escrow = live["scalars"], live["escrow"]
    states = {(row["contractStateSha256"], row["contractStateBytes"]) for row in rows}
    single = [*fixed_digests(), live["guarded"]["manifestSha256"], rows[0]["contractAddress"],
              scalars["compilerDigest"], escrow["bundles"]["vault"]["compilerDigest"],
              *(state for state, _ in states)]
    single += [scalars[name] for name in (
        "address", "inclusionHash", "transactionId", "intentId", "stateSha256", "manifestSha256")]
    single += [escrow[name] for name in (
        "registryAddress", "vaultAddress", "extrinsicHash", "transactionId", "intentId",
        "registryStateSha256", "vaultStateSha256")]
    single += [bundle[name] for bundle in escrow["bundles"].values()
               for name in ("manifestSha256", "verifierKeySha256")]
    single += [entry["sha256"] for entry in escrow["leanVerifiedStatements"].values()]
    single += [row[name] for row in rows for name in ("extrinsicHash", "transactionId", "intentId")]
    blocks = [(row["blockHash"], row["height"]) for row in rows]
    blocks += [(row["finalizedHash"], row["finalizedHeight"]) for row in rows]
    single += [block for block, _ in set(blocks)]
    single += [block for block, _ in {(escrow["inclusionHash"], escrow["inclusionHeight"]),
                                      (escrow["finalizedHash"], escrow["finalizedHeight"])}]
    twice = sorted(value for value, count in Counter(single).items() if count > 1)
    require(not twice, f"{twice and twice[0]} stands for two things")


def check(live, compiler):
    """Refuse a record that the pins of this checkout and its compiler do not give."""
    fit({"commit": live.get("commit") if isinstance(live, dict) else None},
        {"commit": COMMIT}, "live")
    require(live.keys() == {"commit", "node", "scalars", "guarded", "escrow"},
            "live has other entries")
    commit = live["commit"]
    fit(live["node"], re.escape(CHAIN["NODE_IMAGE"]), "node")
    fit(live["scalars"], scalars_form(commit), "scalars")
    fit(live["escrow"], escrow_form(commit, compiler), "escrow")
    escrow = live["escrow"]
    require(escrow["inclusionHeight"] <= escrow["finalizedHeight"],
            "the escrow call was finalized before its block")
    require(escrow["inclusionHeight"] != escrow["finalizedHeight"]
            or escrow["inclusionHash"] == escrow["finalizedHash"], "a height names two blocks")
    one_meaning(live, check_guarded(live["guarded"]))


def check_commit(commit):
    """Refuse a commit that is not in the history of this checkout."""
    done = subprocess.run(["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=ROOT,
                          capture_output=True, check=False)
    require(done.returncode == 0, f"{commit} is not in the history of this checkout")


def join(report, target):
    """Write one record from the receipts of the two replays and the report of the third."""
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    marker = GUARDED["MARKER"]
    rows = [line.removeprefix(marker) for line in report.read_text().splitlines()
            if line.startswith(marker)]
    require(len(rows) == 1, "the GuardedWitness replay did not give one report")
    live = {"commit": commit, "node": CHAIN["NODE_IMAGE"],
            "scalars": read(SCALARS["OUT"] / "receipt.json"), "guarded": json.loads(rows[0]),
            "escrow": read(ESCROW["OUT"] / "receipt.json")}
    target.write_text(json.dumps(live, sort_keys=True, indent=2) + "\n")


def write(live):
    """Write both receipts as the step does, with their digests."""
    require(live["scalars"]["compilerDigest"] == compiler_digest(SOURCE),
            "the BoundedScalars receipt names another compiler than this commit")
    for part, name in RECEIPTS.items():
        (ROOT / name).write_text(json.dumps(live[part], sort_keys=True, indent=2) + "\n")
    subprocess.run([sys.executable, "-B", "scripts/record_pins.py", "write", "bounded"],
                   cwd=ROOT, check=True)


def main():
    require(not sys.flags.optimize, "Python skips the checks of the replays. Unset PYTHONOPTIMIZE")
    if len(sys.argv) == 4 and sys.argv[1] == "join":
        join(Path(sys.argv[2]), Path(sys.argv[3]))
        return
    if len(sys.argv) != 3 or sys.argv[1] not in ("try", "write"):
        raise SystemExit(__doc__)
    live = read(Path(sys.argv[2]))
    check(live, compiler_digest())
    check_commit(live["commit"])
    if sys.argv[1] == "write":
        write(live)
    print("PASS the record has the form, pins and compiler of this checkout, contradicts itself "
          f"nowhere, and names a commit of its history: {live['commit']}")
    print("Not checked: " + "; ".join([*UNCHECKED, *([LATER] if sys.argv[1] == "try" else [])]))


if __name__ == "__main__":
    main()
