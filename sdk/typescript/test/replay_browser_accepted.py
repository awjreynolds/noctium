"""Check Chrome process death after finality and before the second private exchange."""
import argparse
import json
import os
from pathlib import Path
import runpy
import time

import accepted_process_server as server
from browser_process_server import require
import replay_browser_interruption as worker
import replay_browser_process as process
from replay_evidence import check_live_host

HERE = Path(__file__).resolve().parent
FILES = ("accepted-process.html", "park-accepted.mjs", "accepted_process_server.py")
HEAD = ("finalizedHeight", "finalizedHash")
TAIL = """  const observed = await checkFollowupWorker(resumed.followup)
  return {...resumed.report, followupCommitted: true, followupPrivateCommitInterrupted: dropAck,
    followupReceipt: dropAck ? observed : resumed.followup.receipt}"""


def drivers():
    return {name: worker.sha((HERE / name).read_bytes()) for name in FILES}


def writer(original, fragment):
    # Replace only the handoff to normal recovery. Keep the installed client and WASM unchanged.
    require(original.count(TAIL.encode()) == 1)
    pause = b'  return parkAccepted(resumed, query.get("runId"))'
    return original.replace(TAIL.encode(), pause) + b"\n" + fragment


def compare(previous, current):
    for row in (previous, current):
        worker.FINALITY["validate_row"](row, "Call", worker.FINALITY["SECOND_CALL_STATE"])
    require(all(current[k] == v for k, v in previous.items() if k not in HEAD))
    require(int(current["finalizedHeight"]) >= int(previous["finalizedHeight"]))
    require((previous["finalizedHeight"] == current["finalizedHeight"]) ==
            (previous["finalizedHash"] == current["finalizedHash"]))


def head(row):
    return {k: row[k] for k in HEAD}


def history():
    parent = worker.review(worker.RECORD.read_bytes(), worker.PIN)
    prior = process.review(process.RECORD.read_bytes(), process.PIN, parent)
    return parent, prior


def check_blocks(start, rows, before, retry):
    blocks = [("0", worker.FINALITY["GENESIS"]), (start["height"], start["blockHash"])]
    blocks.extend((row["height"], row["blockHash"]) for row in rows.values())
    blocks.extend((row["finalizedHeight"], row["finalizedHash"]) for row in (*rows.values(), before, retry))
    by_height, by_hash = {}, {}
    for height, digest in blocks:
        require(by_height.setdefault(height, digest) == digest)
        require(by_hash.setdefault(digest, height) == height)


def report(start, rows, before, retry, hashes):
    parent, prior = history()
    base = json.loads(worker.SDK["head_report"](worker.PROCESSOR_CRASH_NAME))["buildSha256"]
    source = worker.checked(HERE.parents[1] / "web/tests/transaction-replay.mjs", base["browserWorker"])
    emitted = writer(source, worker.checked(HERE / "park-accepted.mjs", hashes["park-accepted.mjs"]))
    rows = worker.FINALITY["validate_continuation"](rows)
    worker.FINALITY["after_start"](rows, start)
    worker.distinct(rows, parent["receipts"], prior["receipts"])
    require(before.keys() == retry.keys() == set(HEAD))
    require(int(before["finalizedHeight"]) < int(rows["secondCall"]["finalizedHeight"]))
    compare({**rows["secondCall"], **before}, rows["secondCall"])
    compare(rows["secondCall"], {**rows["secondCall"], **retry})
    check_blocks(start, rows, before, retry)
    return {"scope": "sdk-browser-process-accepted", "releaseApproved": False,
            "priorProcessSha256": process.PIN, "driverSha256": hashes,
            "writerSha256": worker.sha(emitted), "start": start, "receipts": rows,
            "acceptedHead": before, "terminalHead": retry, "browserMainProcessKilled": True,
            "boundary": "secondCall-Accepted-before-private-exchange",
            "submissions": {"write": ["deployment", "call", "secondCall"], "recover": []},
            "freshPrivateExchanges": 1, "privateRevisionAfterRecovery": "r2",
            "terminalReloadStable": True}


def projection(operation, pins, marker, observed, observations):
    require(marker["stage"] == "durableAccepted" and len(observations) == 2 and observed == observations[0])
    # The pinned follow-up recovery worker returns only after a fresh commit and terminal reload.
    host = dict(marker["first"], workerRestarted=True, followupCommitted=True,
                followupPrivateCommitInterrupted=True)
    pair = check_live_host(operation, "browser", host, True, pins, worker.FINALITY["validate"])
    previous = marker["second"]
    for row in observations:
        compare(previous, row)
        previous = row
    return worker.FINALITY["validate_continuation"]({**pair, "secondCall": observed})


def wait_for_head(accepted):
    worker.FINALITY["validate_row"](accepted, "Call", worker.FINALITY["SECOND_CALL_STATE"])
    deadline = time.monotonic() + 60
    while worker.FINALITY["finalized_tip"]()[0] <= int(accepted["finalizedHeight"]):
        if time.monotonic() >= deadline:
            raise TimeoutError("development ledger did not advance")
        time.sleep(0.5)


def run(work, hashes):
    parent, _ = history()
    node = runpy.run_path(str(worker.PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with worker.prepared(work, parent["harnessSha256"]) as (operation, pins, target, web, cache):
        original = worker.checked(web / "witness-smoke.js", pins["browserWorker"])
        fragment = worker.checked(HERE / "park-accepted.mjs", hashes["park-accepted.mjs"])
        assets = {"accepted-writer.js": writer(original, fragment),
                  "browser-process.html": worker.checked(HERE / "accepted-process.html", hashes["accepted-process.html"])}
        for name, data in assets.items():
            (web / name).write_bytes(data)
        with node("noctium-accepted-", separate_relay_bridge=True) as endpoint:
            start = worker.FINALITY["capture_start"](endpoint)
            (marker, observed), observations = server.run(
                web, target / "examples/browser_localnet_provider", endpoint, cache, os.environ["CHROME"], wait_for_head)
            rows = projection(operation, pins, marker, observed, observations)
            for row in (marker["second"], observations[-1]):
                worker.FINALITY["check_chain"]({"secondCall": row})
            audited = worker.FINALITY["verify_continuation"](
                endpoint, rows, target / "examples/sdk_scalar_receipt_audit", web / "srs", start=start)
        for name, data in assets.items():
            worker.checked(web / name, worker.sha(data))
            (web / name).unlink()
    require(drivers() == hashes)
    return report(start, audited, head(marker["second"]), head(observations[-1]), hashes)


RECORD = worker.ROOT / "docs/development/sdk-browser-accepted-interruption.json"
PIN = "375c5618629cab46cb8e0f942c35055ed1ed4f10e9e8dee221800b81d3d452e0"


def review(raw, pin):
    if worker.sha(raw) != pin:
        raise ValueError("unreviewed accepted interruption report")
    data = json.loads(raw)
    expected = report(data["start"], data["receipts"], data["acceptedHead"], data["terminalHead"], drivers())
    if raw != (json.dumps(expected, sort_keys=True) + "\n").encode():
        raise ValueError("wrong accepted interruption evidence")
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="review the retained public evidence offline")
    mode.add_argument("--live", type=Path, metavar="PREPARED_SDK")
    args = parser.parse_args()
    retained = review(RECORD.read_bytes(), PIN)
    if args.check:
        parent, prior = history()
        totals = worker.distinct(retained["receipts"], parent["receipts"], prior["receipts"])
        result = {"scope": "retained-browser-accepted", "recordSha256": PIN, "releaseApproved": False,
                  "liveLedgerRun": False, "distinctIncludingHistory": totals}
    else:
        result = run(args.live.resolve(strict=True), retained["driverSha256"])
        worker.HOSTS["distinct_receipts"]([retained["receipts"], result["receipts"]])
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
