"""Check Chrome process death after finality and before the second private exchange."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import runpy
import time

import accepted_process_server as server
from browser_process_server import require
import replay_browser_interruption as worker
from replay_evidence import REFUSALS, check_live_host

HERE = Path(__file__).resolve().parent
FILES = ("accepted-process.html", "park-accepted.mjs", "accepted_process_server.py",
         "refused-calls.json")
HEAD = ("finalizedHeight", "finalizedHash")
TAIL = """  const {observed, refusals, secondPrivateRevision} = await checkFollowupWorker(resumed.followup)
  if (collectRecovery) resumed.report.privateRevisions.second = secondPrivateRevision
  return {...resumed.report, ...refusals, followupCommitted: true, followupPrivateCommitInterrupted: dropAck,
    followupReceipt: dropAck ? observed : resumed.followup.receipt}"""


def drivers():
    return {name: worker.sha((HERE / name).read_bytes()) for name in FILES}


def writer(original, fragment):
    # Replace only the handoff to normal recovery. Keep the installed client and WASM unchanged.
    require(original.count(TAIL.encode()) == 1, "writer tail count")
    pause = b'  return parkAccepted(resumed, query.get("runId"))'
    return original.replace(TAIL.encode(), pause) + b"\n" + fragment


def compare(previous, current):
    for row in (previous, current):
        worker.FINALITY["validate_row"](row, "Call", worker.FINALITY["SECOND_CALL_STATE"])
    require(all(current[k] == v for k, v in previous.items() if k not in HEAD), "receipt identity")
    require(int(current["finalizedHeight"]) >= int(previous["finalizedHeight"]), "head regression")
    require((previous["finalizedHeight"] == current["finalizedHeight"]) ==
            (previous["finalizedHash"] == current["finalizedHash"]), "head consistency")


def head(row):
    return {k: row[k] for k in HEAD}


def check_blocks(start, rows, before, retry):
    blocks = [("0", worker.FINALITY["GENESIS"]), (start["height"], start["blockHash"])]
    blocks.extend((row["height"], row["blockHash"]) for row in rows.values())
    blocks.extend((row["finalizedHeight"], row["finalizedHash"]) for row in (*rows.values(), before, retry))
    by_height, by_hash = {}, {}
    for height, digest in blocks:
        require(by_height.setdefault(height, digest) == digest, "conflicting block height")
        require(by_hash.setdefault(digest, height) == height, "reused block hash")


def audited_heads(start, rows, before, retry):
    """Join the accepted and the terminal observation to the audited second Call."""
    rows = worker.FINALITY["validate_continuation"](rows)
    worker.FINALITY["after_start"](rows, start)
    require(before.keys() == retry.keys() == set(HEAD), "head fields")
    require(int(before["finalizedHeight"]) < int(rows["secondCall"]["finalizedHeight"]), "accepted head order")
    compare({**rows["secondCall"], **before}, rows["secondCall"])
    compare(rows["secondCall"], {**rows["secondCall"], **retry})
    check_blocks(start, rows, before, retry)
    return rows


def report(start, rows, before, retry, hashes, writer_pin, build):
    rows = audited_heads(start, rows, before, retry)
    return {"scope": "sdk-browser-process-accepted", "releaseApproved": False,
            **build, "driverSha256": hashes,
            "writerSha256": writer_pin, "start": start, "receipts": rows,
            "acceptedHead": before, "terminalHead": retry, "browserMainProcessKilled": True,
            "boundary": "secondCall-Accepted-before-private-exchange",
            "submissions": {"write": ["deployment", "call", "secondCall"], "recover": []},
            "freshPrivateExchanges": 1, "privateRevisionAfterRecovery": "r2",
            "terminalReloadStable": True, **dict.fromkeys(REFUSALS, True)}


def projection(operation, pins, marker, recovery, observations):
    observed = recovery["observed"]
    require(marker["stage"] == "durableAccepted", "projection stage")
    require(len(observations) == 2, "projection count")
    require(observed == observations[0], "projection observation")
    # The pinned follow-up recovery worker returns only after a fresh commit and terminal reload.
    host = {**marker["first"], **recovery["refusals"], "workerRestarted": True, "followupCommitted": True,
            "followupPrivateCommitInterrupted": True}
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


@contextmanager
def served(web, assets):
    """Serve extra files for one run, then remove them. A changed file fails the run."""
    for name, data in assets.items():
        with (web / name).open("xb") as stream:
            stream.write(data)
    yield
    for name, data in assets.items():
        worker.checked(web / name, worker.sha(data), "served asset")
        (web / name).unlink()


def run(work):
    hashes = drivers()
    node = runpy.run_path(str(worker.PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with worker.prepared(work, worker.harness()) as (operation, pins, build, target, web, cache):
        original = worker.checked(web / "witness-smoke.js", pins["browserWorker"])
        fragment = worker.checked(HERE / "park-accepted.mjs", hashes["park-accepted.mjs"])
        assets = {"accepted-writer.js": writer(original, fragment),
                  "browser-process.html": worker.checked(HERE / "accepted-process.html", hashes["accepted-process.html"])}
        with served(web, assets), node("noctium-accepted-", separate_relay_bridge=True) as endpoint:
            start = worker.FINALITY["capture_start"](endpoint)
            (marker, recovery), observations = server.run(
                web, target / "examples/browser_localnet_provider", endpoint, cache, os.environ["CHROME"], wait_for_head)
            rows = projection(operation, pins, marker, recovery, observations)
            for row in (marker["second"], observations[-1]):
                worker.FINALITY["check_chain"]({"secondCall": row})
            audited = worker.FINALITY["verify_continuation"](
                endpoint, rows, target / "examples/sdk_scalar_receipt_audit", web / "srs", start=start)
    require(drivers() == hashes, "driver hashes")
    return report(start, audited, head(marker["second"]), head(observations[-1]), hashes,
                  worker.sha(assets["accepted-writer.js"]), build)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--live", type=Path, metavar="PREPARED_SDK", required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.live.resolve(strict=True)), sort_keys=True))


if __name__ == "__main__":
    main()
