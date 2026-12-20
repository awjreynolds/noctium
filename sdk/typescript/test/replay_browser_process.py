"""Audit a browser process restart with the original provider and IndexedDB profile."""
import argparse
import json
import os
from pathlib import Path
import runpy

import browser_process_server as server
import replay_browser_interruption as worker
from replay_evidence import check_live_host

HERE = Path(__file__).resolve().parent
DRIVERS = ("browser-process.html", "browser_process_driver.py", "browser_process_server.py",
           "replay_browser_interruption.py")
FLAGS = ("workerRestarted", "writerLockAvailableOnRestart", "browserMainProcessKilled", "freshBrowserProcess")


def drivers():
    return {name: worker.sha((HERE / name).read_bytes()) for name in DRIVERS}


def projection(operation, host, pins):
    if any(host.get(key) is not True for key in FLAGS):
        raise ValueError("missing Chrome process restart evidence")
    pair = check_live_host(operation, "browser", host, True, pins, worker.FINALITY["validate"])
    return worker.FINALITY["validate_continuation"]({**pair, "secondCall": host.get("followupReceipt")})


def report(start, rows, parent, hashes):
    receipts = worker.FINALITY["validate_continuation"](rows)
    worker.FINALITY["after_start"](receipts, start)
    worker.distinct(receipts, parent["receipts"])
    return {"scope": "sdk-browser-process-interruption", "releaseApproved": False,
            "workerReportSha256": worker.PIN, "driverSha256": hashes, "start": start,
            "boundary": parent["boundary"], "receipts": receipts, **dict.fromkeys(FLAGS, True),
            "submissions": {"write": ["deployment", "call"], "recover": ["secondCall"]},
            "observedFirstCallBeforeFollowupSubmit": True}


def run(work, parent, hashes):
    node = runpy.run_path(str(worker.PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with worker.prepared(work, parent["harnessSha256"]) as (operation, pins, target, web, cache):
        page = web / "browser-process.html"
        page.write_bytes(worker.checked(HERE / page.name, hashes[page.name]))
        with node("noctium-sdk-process-", separate_relay_bridge=True) as endpoint:
            start = worker.FINALITY["capture_start"](endpoint)
            host, schedule = server.run(web, target / "examples/browser_localnet_provider",
                                        endpoint, cache, os.environ["CHROME"])
            rows = projection(operation, host, pins)
            schedule.verify(rows)
            audited = worker.FINALITY["verify_continuation"](
                endpoint, rows, target / "examples/sdk_scalar_receipt_audit", web / "srs", start=start)
        worker.checked(page, hashes[page.name])
        page.unlink()
    if drivers() != hashes:
        raise ValueError("changed browser process drivers")
    return report(start, audited, parent, hashes)


RECORD = worker.ROOT / "docs/development/sdk-browser-process-interruption.json"
PIN = "79c6335458e46bf8b4dae07830eca170d8d5caefa7f56d5cefaeea9aa601b6e1"


def review(raw, pin, parent):
    if worker.sha(raw) != pin:
        raise ValueError("unreviewed browser process report")
    data = json.loads(raw)
    expected = report(data["start"], data["receipts"], parent, drivers())
    if raw != (json.dumps(expected, sort_keys=True) + "\n").encode():
        raise ValueError("wrong browser process evidence")
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--live", type=Path, metavar="PREPARED_SDK")
    mode.add_argument("--check", action="store_true", help="verify the retained process report offline")
    args = parser.parse_args()
    parent = worker.review(worker.RECORD.read_bytes(), worker.PIN)
    retained = review(RECORD.read_bytes(), PIN, parent)
    if args.check:
        totals = worker.distinct(retained["receipts"], parent["receipts"])
        result = {"scope": "retained-browser-process", "recordSha256": PIN, "liveLedgerRun": False,
                  "releaseApproved": False, "distinctIncludingHistory": totals}
    else:
        result = run(args.live.resolve(strict=True), parent, retained["driverSha256"])
        worker.HOSTS["distinct_receipts"]([retained["receipts"], result["receipts"]])
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
