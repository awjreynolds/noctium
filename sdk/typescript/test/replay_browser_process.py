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


def report(start, rows, harness, hashes, build):
    receipts = worker.FINALITY["validate_continuation"](rows)
    worker.FINALITY["after_start"](receipts, start)
    return {"scope": "sdk-browser-process-interruption", "releaseApproved": False,
            **build, "harnessSha256": harness, "driverSha256": hashes, "start": start,
            "boundary": "initialRetry-after-Uncertain", "receipts": receipts, **dict.fromkeys(FLAGS, True),
            "submissions": {"write": ["deployment", "call"], "recover": ["secondCall"]},
            "observedFirstCallBeforeFollowupSubmit": True}


def run(work):
    harness, hashes = worker.harness(), drivers()
    node = runpy.run_path(str(worker.PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with worker.prepared(work, harness) as (operation, pins, build, target, web, cache):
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
    return report(start, audited, harness, hashes, build)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--live", type=Path, metavar="PREPARED_SDK", required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.live.resolve(strict=True)), sort_keys=True))


if __name__ == "__main__":
    main()
