"""Kill Chrome after the follow-up private write and before its acknowledgement."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

from browser_process_server import require
import replay_browser_accepted as accepted
import replay_browser_interruption as worker
from replay_corpus import NAMED_CRASH_NAME

HERE = Path(__file__).resolve().parent
RECORD = worker.ROOT / "docs/development/sdk-browser-exchanged-interruption.json"
PIN = "c8983ba7192ac88ec391abbdfec079d0dbe518cee689a18b07834c4c34fd44f6"


def replace_once(source, old, new):
    require(source.count(old) == 1)
    return source.replace(old, new)


def assets(original):
    hashes = accepted.drivers()
    fragment = worker.checked(HERE / "park-accepted.mjs", hashes["park-accepted.mjs"])
    hook = (HERE / "park-exchanged.mjs").read_bytes()
    require(hook.count(b'stage: "durableExchanged"') == 1)
    start = b'  const lockName = "noctium-accepted-" + runId'
    require(fragment.count(start) == 1)
    park = fragment.split(start)[0] + b"  return parkExchanged(runId, first, second, attemptId, accepted)\n}\n"
    writer = accepted.writer(original, park + hook)
    reader = replace_once(original,
        b'    if (dropAck) check(!await journal.read("cas/" + attemptId), "follow-up CAS preceded recovery")',
        b'''    check(dropAck, "expected unacknowledged exchange")
    const saved = await followupRecord(journal, attemptId, transactionId, "Accepted")
    const identity = decode(saved.bytes).identity
    let snapshot
    try { snapshot = await checkExchanged(journal, attemptId, transactionId, identity) }
    finally { saved.bytes.fill(0) }''')
    reader = replace_once(reader, b'? await committedJournal(journal, originals, namespace)',
                          b'? await committedJournal(journal, originals, namespace, 2n, "18")')
    reader = replace_once(reader,
        b'journal.casCounts.created === created + Number(dropAck) && journal.casCounts.cached === cached',
        b'''journal.casCounts.created === created && journal.casCounts.cached === cached + 1 &&
      await checkExchanged(journal, attemptId, transactionId, identity) === snapshot''')
    page = worker.checked(HERE / "accepted-process.html", hashes["accepted-process.html"])
    # Require the new worker signal before mapping to the shared process controller protocol.
    page = replace_once(page, b'marker.stage !== "durableAccepted"', b'marker.stage !== "durableExchanged"')
    page = replace_once(page, b'report(marker, "durableAccepted")',
                        b'report({...marker, stage: "durableAccepted"}, "durableExchanged")')
    page = replace_once(page, b'start("./witness-smoke.js", recoveryResult',
                        b'start("./exchange-reader.js", recoveryResult')
    return {"accepted-writer.js": writer, "exchange-reader.js": reader + b"\n" + hook,
            "browser-process.html": page}


def history():
    prior = accepted.review(accepted.RECORD.read_bytes(), accepted.PIN)
    return [r["receipts"] for r in (*accepted.history(), prior)]


def report(start, rows, before, retry):
    base = worker.SDK["head_report"](NAMED_CRASH_NAME)
    require(worker.sha(base) == worker.SDK["HEAD_REPORTS"][NAMED_CRASH_NAME])
    pin = json.loads(base)["buildSha256"]["browserWorker"]
    files = assets(worker.checked(HERE.parents[1] / "web/tests/transaction-replay.mjs", pin))
    rows = worker.FINALITY["validate_continuation"](rows)
    worker.FINALITY["after_start"](rows, start)
    worker.distinct(rows, *history())
    require(before.keys() == retry.keys() == set(accepted.HEAD))
    require(int(before["finalizedHeight"]) < int(rows["secondCall"]["finalizedHeight"]))
    accepted.compare({**rows["secondCall"], **before}, rows["secondCall"])
    accepted.compare(rows["secondCall"], {**rows["secondCall"], **retry})
    accepted.check_blocks(start, rows, before, retry)
    return {"scope": "sdk-browser-process-exchanged", "releaseApproved": False,
            "parentSdkSha256": worker.sha(base), "priorProcessSha256": accepted.PIN,
            "assetsSha256": {name: worker.sha(data) for name, data in files.items()},
            "start": start, "receipts": rows, "acceptedHead": before, "terminalHead": retry,
            "browserMainProcessKilled": True, "boundary": "secondCall-private-write-before-ack",
            "submissions": {"write": ["deployment", "call", "secondCall"], "recover": []},
            "freshPrivateExchangesDuringRecovery": 0, "cachedPrivateExchangesDuringRecovery": 1,
            "privateRevisionBeforeKill": "r2", "privateRevisionAfterRecovery": "r2",
            "terminalReloadStable": True}


@contextmanager
def prepared(work):
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"

    def inputs():
        operation = worker.verify_qualification(work)
        pins = worker.build_identity(work, target)
        worker.compare_build(pins, json.loads((work / "protocols.json").read_bytes()),
                             worker.capture_versions(), operation, name=NAMED_CRASH_NAME)
        return operation, pins

    operation, pins = inputs()
    funding = runpy.run_path(str(worker.PROOFS / "replay-eligibility-escrow-funded.py"))
    params = {"bls_midnight_2p13": funding["SRS"][13], **funding["DUST"]}
    drivers = accepted.history()[0]["harnessSha256"]
    with TemporaryDirectory(dir=worker.ROOT / "build/experiments", prefix="browser-exchanged.") as tmp:
        web, cache = Path(tmp) / "web", Path(tmp) / "parameters"
        source = Path(os.environ["NOCTIUM_REPLAY_PARAMETERS"]).resolve()
        for name, pin in params.items():
            copy = cache / name
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(worker.checked((source / name).resolve(strict=True), pin))
        expected = worker.stage(work / "web", web, pins, drivers)
        files = assets(worker.checked(web / "witness-smoke.js", pins["browserWorker"]))
        for name, data in files.items():
            require(name not in expected)
            (web / name).write_bytes(data)
            expected[name] = worker.sha(data)
        worker.verify_stage(web, expected)
        worker.verify_stage(cache, params)
        yield operation, pins, target, web, cache
        worker.verify_stage(web, expected)
        worker.verify_stage(cache, params)
        require(inputs() == (operation, pins) and files == assets((web / "witness-smoke.js").read_bytes()))


def run(work):
    history()
    node = runpy.run_path(str(worker.PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with prepared(work) as (operation, pins, target, web, cache):
        with node("noctium-exchanged-", separate_relay_bridge=True) as endpoint:
            start = worker.FINALITY["capture_start"](endpoint)
            (marker, observed), observations = accepted.server.run(
                web, target / "examples/browser_localnet_provider", endpoint, cache,
                os.environ["CHROME"], accepted.wait_for_head)
            rows = accepted.projection(operation, pins, marker, observed, observations)
            for row in (marker["second"], observations[-1]):
                worker.FINALITY["check_chain"]({"secondCall": row})
            audited = worker.FINALITY["verify_continuation"](
                endpoint, rows, target / "examples/sdk_scalar_receipt_audit", web / "srs", start=start)
    return report(start, audited, accepted.head(marker["second"]), accepted.head(observations[-1]))


def review(raw, pin):
    require(worker.sha(raw) == pin)
    data = json.loads(raw)
    expected = report(data["start"], data["receipts"], data["acceptedHead"], data["terminalHead"])
    require(raw == (json.dumps(expected, sort_keys=True) + "\n").encode())
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--live", type=Path)
    args = parser.parse_args()
    if args.check:
        retained = review(RECORD.read_bytes(), PIN)
        result = {"scope": "retained-browser-exchanged", "recordSha256": PIN, "releaseApproved": False,
                  "liveLedgerRun": False, "distinctIncludingHistory": worker.distinct(retained["receipts"], *history())}
    else:
        result = run(args.live.resolve(strict=True))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
