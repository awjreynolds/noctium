"""Kill Chrome after the follow-up private write and before its acknowledgement."""
import argparse
import json
import os
from pathlib import Path
import runpy

from browser_process_server import require
import replay_browser_accepted as accepted
import replay_browser_interruption as worker

HERE = Path(__file__).resolve().parent


def replace_once(source, old, new):
    require(source.count(old) == 1, "replacement count")
    return source.replace(old, new)


def assets(original):
    hashes = accepted.drivers()
    fragment = worker.checked(HERE / "park-accepted.mjs", hashes["park-accepted.mjs"])
    hook = (HERE / "park-exchanged.mjs").read_bytes()
    require(hook.count(b'stage: "durableExchanged"') == 1, "exchange stage count")
    start = b'  const lockName = "noctium-accepted-" + runId'
    require(fragment.count(start) == 1, "fragment count")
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


def report(start, rows, before, retry, asset_pins, build):
    rows = accepted.audited_heads(start, rows, before, retry)
    return {"scope": "sdk-browser-process-exchanged", "releaseApproved": False,
            **build, "assetsSha256": asset_pins,
            "start": start, "receipts": rows, "acceptedHead": before, "terminalHead": retry,
            "browserMainProcessKilled": True, "boundary": "secondCall-private-write-before-ack",
            "submissions": {"write": ["deployment", "call", "secondCall"], "recover": []},
            "freshPrivateExchangesDuringRecovery": 0, "cachedPrivateExchangesDuringRecovery": 1,
            "privateRevisionBeforeKill": "r2", "privateRevisionAfterRecovery": "r2",
            "terminalReloadStable": True, **dict.fromkeys(accepted.REFUSALS, True)}


def run(work):
    node = runpy.run_path(str(worker.PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with worker.prepared(work, worker.harness()) as (operation, pins, build, target, web, cache):
        original = worker.checked(web / "witness-smoke.js", pins["browserWorker"])
        files = assets(original)
        with accepted.served(web, files), node("noctium-exchanged-", separate_relay_bridge=True) as endpoint:
            start = worker.FINALITY["capture_start"](endpoint)
            (marker, recovery), observations = accepted.server.run(
                web, target / "examples/browser_localnet_provider", endpoint, cache,
                os.environ["CHROME"], accepted.wait_for_head)
            rows = accepted.projection(operation, pins, marker, recovery, observations)
            for row in (marker["second"], observations[-1]):
                worker.FINALITY["check_chain"]({"secondCall": row})
            audited = worker.FINALITY["verify_continuation"](
                endpoint, rows, target / "examples/sdk_scalar_receipt_audit", web / "srs", start=start)
        require(files == assets(original), "exchange assets")
    return report(start, audited, accepted.head(marker["second"]), accepted.head(observations[-1]),
                  {name: worker.sha(data) for name, data in files.items()}, build)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--live", type=Path, metavar="PREPARED_SDK", required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.live.resolve(strict=True)), sort_keys=True))


if __name__ == "__main__":
    main()
