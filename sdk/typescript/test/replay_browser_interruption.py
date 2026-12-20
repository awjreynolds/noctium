"""Audit a Chrome worker interruption on a disposable development ledger."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

from replay_build import build_identity, compare_build
from replay_corpus import PROCESSOR_CRASH_NAME, ROOT, receipt_chains
from replay_evidence import check_live_host
from replay_host import replay
from replay_qualification import verify_qualification
from replay_versions import capture_versions

HERE = Path(__file__).resolve().parent
PROOFS = ROOT / "scripts/proofs"
FINALITY = runpy.run_path(str(PROOFS / "check-sdk-scalar-finality.py"))
HOSTS = runpy.run_path(str(HERE / "check-k7-hosts.py"))
SDK = HOSTS["SDK"]
PARENT = SDK["HEAD_REPORTS"][PROCESSOR_CRASH_NAME]
MANIFEST = "700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc"
HARNESS = {"witness-smoke.html": "interrupt-browser.html",
           "interrupt-browser-writer.mjs": "interrupt-browser-writer.mjs"}
FLAGS = ("workerRestarted", "terminatedAfterUncertainty", "writerLockReleased")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, pin):
    if not path.is_file() or path.resolve() != path:
        raise ValueError("missing or linked input")
    data = path.read_bytes()
    if sha(data) != pin:
        raise ValueError("changed browser input")
    return data


def harness():
    return {name: sha((HERE / source).read_bytes()) for name, source in HARNESS.items()}


def copy_checked(source, dest, pins):
    for name, pin in pins.items():
        target = dest / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(checked(source / name, pin))


def verify_stage(web, expected):
    for name, pin in expected.items():
        checked(web / name, pin)
    actual = {p.relative_to(web).as_posix() for p in web.rglob("*") if not p.is_dir() or p.is_symlink()}
    if actual != expected.keys():
        raise ValueError("unexpected served asset")


def stage_drivers(web, drivers):
    for name, script in HARNESS.items():
        (web / name).write_bytes(checked(HERE / script, drivers[name]))


def stage(source, web, pins, drivers):
    files = {"witness-smoke.js": "browserWorker", "browser-localnet.js": "browserJournal",
             "transaction.mjs": "browserAdapter", "client.json": "clientDescriptor",
             "noctium_witness.js": "wasmLoader", "noctium_witness_bg.wasm": "wasm",
             "srs": "proofParameters", "k7.mjs": "fixture"}
    expected = {name: pins[key] for name, key in files.items()}
    expected.update({key[4:]: value for key, value in pins.items() if key.startswith("web/")})
    manifest = checked(source / "bundle/manifest.json", MANIFEST)
    expected["bundle/manifest.json"] = MANIFEST
    for entry in json.loads(manifest)["entries"]:
        expected["bundle/" + entry["path"]] = entry["sha256"]
    copy_checked(source, web, expected)
    stage_drivers(web, drivers)
    mode = b'{"dropAck":true}'
    (web / "mode.json").write_bytes(mode)
    return expected | drivers | {"mode.json": sha(mode)}


def distinct(receipts, *additional):
    chains = []
    for name, digest in SDK["HEAD_REPORTS"].items():
        raw = SDK["head_report"](name)
        if sha(raw) != digest:
            raise ValueError("changed SDK history")
        record = json.loads(raw)
        if "publicReceipts" in record:
            chains.extend(receipt_chains(record))
    for filename, digest, _, _ in HOSTS["NATIVE_RUNS"].values():
        raw = checked(ROOT / "docs/development" / filename, digest)
        chains.extend(json.loads(raw)["receipts"].values())
    return HOSTS["distinct_receipts"]([*chains, receipts, *additional])


def report(start, receipts, drivers):
    rows = FINALITY["validate_continuation"](receipts)
    FINALITY["after_start"](rows, start)
    distinct(rows)
    return {"scope": "sdk-browser-worker-interruption", "releaseApproved": False,
            "parentReportSha256": PARENT, "harnessSha256": drivers,
            "boundary": "initialRetry-after-Uncertain", "start": start, "receipts": rows,
            **dict.fromkeys(FLAGS, True)}


def projection(operation, host, pins):
    if any(host.get(flag) is not True for flag in FLAGS):
        raise ValueError("missing interrupted writer evidence")
    pair = check_live_host(operation, "browser", host, True, pins, FINALITY["validate"])
    return FINALITY["validate_continuation"]({**pair, "secondCall": host.get("followupReceipt")})


@contextmanager
def prepared(work, drivers):
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"

    def inputs():
        operation = verify_qualification(work)
        pins = build_identity(work, target)
        compare_build(pins, json.loads((work / "protocols.json").read_bytes()), capture_versions(),
                      operation, name=PROCESSOR_CRASH_NAME)
        return operation, pins

    operation, pins = inputs()
    funding = runpy.run_path(str(PROOFS / "replay-eligibility-escrow-funded.py"))
    params = {"bls_midnight_2p13": funding["SRS"][13], **funding["DUST"]}
    with TemporaryDirectory(dir=ROOT / "build/experiments", prefix="browser-interrupt.") as tmp:
        web, cache = Path(tmp) / "web", Path(tmp) / "parameters"
        source = Path(os.environ["NOCTIUM_REPLAY_PARAMETERS"]).resolve()
        for name, pin in params.items():
            path = (source / name).resolve(strict=True)
            copy = cache / name
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(checked(path, pin))
        expected = stage(work / "web", web, pins, drivers)
        verify_stage(web, expected)
        verify_stage(cache, params)
        yield operation, pins, target, web, cache
        verify_stage(web, expected)
        verify_stage(cache, params)
        if inputs() != (operation, pins) or harness() != drivers:
            raise ValueError("browser replay inputs changed")


def run(work, drivers):
    node = runpy.run_path(str(PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with prepared(work, drivers) as (operation, pins, target, web, cache):
        with node("noctium-sdk-interrupt-", separate_relay_bridge=True) as endpoint:
            start = FINALITY["capture_start"](endpoint)
            host = replay([sys.executable, HERE.parents[1] / "web/tests/run-localnet.py",
                           "--web", web, "--provider", target / "examples/browser_localnet_provider",
                           "--endpoint", endpoint, "--parameters", cache, "--chrome", os.environ["CHROME"]])
            rows = projection(operation, host, pins)
            audited = FINALITY["verify_continuation"](
                endpoint, rows, target / "examples/sdk_scalar_receipt_audit", web / "srs", start=start)
        return report(start, audited, drivers)


RECORD = ROOT / "docs/development/sdk-browser-worker-interruption.json"
PIN = "f7802014fa0111b9ba908d54bc75e4ad075865c6d607e7bdd6d80383e041065d"


def review(raw, pin):
    if sha(raw) != pin:
        raise ValueError("unreviewed worker interruption")
    record = json.loads(raw)
    expected = report(record["start"], record["receipts"], harness())
    if raw != (json.dumps(expected, sort_keys=True) + "\n").encode():
        raise ValueError("wrong worker interruption evidence")
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--live", type=Path, metavar="PREPARED_SDK")
    mode.add_argument("--check", action="store_true", help="check the retained public report offline")
    args = parser.parse_args()
    prior = review(RECORD.read_bytes(), PIN)
    if args.check:
        result = {"scope": "retained-browser-interruption", "recordSha256": PIN,
                  "liveLedgerRun": False, "releaseApproved": False,
                  "distinctIncludingHistory": distinct(prior["receipts"])}
    else:
        result = run(args.live.resolve(strict=True), prior["harnessSha256"])
        HOSTS["distinct_receipts"]([prior["receipts"], result["receipts"]])
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
