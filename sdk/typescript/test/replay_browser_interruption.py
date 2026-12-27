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

from replay_build import build_digests, build_identity, compare_build
from replay_corpus import ROOT
from replay_evidence import check_live_host
from replay_host import replay
from replay_qualification import verify_qualification
from replay_versions import capture_versions

HERE = Path(__file__).resolve().parent
PROOFS = ROOT / "scripts/proofs"
FINALITY = runpy.run_path(str(PROOFS / "check-sdk-scalar-finality.py"))
MANIFEST = runpy.run_path(str(PROOFS / "stage_scalar_fixture.py"))["MANIFEST"]
HARNESS = {"witness-smoke.html": "interrupt-browser.html",
           "interrupt-browser-writer.mjs": "interrupt-browser-writer.mjs"}
FLAGS = ("workerRestarted", "terminatedAfterUncertainty", "writerLockReleased")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, pin, subject="source"):
    if not path.is_file() or path.resolve() != path:
        raise ValueError("missing or linked input")
    data = path.read_bytes()
    if sha(data) != pin:
        raise ValueError(f"changed browser input: {subject}")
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
        checked(web / name, pin, "served asset")
    actual = {p.relative_to(web).as_posix() for p in web.rglob("*") if not p.is_dir() or p.is_symlink()}
    if actual != expected.keys():
        raise ValueError("unexpected served asset")


def stage_drivers(web, drivers):
    for name, script in HARNESS.items():
        (web / name).write_bytes(checked(HERE / script, drivers[name], "driver"))


def stage(source, web, pins, drivers):
    files = {"witness-smoke.js": "browserWorker", "browser-localnet.js": "browserJournal",
             "transaction.mjs": "browserAdapter", "client.json": "clientDescriptor",
             "noctium_witness.js": "wasmLoader", "noctium_witness_bg.wasm": "wasm",
             "srs": "proofParameters", "scalar-fixture.mjs": "fixture"}
    expected = {name: pins[key] for name, key in files.items()}
    expected.update({key[4:]: value for key, value in pins.items() if key.startswith("web/")})
    manifest = checked(source / "bundle/manifest.json", MANIFEST, "manifest")
    expected["bundle/manifest.json"] = MANIFEST
    for entry in json.loads(manifest)["entries"]:
        expected["bundle/" + entry["path"]] = entry["sha256"]
    copy_checked(source, web, expected)
    stage_drivers(web, drivers)
    mode = b'{"dropAck":true}'
    (web / "mode.json").write_bytes(mode)
    return expected | drivers | {"mode.json": sha(mode)}


def report(start, receipts, drivers, build):
    rows = FINALITY["validate_continuation"](receipts)
    FINALITY["after_start"](rows, start)
    return {"scope": "sdk-browser-worker-interruption", "releaseApproved": False,
            **build, "harnessSha256": drivers,
            "boundary": "initialRetry-after-Uncertain", "start": start, "receipts": rows,
            **dict.fromkeys(FLAGS, True)}


def projection(operation, host, pins):
    if any(host.get(flag) is not True for flag in FLAGS):
        raise ValueError("missing interrupted writer evidence")
    pair = check_live_host(operation, "browser", host, True, pins, FINALITY["validate"])
    return FINALITY["validate_continuation"]({**pair, "secondCall": host.get("followupReceipt")})


def inputs(work, target, *, versions=capture_versions):
    """Require a prepared SDK that two independent builds agree on, before any ledger starts."""
    operation = verify_qualification(work)
    pins = build_identity(work, target)
    build = compare_build(pins, json.loads((work / "protocols.json").read_bytes()), operation)
    return operation, pins, {"buildSha256": build, "toolVersions": versions()}


def unrecorded_inputs(work, target):
    """Read a prepared SDK that is about to be described. No ledger may start from it."""
    pins = build_identity(work, target)
    build_digests(pins, json.loads((work / "protocols.json").read_bytes()), verify_qualification(work))
    return pins


@contextmanager
def prepared(work, drivers):
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
    qualified = inputs(work, target)
    operation, pins, build = qualified
    funding = runpy.run_path(str(PROOFS / "replay-eligibility-escrow-funded.py"))
    params = {"bls_midnight_2p12": funding["SRS"][12], **funding["DUST"]}
    with TemporaryDirectory(dir=ROOT / "build/experiments", prefix="browser-interrupt.") as tmp:
        web, cache = Path(tmp) / "web", Path(tmp) / "parameters"
        source = Path(os.environ["NOCTIUM_REPLAY_PARAMETERS"]).resolve()
        for name, pin in params.items():
            path = (source / name).resolve(strict=True)
            copy = cache / name
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(checked(path, pin, "prepared input"))
        expected = stage(work / "web", web, pins, drivers)
        verify_stage(web, expected)
        verify_stage(cache, params)
        yield operation, pins, build, target, web, cache
        verify_stage(web, expected)
        verify_stage(cache, params)
        if inputs(work, target) != qualified or harness() != drivers:
            raise ValueError("browser replay inputs changed")


def run(work):
    drivers = harness()
    node = runpy.run_path(str(PROOFS / "replay-bounded-scalars-finality.py"))["disposable_node"]
    with prepared(work, drivers) as (operation, pins, build, target, web, cache):
        with node("noctium-sdk-interrupt-", separate_relay_bridge=True) as endpoint:
            start = FINALITY["capture_start"](endpoint)
            host = replay([sys.executable, HERE.parents[1] / "web/tests/run-localnet.py",
                           "--web", web, "--provider", target / "examples/browser_localnet_provider",
                           "--endpoint", endpoint, "--parameters", cache, "--chrome", os.environ["CHROME"]])
            rows = projection(operation, host, pins)
            audited = FINALITY["verify_continuation"](
                endpoint, rows, target / "examples/sdk_scalar_receipt_audit", web / "srs", start=start)
        return report(start, audited, drivers, build)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--live", type=Path, metavar="PREPARED_SDK", required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.live.resolve(strict=True)), sort_keys=True))


if __name__ == "__main__":
    main()
