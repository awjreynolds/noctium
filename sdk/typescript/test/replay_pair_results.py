"""Exercise the installed named result host on two independent local Ledger 9 chains."""
import argparse
from itertools import combinations
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

from installed.archive import verify_archive
from replay_corpus import NAMED_CRASH_NAME
from replay_pair_hosts import HERE, ROOT, PAIR, COUNTER, WEB, build, require

AUDIT = PAIR["AUDIT"]
MANIFEST = "67c567a1422a1b84f3df4dacc4015c255f42f0bc2d5eb3c663dae7f51933bbe1"
BINDING = "TypedWitness.PairCallArguments.claim.ts"
BINDING_SHA = "24978e2cf6fac7f90209971f258633b4fd035c17d0c098535166d63ff5d3fff3"
DRIVERS = {"pair.ts": HERE / "proof/pair-result.ts", "pair-config.mjs": HERE / "proof/pair-config.mjs",
           "pair.mjs": ROOT / "sdk/node/tests/pair-result-replay.mjs",
           "witness-smoke.js": ROOT / "sdk/web/tests/pair-result-replay.mjs"}
RECOVERY_DRIVERS = {**DRIVERS, "pair.ts": HERE / "proof/pair-result-recovery.ts",
                    "pair.mjs": ROOT / "sdk/node/tests/pair-result-recovery.mjs",
                    "witness-smoke.js": ROOT / "sdk/web/tests/pair-result-recovery.mjs"}
STATES = {"Deploy": "97010787355adabdff37a673633a7a710473b2854db004242bf2914fbc0a0bbb",
          "Call": "1292bcf4b008bd756b01f466a005f224dad843746c3809568ac26e0e229cbe52"}


AUDIT_RECORD = ROOT / "docs/development/sdk-pair-result-audit.json"
AUDIT_PIN = "aac355d32b404fdc79f876f42e5b829c1b505ef46e86abc2d47b18d36fc5de54"


def inputs(prepared, installed, target):
    operation = build.verify_qualification(prepared)
    pins = build.build_identity(prepared, target)
    build.compare_build(pins, json.loads((prepared / "protocols.json").read_bytes()),
                        build.capture_versions(), operation, name=NAMED_CRASH_NAME)
    archive = installed / "sdk.tgz"
    require(PAIR["file_digest"](archive) == pins["archive"], "changed installed result archive")
    require(verify_archive(installed, archive) == pins["installedFiles"], "changed installed result files")
    return pins


def check_stage(result, files, pins, recovery):
    for name, key in WEB.items():
        require(files[name] == pins[key], "changed result web asset " + name)
    mode = "recovery" if recovery else "uninterrupted"
    record = json.loads(build.checked(AUDIT_RECORD, AUDIT_PIN))[mode]
    expected = {key: value for key, value in record.items() if key not in ("node", "browser")}
    require(json.dumps(result, sort_keys=True) == json.dumps(expected, sort_keys=True),
            "changed result audit inputs")


def stage(work, prepared, bundle, installed, pins, *, recovery=False):
    web = work / "pair-web"
    files = {name: pins[WEB[name]] for name in ("srs", "client.json", "browser-localnet.js", "witness-smoke.html")}
    build.copy_checked(prepared / "web", web, files)
    manifest = build.checked(bundle / "manifest.json", MANIFEST)
    bundle_pins = {row["path"]: row["sha256"] for row in json.loads(manifest)["entries"]}
    bundle_pins["manifest.json"] = MANIFEST
    build.copy_checked(bundle, web / "bundle", bundle_pins)
    files.update({"bundle/" + key: value for key, value in bundle_pins.items()})
    descriptor = json.dumps({"trustedManifestSha256": MANIFEST}).encode()
    (web / "pair-manifest.json").write_bytes(descriptor)
    files["pair-manifest.json"] = build.sha(descriptor)
    source = prepared / "compiled/bindings/typescript" / BINDING
    (work / BINDING).write_bytes(build.checked(source, BINDING_SHA))
    (work / "package.json").write_text('{"type":"module","private":true}')
    package = work / "node_modules/@noctium/sdk"
    members = pins["installedFiles"]
    build.copy_checked(installed / "node_modules/@noctium/sdk", package, members)
    wasm = {name: members["web/" + name] for name in ("noctium_witness.js", "noctium_witness_bg.wasm")}
    build.copy_checked(package / "web", web, wasm)
    files.update(wasm)
    sources = RECOVERY_DRIVERS if recovery else DRIVERS
    drivers = {key: PAIR["file_digest"](path) for key, path in sources.items()}
    for name, path in sources.items():
        data = build.checked(path, drivers[name])
        if name != "witness-smoke.js":
            (work / name).write_bytes(data)
        if name in ("witness-smoke.js", "pair-config.mjs"):
            (web / name).write_bytes(data)
            files[name] = drivers[name]
    tools = HERE.parent / "node_modules/.bin"
    subprocess.run([tools / "tsc", "--strict", "--exactOptionalPropertyTypes", "--noUncheckedIndexedAccess",
                    "--target", "ES2022", "--module", "ESNext", "--moduleResolution", "bundler",
                    "--noEmit", work / "pair.ts"], check=True)
    subprocess.run([tools / "esbuild", "pair.ts", "--bundle", "--platform=neutral", "--format=esm",
                    "--target=es2022", "--outfile=" + str(web / "pair.js")], cwd=work, check=True)
    files["pair.js"] = PAIR["file_digest"](web / "pair.js")
    subprocess.run([tools / "esbuild", "node_modules/@noctium/sdk/web/transaction.mjs", "--bundle", "--platform=browser",
                    "--format=esm", "--target=es2022", "--outfile=" + str(web / "transaction.mjs")], cwd=work, check=True)
    files["transaction.mjs"] = PAIR["file_digest"](web / "transaction.mjs")
    build.verify_stage(web, files)
    return drivers, files


def host(work, target, endpoint, browser, *, recovery=False):
    web = work / "pair-web"
    if browser and recovery:
        return build.replay([sys.executable, "-B", ROOT / "sdk/web/tests/run-localnet.py", "--web", web,
                             "--provider", target / "examples/browser_localnet_provider",
                             "--parameters", os.environ["NOCTIUM_REPLAY_PARAMETERS"], "--endpoint", endpoint,
                             "--chrome", os.environ["CHROME"]])
    if browser:
        return build.replay([sys.executable, "-B", ROOT / "sdk/web/tests/run-pair-result.py", web,
                             target / "examples/browser_localnet_provider", endpoint,
                             os.environ["NOCTIUM_REPLAY_PARAMETERS"], os.environ["CHROME"]])
    suffix = "dylib" if sys.platform == "darwin" else "so"
    return build.replay(["node", work / "pair.mjs"], NOCTIUM_REPLAY_ENDPOINT=endpoint,
                        NOCTIUM_REPLAY_RUNTIME=str(target / f"libnoctium_runtime.{suffix}"),
                        NOCTIUM_REPLAY_ADDON=str(work / "node_modules/@noctium/sdk/node/noctium_node.node"),
                        NOCTIUM_REPLAY_WORK=str(work), NOCTIUM_PAIR_APP=str(web / "pair.js"),
                        NOCTIUM_PAIR_BUNDLE=str(web / "bundle"), NOCTIUM_PAIR_MANIFEST_SHA256=MANIFEST,
                        NOCTIUM_PAIR_CLIENT=str(web / "client.json"))


def validate(report, browser, start, *, recovery=False):
    require(type(browser) is bool and type(recovery) is bool, "invalid host mode")
    count = "recoveries" if recovery else "commits"
    fields = {"deployment", "call", "broadcasts", count, "resultChecked"}
    if browser:
        fields.update(("passed", "workerRestarted"))
    require(type(report) is dict and report.keys() == fields, "wrong result report")
    if browser:
        require(report["passed"] is True and report["workerRestarted"] is recovery, "unexpected restart")
    # Node also reopens the terminal journal. Chrome resumes once in a fresh worker.
    expected = 2 if recovery and not browser else 1
    for key, value in (("broadcasts", 1), (count, expected)):
        require(type(report[key]) is int and report[key] == value, "wrong " + key)
    require(report["resultChecked"] is True, "unchecked named result")
    pair = {}
    for key, event in (("deployment", "Deploy"), ("call", "Call")):
        row = report[key]
        require(type(row) is dict and row.keys() == AUDIT["FIELDS"] | {"contractStateBytes"}, "receipt fields")
        require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == 1482, "state length")
        pair[key] = {field: row[field] for field in AUDIT["FIELDS"]}
        AUDIT["validate_row"](pair[key], event, STATES[event])
    AUDIT["after_start"](pair, start)
    deployment, call = pair["deployment"], pair["call"]
    AUDIT["distinct_receipts"](deployment, call)
    require(deployment["contractAddress"] == call["contractAddress"] and
            AUDIT["number"](deployment["finalizedHeight"]) < AUDIT["number"](call["height"]), "call order")
    return pair


def live(work, target, browser, recovery):
    with COUNTER["CHAIN"]["disposable_node"]("noctium-pair-result-", separate_relay_bridge=True) as endpoint:
        require(endpoint == AUDIT["ENDPOINT"], "unexpected development endpoint")
        start = AUDIT["capture_start"](endpoint)
        report = host(work, target, endpoint, browser, recovery=recovery)
        pair = validate(report, browser, start, recovery=recovery)
        COUNTER["check_chain"]([report["deployment"], report["call"]], start)
        PAIR["audit_pair"](target / "examples/sdk_pair_result_receipt_audit", endpoint,
                           work / "pair-web/srs", pair)
    return {"start": start, "report": report}, pair


def run(prepared, bundle, installed, work, preflight, *, recovery=False):
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
    pins = inputs(prepared, installed, target)
    drivers, files = stage(work, prepared, bundle, installed, pins, recovery=recovery)
    auditor = target / "examples/sdk_pair_result_receipt_audit"
    result = {"auditorSha256": PAIR["file_digest"](auditor),
              "schemaVersion": 1, "releaseCredit": False, "drivers": drivers, "manifestSha256": MANIFEST,
              "bindingSha256": BINDING_SHA, "clientSha256": files["pair.js"],
              "archiveSha256": PAIR["file_digest"](installed / "sdk.tgz")}
    if recovery:
        result["scenario"] = "lost-submit-acknowledgement"
    check_stage(result, files, pins, recovery)
    if preflight:
        return
    rows = []
    for name in ("node", "browser"):
        print("Running " + name, file=sys.stderr, flush=True)
        result[name], pair = live(work, target, name == "browser", recovery)
        rows.extend(pair.values())
        build.checked(auditor, result["auditorSha256"])
        build.verify_stage(work / "pair-web", files)
        build.verify_stage(work / "node_modules/@noctium/sdk", pins["installedFiles"])
        for name, pin in drivers.items():
            if name != "witness-smoke.js":
                build.checked(work / name, pin)
    require(inputs(prepared, installed, target) == pins, "changed result inputs during replay")
    require(rows[0]["contractAddress"] != rows[2]["contractAddress"], "reused deployment")
    for left, right in combinations(rows, 2):
        AUDIT["distinct_receipts"](left, right)
    return result


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key in ("prepared", "bundle", "installed"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--recovery", action="store_true", help="drop the call submission acknowledgement")
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(dir=ROOT / "build/experiments", prefix="pair-result.") as tmp:
        record = run(args.prepared.resolve(strict=True), args.bundle.resolve(strict=True),
                     args.installed.resolve(strict=True), Path(tmp), args.preflight, recovery=args.recovery)
    if record:
        print(json.dumps(record, sort_keys=True, indent=2, allow_nan=False))
