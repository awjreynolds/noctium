"""Run the installed PairWitness client on Node and Chrome on distinct Ledger 9 nodes."""
import argparse
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

import replay_browser_interruption as build
from replay_corpus import NAMED_CRASH_NAME

HERE = Path(__file__).resolve().parent
ROOT = build.ROOT
PROOFS = ROOT / "scripts/proofs"
EVIDENCE = runpy.run_path(str(PROOFS / "sdk_pair_host_evidence.py"))
PAIR = EVIDENCE["PUBLIC_AUDIT"]
REPLAY, COUNTER = PAIR["REPLAY"], PAIR["COUNTER"]
require = PAIR["require"]
BINDING = "TypedWitness.PairWitness.claim.ts"
BINDING_SHA = "e78796caeca6a26b1a2e07e93ef114778868b237aba5b570da8019c966b5ab00"
DRIVERS = {"pair.ts": HERE / "proof/pair.ts", "pair-config.mjs": HERE / "proof/pair-config.mjs",
           "pair.mjs": ROOT / "sdk/node/tests/pair-witness-replay.mjs",
           "witness-smoke.js": ROOT / "sdk/web/tests/pair-witness-replay.mjs"}
WEB = {"srs": "proofParameters", "client.json": "clientDescriptor", "browser-localnet.js": "browserJournal",
       "noctium_witness.js": "wasmLoader", "noctium_witness_bg.wasm": "wasm",
       "transaction.mjs": "browserAdapter", "witness-smoke.html": "browserBootstrap"}


def inputs(prepared, bundle, target):
    operation = build.verify_qualification(prepared)
    pins = build.build_identity(prepared, target)
    build.compare_build(pins, json.loads((prepared / "protocols.json").read_bytes()), build.capture_versions(),
                        operation, name=NAMED_CRASH_NAME)
    REPLAY["bundle_inputs"](bundle, prepared / "sdk-registry.json")
    return pins


def stage(work, prepared, bundle, pins):
    web = work / "pair-web"
    files = {name: pins[key] for name, key in WEB.items()}
    build.copy_checked(prepared / "web", web, files)
    manifest = build.checked(bundle / "manifest.json", REPLAY["MANIFEST"])
    bundle_pins = {row["path"]: row["sha256"] for row in json.loads(manifest)["entries"]}
    bundle_pins["manifest.json"] = REPLAY["MANIFEST"]
    build.copy_checked(bundle, web / "bundle", bundle_pins)
    files.update({"bundle/" + key: value for key, value in bundle_pins.items()})
    descriptor = json.dumps({"trustedManifestSha256": REPLAY["MANIFEST"]}).encode()
    (web / "pair-manifest.json").write_bytes(descriptor)
    files["pair-manifest.json"] = build.sha(descriptor)
    source = prepared / "compiled/bindings/typescript" / BINDING
    (work / BINDING).write_bytes(build.checked(source, BINDING_SHA))
    (work / "package.json").write_text('{"type":"module","private":true}')
    build.copy_checked(prepared / "node_modules/@noctium/sdk", work / "node_modules/@noctium/sdk",
                       pins["installedFiles"])
    drivers = {key: PAIR["file_digest"](path) for key, path in DRIVERS.items()}
    for name, path in DRIVERS.items():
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
    build.verify_stage(web, files)
    return drivers, files


def host(work, target, endpoint, browser):
    web = work / "pair-web"
    if browser:
        return build.replay([sys.executable, "-B", ROOT / "sdk/web/tests/run-localnet.py", "--web", web,
                             "--provider", target / "examples/browser_localnet_provider",
                             "--parameters", os.environ["NOCTIUM_REPLAY_PARAMETERS"], "--endpoint", endpoint,
                             "--chrome", os.environ["CHROME"]])
    suffix = "dylib" if sys.platform == "darwin" else "so"
    return build.replay(["node", work / "pair.mjs"], NOCTIUM_REPLAY_ENDPOINT=endpoint,
                        NOCTIUM_REPLAY_RUNTIME=str(target / f"libnoctium_runtime.{suffix}"),
                        NOCTIUM_REPLAY_ADDON=str(work / "node_modules/@noctium/sdk/node/noctium_node.node"),
                        NOCTIUM_REPLAY_WORK=str(work), NOCTIUM_PAIR_APP=str(web / "pair.js"),
                        NOCTIUM_PAIR_BUNDLE=str(web / "bundle"), NOCTIUM_PAIR_MANIFEST_SHA256=REPLAY["MANIFEST"],
                        NOCTIUM_PAIR_CLIENT=str(web / "client.json"))


def live(work, target, browser):
    with COUNTER["CHAIN"]["disposable_node"]("noctium-pair-host-", separate_relay_bridge=True) as endpoint:
        require(endpoint == PAIR["AUDIT"]["ENDPOINT"], "unexpected development endpoint")
        start = PAIR["AUDIT"]["capture_start"](endpoint)
        result = host(work, target, endpoint, browser)
        pair = EVIDENCE["validate_host"](result, browser, start)
        COUNTER["check_chain"]([result["deployment"], result["call"]], start)
        PAIR["audit_pair"](target / "examples/sdk_pair_witness_receipt_audit", endpoint, work / "pair-web/srs", pair)
    return {"start": start, "report": result}, pair


def run(prepared, bundle, work, preflight=False):
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
    pins = inputs(prepared, bundle, target)
    drivers, files = stage(work, prepared, bundle, pins)
    auditor = target / "examples/sdk_pair_witness_receipt_audit"
    audit_pin = PAIR["file_digest"](auditor)
    require(audit_pin == NAMED_AUDITOR, "changed named SDK PairWitness auditor")
    result = {"schemaVersion": 1, "releaseCredit": False, "entrypoint": REPLAY["OPERATION"],
              "archiveSha256": pins["archive"], "bindingSha256": BINDING_SHA,
              "manifestSha256": REPLAY["MANIFEST"], "clientSha256": files["pair.js"],
              "drivers": drivers, "auditorSha256": audit_pin}
    require(files["pair.js"] == NAMED_CLIENT, "changed PairWitness generated client")
    if not preflight:
        pairs = []
        for name in ("node", "browser"):
            print("Running " + name, file=sys.stderr, flush=True)
            result[name], pair = live(work, target, name == "browser")
            pairs.append(pair)
            build.verify_stage(work / "pair-web", files)
        EVIDENCE["validate_distinct"]([*review(RECORD.read_bytes(), PIN), *pairs])
    require(inputs(prepared, bundle, target) == pins and PAIR["file_digest"](auditor) == audit_pin,
            "changed PairWitness SDK inputs")
    build.verify_stage(work / "node_modules/@noctium/sdk", pins["installedFiles"])
    build.checked(work / BINDING, BINDING_SHA)
    for name, path in DRIVERS.items():
        build.checked(path, drivers[name])
        if name != "witness-smoke.js":
            build.checked(work / name, drivers[name])
    return result


RECORD = ROOT / "docs/development/sdk-pair-hosts.json"
PIN = "16939e0a2f3063bbef61184b3a558e471582a4883778474be4ec1e1c83a2ae40"
CLIENT = "05200194345bcf210b37e4e729c99637c8d72c6a18d3b8c641bbb4871644d0b0"
AUDITOR = "b10f123fd97610a4cb6807383140968c81a3a0fcb315518276bb96ea67e9f9b4"


NAMED_RECORD = ROOT / "docs/development/sdk-pair-hosts-named.json"
NAMED_PIN = "12d8b75b1951a09b0bc33cad78ba23b1542f6a41bc3cfd1737bc7f37bf9e56d8"
NAMED_CLIENT = "849887b0784a974f3e5d2ab03b6625f6b9a8108e1b4fb499a5e674409a87761b"
NAMED_AUDITOR = "31cd0ea8990b1de508ebcc4723af216b1b268a095ee315eff48fb68e16b42e10"


def review(raw, pin, *, named=False):
    require(build.sha(raw) == pin, "unreviewed PairWitness host report")
    record = REPLAY["SDK"]["ART"]["strict_json"](raw, "PairWitness hosts")
    edition = NAMED_CRASH_NAME if named else build.PROCESSOR_CRASH_NAME
    source = build.SDK["head_report"](edition)
    require(build.sha(source) == build.SDK["HEAD_REPORTS"][edition], "changed PairWitness SDK report")
    archive = json.loads(source)["buildSha256"]["archive"]
    expected = {"schemaVersion": 1, "releaseCredit": False, "entrypoint": REPLAY["OPERATION"],
                "archiveSha256": archive, "bindingSha256": BINDING_SHA, "manifestSha256": REPLAY["MANIFEST"],
                "clientSha256": NAMED_CLIENT if named else CLIENT,
                "auditorSha256": NAMED_AUDITOR if named else AUDITOR,
                "drivers": {key: PAIR["file_digest"](path) for key, path in DRIVERS.items()}}
    pairs = []
    for name in ("node", "browser"):
        row = record[name]
        require(type(row) is dict and row.keys() == {"start", "report"}, "wrong PairWitness host fields")
        pairs.append(EVIDENCE["validate_host"](row["report"], name == "browser", row["start"]))
        expected[name] = row
    history = review(RECORD.read_bytes(), PIN) if named else []
    EVIDENCE["validate_distinct"]([*history, *pairs])
    require(raw == (json.dumps(expected, sort_keys=True, indent=2) + "\n").encode(),
            "wrong PairWitness host identity")
    return pairs


def main():
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("prepared", type=Path, nargs="?")
    parser.add_argument("bundle", type=Path, nargs="?")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--preflight", action="store_true")
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--check-named", action="store_true")
    args = parser.parse_args()
    if args.check or args.check_named:
        if args.prepared or args.bundle:
            parser.error("--check reads only the retained record")
        if args.check_named:
            review(NAMED_RECORD.read_bytes(), NAMED_PIN, named=True)
            print(json.dumps({"scope": "retained-pair-hosts-named", "liveLedgerRun": False, "releaseCredit": False,
                              "recordSha256": NAMED_PIN, "distinctIncludingNative": {"deployments": 6, "receipts": 12}}))
            return
        review(RECORD.read_bytes(), PIN)
        print(json.dumps({"scope": "retained-pair-hosts", "liveLedgerRun": False, "releaseCredit": False,
                          "recordSha256": PIN, "distinctIncludingNative": {"deployments": 4, "receipts": 8}}))
        return
    if not args.prepared or not args.bundle:
        parser.error("provide the prepared SDK and PairWitness bundle")
    with TemporaryDirectory(dir=ROOT / "build/experiments", prefix="pair-hosts.") as tmp:
        result = run(args.prepared.resolve(strict=True), args.bundle.resolve(strict=True), Path(tmp), args.preflight)
    if not args.preflight:
        print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
