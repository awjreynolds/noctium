"""Drive the installed inspection bundle on Node or Chrome against disposable Ledger 9."""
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
from replay_versions import capture_non_browser_versions
from replay_evidence import OPERATION_SHA256

HERE = Path(__file__).resolve().parent
ROOT = build.ROOT
PROOFS = ROOT / "scripts/proofs"
INIT = runpy.run_path(str(PROOFS / "replay-sdk-initializer-finality.py"))
require = INIT["require"]
DOCS = ROOT / "docs/development"
RECORD = DOCS / "sdk-node-bundle-inspection-finality.json"
PIN = "964e0d2432d216ae3b1d8a30db2f992b9c02bdeaa57071635770420da304a9a8"
NODE_PIN = "b9ebcff443295b5177b694e16b57103686065e8b0bfe02d0da775d5f0321e7cd"
FRAMES = "inspect-browser-frames.mjs"
BRIDGE = "inspect-chrome-bridge.mjs"
SOURCE = "inspect-browser.mjs"
BUNDLE = "inspect-browser.js"
BINDING = "ConstructorPreflight.inspect.ts"


def inputs(prepared, chrome):
    operation = build.verify_qualification(prepared)
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
    pins = build.build_identity(prepared, target)
    protocols = json.loads((prepared / "protocols.json").read_bytes())
    if chrome:
        build.compare_build(pins, protocols, build.capture_versions(), operation, name=NAMED_CRASH_NAME)
    else:
        raw = build.SDK["head_report"](NAMED_CRASH_NAME)
        require(build.sha(raw) == build.SDK["HEAD_REPORTS"][NAMED_CRASH_NAME], "SDK record")
        record = json.loads(raw)
        versions = {k: v for k, v in record["toolVersions"].items() if k != "chrome"}
        require(capture_non_browser_versions() == versions, "Node tool versions")
        require(build.sha(operation) == OPERATION_SHA256 and pins == record["buildSha256"], "Node SDK build")
        require(json.dumps(protocols, sort_keys=True) == json.dumps(record["protocolVersions"], sort_keys=True),
                "SDK protocols")
    return pins


def stage(prepared, work, pins):
    deployment = json.loads(build.checked(INIT["DEPLOYMENTS"], INIT["DEPLOYMENT_PIN"]))
    build.copy_checked(prepared / "ctor", work / "ctor", deployment["artifactSha256"])
    build.copy_checked(prepared, work, {"sdk-registry.json": deployment["registrySha256"]})
    client = work / "client"
    build.copy_checked(prepared / "node_modules/@noctium/sdk", client / "node_modules/@noctium/sdk",
                       pins["installedFiles"])
    (client / BINDING).write_bytes((work / "ctor/bindings/typescript" / BINDING).read_bytes())
    (client / "package.json").write_text('{"type":"module"}\n')
    (client / SOURCE).write_bytes((HERE / "generated" / SOURCE).read_bytes())
    tools = HERE.parent / "node_modules/.bin"
    subprocess.run([tools / "tsc", "--strict", "--exactOptionalPropertyTypes", "--noUncheckedIndexedAccess",
                    "--target", "ES2022", "--module", "NodeNext", "--lib", "ES2022", BINDING], cwd=client, check=True)
    subprocess.run([tools / "esbuild", SOURCE, "--bundle", "--format=esm", "--platform=browser",
                    "--target=es2022", "--outfile=" + BUNDLE], cwd=client, check=True)
    frames = work / "inspect-abi/constructor.ndjson"
    frames.parent.mkdir()
    with frames.open("xb") as output:
        subprocess.run(["node", HERE / "generated/constructor-frames.mjs", client / BINDING.replace(".ts", ".js")],
                       stdout=output, check=True)
    require(INIT["BUILDER"]["check_frames"](frames) == deployment["typescriptFrames"], "constructor corpus")
    return client


def prepare(work, env):
    cache = Path(env.get("NOCTIUM_CHECKOUT", ROOT))
    INIT["COUNTER"]["FUNDS"]["prepare_parameters"](work, cache=cache)
    srs = cache / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p7"
    subprocess.run(["bash", PROOFS / "check-sdk-initializer-deployment.sh", work, srs],
                   cwd=ROOT, env=env, check=True, stdout=sys.stderr, timeout=1200)
    actions = work / "initializer-deployment/deploy-actions"
    env.update(NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS=str(actions), NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=str(work / "ctor"),
               NOCTIUM_CONSTRUCTOR_PROOF_SRS=str(srs), NOCTIUM_CONSTRUCTOR_DUST_CACHE=str(work / "params"))
    INIT["run_test"]("sdk_initializer_action_preflight", env)
    INIT["run_test"]("sdk_inspection_preflight", env)


BUNDLE_PIN = "d27b33161c21b6861e3f91ef8f825016c02e99f90e7ca7434c4cb69c2c2ba44a"


def identity(chrome):
    sdk = build.SDK["head_report"](NAMED_CRASH_NAME)
    require(build.sha(sdk) == build.SDK["HEAD_REPORTS"][NAMED_CRASH_NAME], "SDK report")
    return {"host": "chrome" if chrome else "node-bundle", "archiveSha256": json.loads(sdk)["buildSha256"]["archive"],
            "nodeRecordSha256": NODE_PIN, "bundleSha256": BUNDLE_PIN,
            "driverSha256": {name: build.sha((HERE / "generated" / name).read_bytes()) for name in (SOURCE, FRAMES, BRIDGE) if chrome or name != BRIDGE}}


def validate(report, chrome=False):
    require(type(report) is dict and set(report) == {"client", "finality"}, "browser fields")
    require(report["client"] == identity(chrome), "browser identity")
    data = report["finality"]
    require(type(data) is dict and type(data.get("deployments")) is list, "browser receipts")
    entries = []
    for entry in data["deployments"]:
        require(type(entry) is dict and set(entry) == {"seedValue", "receipt", "call", "transcriptSha256"},
                "browser inspection fields")
        entries.append({k: entry[k] for k in ("seedValue", "receipt", "call")})
    rows = INIT["validate"]({**data, "deployments": entries}, inspect=True)
    for entry in data["deployments"]:
        require(entry["transcriptSha256"] == INIT["transcript_digest"](entry), "browser transcript")
    node = json.loads(build.checked(DOCS / "sdk-generated-inspection-finality.json", NODE_PIN))
    prior = INIT["validate"](node, generated=True)
    for current, earlier in zip(rows, prior, strict=True):
        for key in ("event", "contractAddress", "contractStateSha256", "contractStateBytes"):
            require(current[key] == earlier[key], "cross-host inspection state")
        for old in prior:
            INIT["AUDIT"]["distinct_receipts"](current, old)
    return rows


def verify_client(client, expected, pins):
    require(identity(expected["host"] == "chrome") == expected, "changed browser inputs")
    for name, digest in expected["driverSha256"].items():
        build.checked(client / name, digest)
    build.checked(client / BUNDLE, BUNDLE_PIN)
    build.verify_stage(client / "node_modules/@noctium/sdk", pins["installedFiles"])


def run(prepared, preflight, chrome=False):
    env = dict(os.environ, CARGO_NET_OFFLINE="true")
    pins = inputs(prepared, chrome)
    expected = identity(chrome)
    with TemporaryDirectory(dir=ROOT / "build/experiments", prefix="chrome-inspect.") as tmp:
        work = Path(tmp)
        client = stage(prepared, work, pins)
        for name in expected["driverSha256"]:
            if name != SOURCE:
                (client / name).write_bytes(build.checked(HERE / "generated" / name, expected["driverSha256"][name]))
        verify_client(client, expected, pins)
        shim = client / FRAMES
        subprocess.run(["node", HERE / "inspect-live-host.mjs", shim], check=True, cwd=client,
                       env=env, stdout=sys.stderr, timeout=180)
        prepare(work, env)
        verify_client(client, expected, pins)
        if preflight:
            return {"liveLedgerRun": False, "releaseCredit": False, "client": expected}
        output = work / "finality.json"
        env.update(NOCTIUM_INSPECT_CLIENT=str(client / (BRIDGE if chrome else FRAMES)), NOCTIUM_CONSTRUCTOR_FINALITY=str(output))
        chain = INIT["COUNTER"]["CHAIN"]
        with chain["disposable_node"]("noctium-inspect-", separate_relay_bridge=True) as endpoint:
            start = INIT["AUDIT"]["capture_start"](endpoint)
            env["NOCTIUM_CONSTRUCTOR_NODE"] = endpoint
            case = "sdk_browser_inspection_funded_finality" if chrome else "sdk_node_bundle_inspection_funded_finality"
            INIT["run_test"](case, env)
            entries = json.loads(output.read_bytes(), object_pairs_hook=INIT["AUDIT"]["unique"])
            report = {"client": expected, "finality": {
                "operation": INIT["operation"](True), "deploymentEvidenceSha256": INIT["DEPLOYMENT_PIN"],
                "genesis": INIT["AUDIT"]["GENESIS"], "releaseCredit": False, "start": start, "deployments": entries}}
            rows = validate(report, chrome)
            INIT["COUNTER"]["check_chain"](rows, start)
        verify_client(client, expected, pins)
        require(inputs(prepared, chrome) == pins, "changed SDK build")
        return report


def review(raw, pin):
    require(build.sha(raw) == pin, "browser record pin")
    record = json.loads(raw, object_pairs_hook=INIT["AUDIT"]["unique"])
    require(raw == (json.dumps(record, sort_keys=True, indent=2) + "\n").encode(), "browser report encoding")
    return validate(record)


def main():
    signal.signal(signal.SIGTERM, INIT["COUNTER"]["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--preflight", type=Path)
    mode.add_argument("--live", type=Path, help="funded bundle replay on Node")
    mode.add_argument("--chrome", type=Path, help="funded replay in a disposable Chrome profile")
    args = parser.parse_args()
    if args.check:
        rows = review(RECORD.read_bytes(), PIN)
        result = {"liveLedgerRun": False, "releaseCredit": False, "nodeBundleReceipts": len(rows),
                  "recordSha256": PIN, "matchedNodeReceipts": len(rows)}
    else:
        result = run((args.preflight or args.live or args.chrome).resolve(strict=True), bool(args.preflight), bool(args.chrome))
    print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
