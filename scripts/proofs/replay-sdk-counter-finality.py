#!/usr/bin/env python3
"""Replay the generated private counter client on two fresh SDK development ledgers."""
import argparse
from itertools import combinations
import json
import os
from pathlib import Path
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COUNTER = runpy.run_path(str(HERE / "replay-private-counter-finality.py"))
AUDIT = COUNTER["AUDIT"]
require = COUNTER["require"]
digest = COUNTER["FUNDS"]["digest"]
SDK = ROOT / "sdk/typescript"
PROOF = SDK / "test/proof"


def validate(report, browser=False):
    fields = {"deployment", "calls", "recoveries", "broadcasts"}
    if browser:
        fields.update({"passed", "workerRestarted"})
    require(type(report) is dict and set(report) == fields, "host fields")
    if browser:
        require(report["passed"] is True and report["workerRestarted"] is True, "worker restart")
    for name in ("recoveries", "broadcasts"):
        require(type(report[name]) is int and report[name] == 2, name)
    require(type(report["calls"]) is list and len(report["calls"]) == 2, "calls")
    rows = [report["deployment"], *report["calls"]]
    for i, row in enumerate(rows):
        require(type(row) is dict and set(row) in (AUDIT["FIELDS"], AUDIT["FIELDS"] | {"contractStateBytes"}),
                "receipt fields")
        if "contractStateBytes" in row:
            require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == 1484, "length")
        AUDIT["validate_row"]({k: row[k] for k in AUDIT["FIELDS"]}, "Call" if i else "Deploy",
                              COUNTER["STATES"][i])
        if i:
            require(row["contractAddress"] == rows[0]["contractAddress"] and
                    int(rows[i - 1]["finalizedHeight"]) < int(row["height"]), "call order")
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
    return rows


def validate_pair(report):
    pins = {"manifestSha256", "sdkSha256", "clientSha256", "configSha256",
            "nodeDriverSha256", "browserDriverSha256"}
    require(type(report) is dict and set(report) == pins | {"node", "browser"} and
            all(COUNTER["digest"](report[key]) for key in pins), "replay identity")
    node = validate(report["node"])
    browser = validate(report["browser"], browser=True)
    require(node[0]["contractAddress"] != browser[0]["contractAddress"], "shared deployment")
    for key in ("transactionId", "extrinsicHash"):
        require(len({row[key] for row in node + browser}) == 6, "reused " + key)


def run(args, **kwargs):
    try:
        return subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=1200, **kwargs).stdout
    except subprocess.CalledProcessError as error:
        if "sdk/web/tests/run-localnet.py" in args and error.stdout:
            stage = json.loads(error.stdout).get("error")
            if isinstance(stage, str) and stage.startswith("counter_") and stage.endswith("_failed"):
                raise ValueError(stage) from error
        raise


def prepare(work, archive):
    bundle = work / "counter-bundle"
    build = json.loads(run(["bash", HERE / "build-private-counter-bundle.sh", bundle]))
    run(["bash", SDK / "test/prepare-replay-build.sh", work, *([archive] if archive else [])])
    return stage(work, build)


def stage(work, build):
    web = work / "counter-web"
    web.mkdir()
    bundle = work / "counter-bundle"
    pin = build["manifestSha256"]
    manifest = bundle / "manifest.json"
    require(pin == digest(manifest), "manifest")
    compiled = work / "counter-compiled"
    run([".lake/build/bin/noctium", "compile", "examples/PrivateStateCounter.lean",
         "--target", "profiles/midnight-ledger-9-zkir-3.2.1-target.json", "--emit", "ledger",
         "--emit", "witness", "--emit", "control", "--bindings", "typescript", "--output", compiled])
    binding = COUNTER["PINS"]["entrypoint"] + ".ts"
    relative = "bindings/typescript/" + binding
    emitted = json.loads((compiled / "noctium.json").read_bytes())
    emitted["artifacts"].remove({"role": "typescriptBinding", "file": relative, "abiVersion": 1,
                                 "sha256": digest(compiled / relative)})
    for entry in json.loads(manifest.read_bytes())["entries"]:
        if entry["role"] == "metadata":
            require(emitted == json.loads((bundle / entry["path"]).read_bytes()), "generated metadata")
        if entry["role"] in {"plan", "witnessBinding", "witnessControl", "circuit"}:
            require(digest(compiled / entry["name"]) == entry["sha256"], "generated operation")
        source = bundle / entry["path"]
        require(digest(source) == entry["sha256"], "bundle payload")
        output = web / "bundle" / entry["path"]
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, output)
    shutil.copyfile(manifest, web / "bundle/manifest.json")
    (web / "counter-manifest.json").write_text(json.dumps({"trustedManifestSha256": pin}))
    for name in ("srs", "client.json", "noctium_witness.js", "noctium_witness_bg.wasm",
                 "browser-localnet.js", "transaction.mjs", "witness-smoke.html"):
        shutil.copyfile(work / "web" / name, web / name)
    require(digest(web / "srs") == AUDIT["SRS"], "SRS")
    shutil.copyfile(compiled / relative, work / binding)
    shutil.copyfile(PROOF / "counter.ts", work / "counter.ts")
    tools = SDK / "node_modules/.bin"
    run(["node", SDK / "test/counter-host.mjs", work / binding])
    run([tools / "tsc", "--strict", "--exactOptionalPropertyTypes", "--noUncheckedIndexedAccess",
         "--target", "ES2022", "--module", "ESNext", "--moduleResolution", "bundler",
         "--noEmit", work / "counter.ts"])
    run([tools / "esbuild", work / "counter.ts", "--bundle", "--platform=neutral", "--format=esm",
         "--target=es2022", "--outfile=" + str(web / "counter.js")])
    for folder in (web, work):
        shutil.copyfile(PROOF / "counter-config.mjs", folder / "counter-config.mjs")
    shutil.copyfile(ROOT / "sdk/node/tests/private-counter-replay.mjs", work / "counter.mjs")
    shutil.copyfile(ROOT / "sdk/web/tests/private-counter-replay.mjs", web / "witness-smoke.js")
    return pin


def replay(work, pin, browser):
    web = work / "counter-web"
    target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
    suffix = "dylib" if sys.platform == "darwin" else "so"
    with COUNTER["CHAIN"]["disposable_node"]("noctium-sdk-counter-", separate_relay_bridge=True) as endpoint:
        start = AUDIT["capture_start"](endpoint)
        if browser:
            raw = run([sys.executable, "-B", "sdk/web/tests/run-localnet.py", "--web", web,
                       "--provider", target / "examples/browser_localnet_provider",
                       "--parameters", os.environ["NOCTIUM_REPLAY_PARAMETERS"], "--endpoint", endpoint,
                       "--chrome", os.environ["CHROME"]])
        else:
            env = dict(os.environ, NOCTIUM_REPLAY_ENDPOINT=endpoint,
                       NOCTIUM_REPLAY_RUNTIME=str(target / f"libnoctium_runtime.{suffix}"),
                       NOCTIUM_REPLAY_ADDON=str(work / "node_modules/@noctium/sdk/node/noctium_node.node"),
                       NOCTIUM_REPLAY_WORK=str(work), NOCTIUM_COUNTER_APP=str(web / "counter.js"),
                       NOCTIUM_COUNTER_BUNDLE=str(work / "counter-bundle"),
                       NOCTIUM_COUNTER_MANIFEST_SHA256=pin, NOCTIUM_COUNTER_CLIENT=str(web / "client.json"))
            raw = run(["node", work / "counter.mjs"], env=env)
        report = json.loads(raw, object_pairs_hook=AUDIT["unique"])
        rows = validate(report, browser)
        # The ledger length is pinned independently even when the host omits the size.
        COUNTER["check_chain"]([dict(row, contractStateBytes=1484) for row in rows], start)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="check and install this SDK archive instead of packing")
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="sdk-counter.") as directory:
        work = Path(directory)
        pin = prepare(work, args.archive)
        if args.preflight:
            return
        [archive] = work.glob("*.tgz")
        web = work / "counter-web"
        report = {"manifestSha256": pin, "sdkSha256": digest(archive),
                  "clientSha256": digest(web / "counter.js"),
                  "configSha256": digest(web / "counter-config.mjs"),
                  "nodeDriverSha256": digest(work / "counter.mjs"),
                  "browserDriverSha256": digest(web / "witness-smoke.js"),
                  "node": replay(work, pin, False), "browser": replay(work, pin, True)}
    validate_pair(report)
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    main()
