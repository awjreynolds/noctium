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
MAP_SRS = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd"


MAP_FIXTURE = {
    "planSha256": "2fb52c64a53d5f64220b5f3632f037530c2a7da3c5400bd64575469ae03ad6c2",
    "sourceSha256": "97b9294cf37e03249dc2989e6166cd117a3ca6c6cd095294de6255e4962428d4",
    "verifierSha256": "2a4a89f2a9cbd740c334e782358effc9023d95e57008305234b661b9e573e8af",
    "parametersSha256": MAP_SRS,
    "k": 9,
    "releaseCredit": False,
}
MAP_STATES = (
    ("da53fe2d325c0f0f2ed74b94f8efdac15d771a4e7e70bd417c32467288028596", 1527),
    ("66dc74ac19187fa3be4ce9983a9ef2a460bd5a32944d8a9eac11b989f4fe99ef", 1638),
    ("01d73e45479661f86c5920d2ddbd5019ab89fa4e02b2dd85a1479e215ae21f79", 1850),
)


def validate(report, browser=False, *, mapped=False):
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
        state, length = MAP_STATES[i] if mapped else (COUNTER["STATES"][i], 1488)
        if mapped:
            require("contractStateBytes" in row, "missing map state length")
        if "contractStateBytes" in row:
            require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == length, "length")
        AUDIT["validate_row"]({k: row[k] for k in AUDIT["FIELDS"]}, "Call" if i else "Deploy",
                              state)
        if i:
            require(row["contractAddress"] == rows[0]["contractAddress"] and
                    int(rows[i - 1]["finalizedHeight"]) < int(row["height"]), "call order")
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
    return rows


def validate_pair(report, *, mapped=False):
    pins = {"manifestSha256", "sdkSha256", "clientSha256", "configSha256",
            "nodeDriverSha256", "nodeRunnerSha256", "browserDriverSha256"}
    fields = pins | {"node", "browser"}
    if mapped:
        fields.add("mapFixture")
        require(type(report) is dict and json.dumps(report.get("mapFixture"), sort_keys=True)
                == json.dumps(MAP_FIXTURE, sort_keys=True), "map fixture")
    require(type(report) is dict and set(report) == fields and
            all(COUNTER["digest"](report[key]) for key in pins), "replay identity")
    node = validate(report["node"], mapped=mapped)
    browser = validate(report["browser"], browser=True, mapped=mapped)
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


def prepare(work, archive, *, mapped=False):
    bundle = work / "counter-bundle"
    build = json.loads(run(["bash", HERE / "build-private-counter-bundle.sh", bundle, *(["--map"] if mapped else [])]))
    run(["bash", SDK / "test/prepare-replay-build.sh", work, *([archive] if archive else [])])
    return stage(work, build, mapped=mapped)


def validate_map_inputs(build, compiled):
    plan = compiled / (COUNTER["PINS"]["entrypoint"] + ".impact.json")
    require(type(build["k"]) is int and build["k"] == MAP_FIXTURE["k"]
            and build["parametersSha256"] == MAP_SRS
            and build["verifierSha256"] == MAP_FIXTURE["verifierSha256"]
            and digest(ROOT / "contracts/MapCounter.lean") == MAP_FIXTURE["sourceSha256"]
            and digest(plan) == MAP_FIXTURE["planSha256"], "map proof inputs")


def check_metadata(emitted, bundled):
    roles = ["ledger", "witness"]
    require(emitted["roles"] == [*roles, "control", "typescriptBinding"], "generated roles")
    require({**emitted, "roles": roles} == bundled, "generated metadata")


def stage(work, build, *, mapped=False):
    web = work / "counter-web"
    web.mkdir()
    bundle = work / "counter-bundle"
    pin = build["manifestSha256"]
    manifest = bundle / "manifest.json"
    require(pin == digest(manifest), "manifest")
    compiled = work / "counter-compiled"
    source = "contracts/MapCounter.lean" if mapped else "examples/PrivateStateCounter.lean"
    run([".lake/build/bin/noctium", "compile", source,
         "--target", "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", "--emit", "ledger",
         "--emit", "witness", "--emit", "control", "--bindings", "typescript", "--output", compiled])
    binding = COUNTER["PINS"]["entrypoint"] + ".ts"
    relative = "bindings/typescript/" + binding
    emitted = json.loads((compiled / "noctium.json").read_bytes())
    emitted["artifacts"].remove({"role": "typescriptBinding", "file": relative, "abiVersion": 1,
                                 "sha256": digest(compiled / relative)})
    for entry in json.loads(manifest.read_bytes())["entries"]:
        if entry["role"] == "metadata":
            check_metadata(emitted, json.loads((bundle / entry["path"]).read_bytes()))
        if entry["role"] in {"plan", "witnessBinding", "witnessControl", "circuit"}:
            require(digest(compiled / entry["name"]) == entry["sha256"], "generated operation")
        payload = bundle / entry["path"]
        require(digest(payload) == entry["sha256"], "bundle payload")
        output = web / "bundle" / entry["path"]
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(payload, output)
    shutil.copyfile(manifest, web / "bundle/manifest.json")
    (web / "counter-manifest.json").write_text(json.dumps({"trustedManifestSha256": pin}))
    for name in ("srs", "client.json", "noctium_witness.js", "noctium_witness_bg.wasm",
                 "browser-localnet.js", "transaction.mjs", "witness-smoke.html"):
        shutil.copyfile(work / "web" / name, web / name)
    if mapped:
        validate_map_inputs(build, compiled)
        shutil.copyfile(Path(os.environ["NOCTIUM_REPLAY_PARAMETERS"]) / "bls_midnight_2p9", web / "srs")
    require(digest(web / "srs") == (MAP_SRS if mapped else AUDIT["SRS"]), "SRS")
    shutil.copyfile(compiled / relative, work / binding)
    shutil.copyfile(PROOF / "counter.ts", work / "counter.ts")
    tools = SDK / "node_modules/.bin"
    run(["node", SDK / "test/counter-host.mjs", work / binding, *(["--spent-map"] if mapped else [])])
    run([tools / "tsc", "--strict", "--exactOptionalPropertyTypes", "--noUncheckedIndexedAccess",
         "--target", "ES2022", "--module", "ESNext", "--moduleResolution", "bundler",
         "--noEmit", work / "counter.ts"])
    run([tools / "esbuild", work / "counter.ts", "--bundle", "--platform=neutral", "--format=esm",
         "--target=es2022", "--outfile=" + str(web / "counter.js")])
    config = PROOF / "counter-config.mjs"
    if mapped:
        config = work / "map-config.mjs"
        run([tools / "esbuild", PROOF / "counter-map-config.mjs", "--bundle", "--platform=neutral",
             "--format=esm", "--outfile=" + str(config)])
    for folder in (web, work):
        shutil.copyfile(config, folder / "counter-config.mjs")
    shutil.copyfile(ROOT / "sdk/node/tests/private-counter-replay.mjs", work / "counter.mjs")
    shutil.copyfile(ROOT / "sdk/web/tests/private-counter-replay.mjs", web / "witness-smoke.js")
    return pin


def replay(work, pin, browser, *, mapped=False):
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
        rows = validate(report, browser, mapped=mapped)
        # The ledger length is pinned independently even when the host omits the size.
        COUNTER["check_chain"](rows if mapped else [dict(row, contractStateBytes=1488) for row in rows], start)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="check and install this SDK archive instead of packing")
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--map", action="store_true", help="verify the K8 spent-key counter on both hosts")
    args = parser.parse_args()
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="sdk-counter.") as directory:
        work = Path(directory)
        pin = prepare(work, args.archive, mapped=args.map)
        if args.preflight:
            return
        [archive] = work.glob("*.tgz")
        web = work / "counter-web"
        report = {"manifestSha256": pin, "sdkSha256": digest(archive),
                  "clientSha256": digest(web / "counter.js"),
                  "configSha256": digest(web / "counter-config.mjs"),
                  "nodeDriverSha256": digest(work / "counter.mjs"),
                  "nodeRunnerSha256": digest(work / "replay-worker.mjs"),
                  "browserDriverSha256": digest(web / "witness-smoke.js"),
                  "node": replay(work, pin, False, mapped=args.map),
                  "browser": replay(work, pin, True, mapped=args.map)}
        if args.map:
            report["mapFixture"] = MAP_FIXTURE.copy()
    validate_pair(report, mapped=args.map)
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    main()
