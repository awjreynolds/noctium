#!/usr/bin/env python3
"""Offline K9 comparison of the packed Node and Chrome proof hosts against Rust."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "sdk/typescript/test"))
from installed.archive import FILES, WASM, verify_archive
from replay_graph import LIVE_GRAPH_SOURCES
from replay_host import unique

ROOT = Path(__file__).resolve().parents[2]
CHAIN_PARAMETERS = "runtime/tests/fixtures/ledger-parameters/development.params"
TEST = ROOT / "sdk/typescript/test"
PINS = runpy.run_path(str(Path(__file__).with_name("stage_scalar_fixture.py")))
MANIFEST, PARAMETERS = PINS["MANIFEST"], PINS["PARAMETERS"]
APP, BINDING, FIXTURE = (LIVE_GRAPH_SOURCES[name] for name in ("application", "binding", "fixture"))
SELECTOR = "packaged_typescript_and_rust_verify_one_scalar_witness_statement"
CALLS = ["cache", "cache", "lookup", "cache", "lookup"]
CAPTURE = "--capture-public-intent"


def require(ok, stage):
    if not ok:
        sys.exit(f"K9 comparison failed during {stage}")


def pinned_copy(source, target, expected):
    data = source.read_bytes()
    require(hashlib.sha256(data).hexdigest() == expected, "SHA-256 check for " + target.name)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return data


def run(stage, *command, cwd=ROOT, **env):
    try:
        return subprocess.run(command, check=True, capture_output=True, cwd=cwd,
                              timeout=900, env={**os.environ, **env}).stdout
    except (OSError, subprocess.SubprocessError):
        sys.exit(f"K9 comparison failed during {stage}")


def setup(work, args):
    archive = work / "sdk.tgz"
    package = work / "node_modules/@noctium/sdk"
    web = work / "web"
    pinned_copy(args.archive, archive, args.archive_sha256)
    pinned_copy(args.runtime, work / "libnoctium_runtime.dylib", args.runtime_sha256)
    pinned_copy(args.fixture / "srs", web / "srs", PARAMETERS)
    for target in (web / "chain.params", work / CHAIN_PARAMETERS):
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / CHAIN_PARAMETERS, target)
    source = args.fixture / "bundle"
    manifest = pinned_copy(source / "manifest.json", web / "bundle/manifest.json", MANIFEST)
    for entry in json.loads(manifest)["entries"]:
        name = entry["path"]
        pinned_copy(source / name, web / "bundle" / name, entry["sha256"])

    # Materialize only the reviewed inventory. Run no package install scripts.
    with tarfile.open(archive, "r:gz") as tar:
        for name in FILES:
            member = tar.getmember("package/" + name)
            require(member.isfile(), "package member check")
            target = package / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as stream:
                target.write_bytes(stream.read())
            if name in WASM:
                shutil.copyfile(target, work / name)
    pins = verify_archive(work, archive)

    compiled = work / "compiled"
    run("binding generation", ROOT / ".lake/build/bin/noctium", "compile", "contracts/WitnessSource.lean",
        "--target", "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", "--emit", "ledger",
        "--emit", "witness", "--bindings", "typescript", "--output", compiled)
    binding = "TypedWitness.ScalarWitness.claim.ts"
    pinned_copy(compiled / "bindings/typescript" / binding, work / binding, BINDING)
    pinned_copy(TEST / "proof/app.ts", work / "app.ts", APP)
    (work / "package.json").write_text('{"type":"module"}')
    run("shared application build", ROOT / "sdk/typescript/node_modules/.bin/tsc", "--strict",
        "--exactOptionalPropertyTypes", "--noUncheckedIndexedAccess", "--module", "NodeNext",
        "--target", "ES2022", "--lib", "ES2022", "--outDir", web, work / binding, work / "app.ts")

    # Both harnesses import the same generated application and fixture definition.
    pinned_copy(TEST / "proof/scalar-fixture.mjs", web / "scalar-fixture.mjs", FIXTURE)
    shutil.copytree(package / "typescript/dist", web / "sdk")
    for name in ("proof.mjs", "proof-worker.mjs"):
        shutil.copyfile(package / "web" / name, web / name)
    shutil.copyfile(ROOT / "sdk/web/tests/proof-replay.mjs", web / "proof-replay.mjs")
    (web / "index.html").write_text(
        '<!doctype html><meta charset="utf-8">'
        '<script type="importmap">{"imports":{"@noctium/sdk":"./sdk/index.js","@noctium/sdk/transaction-host":"./sdk/transaction-host.js"}}</script>'
        '<script type="module" src="./proof-replay.mjs"></script>')
    node = work / "sdk/node"
    (node / "tests").mkdir(parents=True)
    (work / "build/experiments").mkdir(parents=True)
    (work / "sdk/typescript/test").mkdir(parents=True)
    (work / "sdk/typescript/test/proof").symlink_to(web)
    (work / "build/node-sdk").symlink_to(package / "node")
    # Node copies this directory before its deliberate tampering case.
    shutil.copytree(web / "bundle", work / "bundle")
    for name in ("proof.mjs", "proof-worker.mjs"):
        (node / name).symlink_to(package / "node" / name)
    shutil.copyfile(ROOT / "sdk/node/tests/proof-replay.mjs", node / "tests/proof-replay.mjs")
    return pins


def check_host(work, host, output):
    data = (work / f"{host}.intent").read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    expected = {"passed": True, "calls": CALLS, "publicBytes": len(data),
                "publicIntentSha256": digest, "staleReplyRejected": True, "pendingCancellation": True}
    if host == "chrome":
        expected["duplicateVerdictKeysRejected"] = 2
    verdict = json.loads(output, object_pairs_hook=unique)
    require(0 < len(data) <= 65536 and json.dumps(verdict, sort_keys=True) ==
            json.dumps(expected, sort_keys=True), host + " public handoff")
    return digest


def compare(work, args):
    pins = setup(work, args)
    node = run("Node proof", "node", "sdk/node/tests/proof-replay.mjs", work / "web", CAPTURE,
               cwd=work, NOCTIUM_RUNTIME=str(work / "libnoctium_runtime.dylib"),
               NOCTIUM_REPLAY_FIXTURE=str(work))
    chrome = run("Chrome proof", sys.executable, "-B", "sdk/web/tests/proof-replay.py",
                 work / "web", args.chrome, CAPTURE)
    hosts = {host: check_host(work, host, raw) for host, raw in (("node", node), ("chrome", chrome))}
    require(hosts["node"] != hosts["chrome"], "independent randomized intents")
    output = run("Rust proof verification", "bash", "-c",
                 'source scripts/noctium-dev-env.sh && exec cargo +1.100.0 test --locked --offline '
                 '--manifest-path runtime/Cargo.toml '
                 '--test witness_execution_public "$1" -- --ignored --exact --nocapture --color never',
                 "replay", SELECTOR, CARGO_TARGET_DIR=str(work / "cargo"), RUSTUP_AUTO_INSTALL="0",
                 NOCTIUM_TYPESCRIPT_PROOFS=str(work), NOCTIUM_WITNESS_PUBLIC_BUNDLE=str(work / "web/bundle"),
                 NOCTIUM_WITNESS_PUBLIC_PARAMETERS=str(work / "web/srs"),
                 NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256=MANIFEST,
                 NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256=PARAMETERS)
    lines = output.splitlines()
    require(lines.count(f"test {SELECTOR} ... ok".encode()) == 1, "Rust selector")
    [report] = [json.loads(line, object_pairs_hook=unique) for line in lines if line.startswith(b"{")]
    rust_digest = report["rustIntentSha256"]
    require(re.fullmatch("[a-f0-9]{64}", rust_digest) and rust_digest not in hosts.values() and
            report["callbacks"] == CALLS, "Rust reference")
    for host, digest in hosts.items():
        check = report["hosts"][host]
        require(check["publicIntentSha256"] == digest and check["publicStatementFields"] == 22 and
                check["intentEnvelopeChangesRejected"] == 4 and
                check["matchingTranscriptFields"] == 20 and check["individuallyCrossedHeadersRejected"] == 2
                and check["crossedStatementRejected"] is True, host + " statement")
    print(json.dumps({"archiveSha256": args.archive_sha256, "nativeRuntimeSha256": args.runtime_sha256,
                      "wasmSha256": pins["web/noctium_witness_bg.wasm"], "addonSha256": pins["node/noctium_node.node"],
                      "manifestSha256": MANIFEST, "parametersSha256": PARAMETERS,
                      "bindingSha256": BINDING, "applicationSha256": APP, "fixtureSha256": FIXTURE,
                      "rustIntentSha256": rust_digest, "publicIntents": hosts, "callbacksPerHost": len(CALLS),
                      "staleReplyRejected": True, "pendingCancellation": True, "publicStatementFields": 22,
                      "intentEnvelopeChangesRejectedPerHost": 4, "duplicateVerdictKeysRejected": 2,
                      "matchingTranscriptFields": 20, "individuallyCrossedHeadersRejected": 2,
                      "crossedStatementRejected": True}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("archive_sha256")
    parser.add_argument("runtime", type=Path)
    parser.add_argument("runtime_sha256")
    parser.add_argument("fixture", type=Path, help="K9 web directory with bundle and srs")
    parser.add_argument("--chrome", default=os.environ.get("CHROME"), required="CHROME" not in os.environ)
    args = parser.parse_args()
    os.umask(0o077)
    for name in ("CARGO_BUILD_BUILD_DIR", "NODE_OPTIONS", "NODE_PATH", "DYLD_LIBRARY_PATH",
                 "DYLD_FALLBACK_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES"):
        os.environ.pop(name, None)
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="typescript-rust-k7.", dir=scratch) as directory:
        compare(Path(directory), args)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, tarfile.TarError):
        sys.exit("Invalid K9 inputs or public proof report")
