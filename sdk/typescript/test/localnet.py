"""Exercise both SDK workers against separate disposable development ledgers."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys

from replay_evidence import evidence, shared_graph
from replay_host import replay

root = Path(__file__).resolve().parents[3]
work = Path(sys.argv[1]).resolve()
target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
suffix = "dylib" if sys.platform == "darwin" else "so"
disposable_node = runpy.run_path(str(root / "scripts/proofs/replay-bounded-scalars-finality.py"))["disposable_node"]
parameters = Path(os.environ["NOCTIUM_REPLAY_PARAMETERS"]).resolve()


def build_identity():
    package = work / "node_modules/@noctium/sdk"
    files = {
        "archive": work / "sdk.tgz" if (work / "sdk.tgz").exists() else next(work.glob("*.tgz")),
        "nodeAdapter": package / "node/transaction.mjs",
        "transactionCore": package / "typescript/dist/transaction.js",
        "nodeAddon": package / "node/noctium_node.node",
        "browserProvider": target / "examples/browser_localnet_provider",
        "nativeRuntime": target / f"libnoctium_runtime.{suffix}",
        "wasm": work / "web/noctium_witness_bg.wasm",
        "nodeWorker": work / "native.mjs",
        "wasmLoader": work / "web/noctium_witness.js",
        "browserWorker": work / "web/witness-smoke.js",
        "browserAdapter": work / "web/transaction.mjs",
        "browserJournal": work / "web/browser-localnet.js",
        "clientDescriptor": work / "web/client.json",
        "proofParameters": work / "web/srs",
        "fixture": work / "k7.mjs",
        "application": work / "app.ts",
        "recovery": work / "recover.ts",
        "binding": work / "TypedWitness.ScalarWitness.claim.ts",
    }
    pins = {}
    for name, file in files.items():
        with file.open("rb") as stream:
            pins[name] = hashlib.file_digest(stream, "sha256").hexdigest()
    if ((work / "web/k7.mjs").read_bytes() != files["fixture"].read_bytes()
            or pins["browserAdapter"] != "24f8169b2a610f2945678f3c7a0610a7054ad0933b653d077fa40faf90e6cd62"
            or pins["clientDescriptor"] != "a32ed6eddda9926fcfde806d11f5e80b0f374c323c87a39fa81be2205659d6bd"
            or pins["proofParameters"] != "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d"):
        raise ValueError("changed K7 client or proving inputs")
    pins.update(shared_graph(work))
    return pins


pins = build_identity()
operation = (work / "operation.json").read_bytes()
results = []
heads = {}
for drop in (False, True):
    (work / "web/mode.json").write_text(json.dumps({"dropAck": drop}))
    with disposable_node("noctium-sdk-native-") as endpoint:
        node = replay(
            ["node", work / "native.mjs"],
            NOCTIUM_REPLAY_ENDPOINT=endpoint,
            NOCTIUM_REPLAY_RUNTIME=str(target / f"libnoctium_runtime.{suffix}"),
            NOCTIUM_REPLAY_ADDON=str(work / "node_modules/@noctium/sdk/node/noctium_node.node"),
            NOCTIUM_REPLAY_WORK=str(work),
            NOCTIUM_FRESH_APP=str(work / "web/app.js"),
            NOCTIUM_ACK_MODE="lost" if drop else "normal",
            NOCTIUM_REPLAY_APP=str(work / "web/recover.js"),
        )

    with disposable_node("noctium-sdk-web-") as endpoint:
        browser = replay([
            sys.executable, "sdk/web/tests/run-localnet.py", "--web", work / "web",
            "--provider", target / "examples/browser_localnet_provider",
            "--parameters", parameters, "--endpoint", endpoint, "--chrome", os.environ["CHROME"],
        ])

    if (node["fixture"]["addonSha256"] != pins["nodeAddon"]
            or node["fixture"]["runtimeSha256"] != pins["nativeRuntime"]):
        raise ValueError("worker used a different native build")
    results.append(evidence(operation, node, browser, drop))
    # Retain only the public heights validated by evidence().
    heads["dropped" if drop else "normal"] = {
        "node": [node["callReceipt"]["height"], node["acknowledgedHead"],
                 node["callReceipt"]["finalizedHeight"]],
        "browser": [browser["finalizedHeight"], browser["acknowledgedHead"],
                    browser["observedHead"]],
    }

# Recheck the proof and source pins after the last host finishes.
checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
summary = checker["check_live"](work / "scalar-profile", results)
if pins != build_identity() or pins["binding"] != results[0]["operationProfile"]["bindingSha256"]:
    raise ValueError("SDK build changed during replay")
summary.update(buildSha256=pins, finalizedHeads=heads,
               crossedApprovalsRefusedOnBothHosts=True,
               preparedCancellationDurableOnBothHosts=True,
               lostInitialPersistAcknowledgementRecoveredOnBothHosts=True,
               lostPrivateCommitAcknowledgementRecoveredOnBothHosts=True,
               stalePrivateRevisionRejectedOnBothHosts=True)
# Keep stdout limited to the two public scenario records.
print(json.dumps(summary, sort_keys=True), file=sys.stderr)
for result in results:
    print(json.dumps(result), flush=True)
