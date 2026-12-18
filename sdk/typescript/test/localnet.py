"""Exercise both SDK workers against separate disposable development ledgers."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys

from replay_build import build_identity
from replay_evidence import evidence
from replay_host import replay
from replay_versions import capture_versions
from replay_corpus import PROTOCOLS, audit_fields

root = Path(__file__).resolve().parents[3]
work = Path(sys.argv[1]).resolve()
target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
suffix = "dylib" if sys.platform == "darwin" else "so"
disposable_node = runpy.run_path(str(root / "scripts/proofs/replay-bounded-scalars-finality.py"))["disposable_node"]
finality = runpy.run_path(str(root / "scripts/proofs/check-sdk-scalar-finality.py"))
auditor = target / "examples/sdk_scalar_receipt_audit"
parameters = Path(os.environ["NOCTIUM_REPLAY_PARAMETERS"]).resolve()


def supplement_identity():
    checker = runpy.run_path(str(root / "scripts/proofs/check-sdk-supplement.py"))
    path = work / "scalar-profile/sdk-supplement.json"
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != checker["REPORT"] or path.read_bytes() != (root / "docs/development/sdk-supplement.json").read_bytes():
        raise ValueError("unexpected SDK supplement")
    return digest


versions = capture_versions()
protocols = json.loads((work / "protocols.json").read_bytes())
if protocols != PROTOCOLS or any(type(v) is not int for v in protocols.values()):
    raise ValueError("unexpected installed SDK protocol versions")
pins = build_identity(work, target)
supplement = supplement_identity()
operation = (work / "operation.json").read_bytes()
results = []
heads = {}
receipts = {}
starts = {}
for drop in (False, True):
    (work / "web/mode.json").write_text(json.dumps({"dropAck": drop}))
    with disposable_node("noctium-sdk-native-", separate_relay_bridge=True) as endpoint:
        node_start = finality["capture_start"](endpoint)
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

        node_pair = finality["verify"](endpoint, node["finality"], auditor, work / "web/srs", start=node_start)
        for label, key in (("deployment", "deploymentReceipt"), ("call", "callReceipt")):
            if any(node[key][field] != value for field, value in node_pair[label].items()):
                raise ValueError("inconsistent Node receipt projection")

    with disposable_node("noctium-sdk-web-", separate_relay_bridge=True) as endpoint:
        browser_start = finality["capture_start"](endpoint)
        browser = replay([
            sys.executable, "sdk/web/tests/run-localnet.py", "--web", work / "web",
            "--provider", target / "examples/browser_localnet_provider",
            "--parameters", parameters, "--endpoint", endpoint, "--chrome", os.environ["CHROME"],
        ])

        browser_pair = finality["verify"](endpoint, browser["finality"], auditor, work / "web/srs", start=browser_start)
        if browser_pair["call"]["contractStateSha256"] != browser["digest"]:
            raise ValueError("inconsistent browser receipt projection")

    scenario = "dropped" if drop else "normal"
    starts[scenario] = {"node": node_start, "browser": browser_start}
    receipts[scenario] = {"node": node_pair, "browser": browser_pair}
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
if (versions != capture_versions() or pins != build_identity(work, target) or supplement != supplement_identity()
        or pins["binding"] != results[0]["operationProfile"]["bindingSha256"]):
    raise ValueError("SDK build changed during replay")
summary.update(protocolVersions=protocols, toolVersions=versions, startHeads=starts, buildSha256=pins, finalizedHeads=heads, publicReceipts=receipts,
               sdkSupplementSha256=supplement, crossedApprovalsRefusedOnBothHosts=True,
               preparedCancellationDurableOnBothHosts=True,
               preparedProgressInterruptedOnBothHosts=True, committedProgressInterruptedOnBothHosts=True,
               lostInitialPersistAcknowledgementRecoveredOnBothHosts=True,
               lostPrivateCommitAcknowledgementRecoveredOnBothHosts=True,
               lostTerminalPersistAcknowledgementRecoveredOnBothHosts=True,
               staleJournalRevisionRejectedOnBothHosts=True, stalePrivateRevisionRejectedOnBothHosts=True)
audit_fields(summary, bootstrap=True, current_edition=True)
# Keep stdout limited to the two public scenario records.
print(json.dumps(summary, sort_keys=True), file=sys.stderr)
for result in results:
    print(json.dumps(result), flush=True)
