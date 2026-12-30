"""Exercise both SDK workers against separate disposable development ledgers."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys

from replay_build import build_identity
from replay_qualification import verify_qualification
from replay_evidence import check_live_host, check_node_interruption
from replay_host import replay
from replay_versions import capture_versions
from replay_corpus import PROTOCOLS, live_scenario, verify_terminal_workers

root = Path(__file__).resolve().parents[3]
work = Path(sys.argv[1]).resolve()
operation = verify_qualification(work)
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
verify_terminal_workers(pins)
supplement = supplement_identity()
recovery = runpy.run_path(str(root / "scripts/localnet/check-host-recovery.py"))
restarts = {}
results = []
controls = {}
heads = {}
receipts = {}
followups = {}
starts = {}


def audited_calls(endpoint, name, host, start, drop):
    pair = check_live_host(operation, name, host, drop, pins, finality["validate"])
    audited = finality["verify_continuation"](
        endpoint, {**pair, "secondCall": host.get("followupReceipt")}, auditor, work / "web/srs", start=start,
    )
    second = audited.pop("secondCall")
    return audited, second


crash_mode = os.environ.get("NOCTIUM_CRASH_AFTER_ACCEPTANCE", "0")
if crash_mode not in ("0", "1"):
    raise ValueError("invalid Node interruption mode")
for drop in (False, True):
    (work / "web/mode.json").write_text(json.dumps({"dropAck": drop, "collectRecovery": True}))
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

        check_node_interruption(node, drop, crash_mode)
        node_pair, node_second = audited_calls(endpoint, "node", node, node_start, drop)

    with disposable_node("noctium-sdk-web-", separate_relay_bridge=True) as endpoint:
        browser_start = finality["capture_start"](endpoint)
        browser = replay([
            sys.executable, "sdk/web/tests/run-localnet.py", "--web", work / "web",
            "--provider", target / "examples/browser_localnet_provider",
            "--parameters", parameters, "--endpoint", endpoint, "--chrome", os.environ["CHROME"],
        ])

        browser_pair, browser_second = audited_calls(endpoint, "browser", browser, browser_start, drop)

    scenario = "dropped" if drop else "normal"
    restarts[scenario] = {host: recovery["sdk_recovery"](host, report, drop)
                          for host, report in (("node", node), ("browser", browser))}
    starts[scenario] = {"node": node_start, "browser": browser_start}
    receipts[scenario] = {"node": node_pair, "browser": browser_pair}
    followups[scenario] = {"node": node_second, "browser": browser_second}
    result, claims = live_scenario(operation, node, browser, drop, pins)
    results.append(result)
    controls.update(claims)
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
if (operation != verify_qualification(work) or versions != capture_versions()
        or pins != build_identity(work, target) or supplement != supplement_identity()
        or pins["binding"] != results[0]["operationProfile"]["bindingSha256"]):
    raise ValueError("SDK build changed during replay")
summary.update(protocolVersions=protocols, toolVersions=versions, startHeads=starts, buildSha256=pins, finalizedHeads=heads, publicReceipts=receipts,
               followupReceipts=followups, sdkSupplementSha256=supplement, **controls)
if crash_mode == "1":
    summary["nodeTerminatedAfterAcceptance"] = True
if json.dumps(checker["check_publication"](work / "scalar-profile", summary, terminated=crash_mode == "1")) != json.dumps(results):
    raise ValueError("scenario differs from audited receipts")
record = {"qualification": summary, "recovery": restarts}
recovery["check_sdk"](record, summary)
(work / "host-recovery.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
# Keep stdout limited to the two public scenario records.
print(json.dumps(summary, sort_keys=True), file=sys.stderr)
for result in results:
    print(json.dumps(result), flush=True)
