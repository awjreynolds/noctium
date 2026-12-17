"""Exercise both SDK workers against separate disposable development ledgers."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parents[3]
work = Path(sys.argv[1]).resolve()
target = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug"
suffix = "dylib" if sys.platform == "darwin" else "so"
disposable_node = runpy.run_path(str(root / "scripts/proofs/replay-bounded-scalars-finality.py"))["disposable_node"]
parameters = Path(os.environ["NOCTIUM_REPLAY_PARAMETERS"]).resolve()


def replay(args, **env):
    result = subprocess.run(
        args, cwd=root, env={**os.environ, **env}, check=True,
        stdout=subprocess.PIPE, text=True, timeout=480,
    )
    return json.loads(result.stdout)


operation = json.loads((work / "operation.json").read_bytes())
for drop in (False, True):
    (work / "web/mode.json").write_text(json.dumps({"dropAck": drop}))
    with disposable_node("noctium-sdk-native-") as endpoint:
        node = replay(
            ["node", work / "native.mjs"],
            NOCTIUM_REPLAY_ENDPOINT=endpoint,
            NOCTIUM_REPLAY_RUNTIME=str(target / f"libnoctium_runtime.{suffix}"),
            NOCTIUM_REPLAY_ADDON=str(work / "node_modules/@noctium/sdk/node/noctium_node.node"),
            NOCTIUM_REPLAY_WORK=str(work),
            NOCTIUM_FRESH_APP=str(work / "app.mjs"),
            NOCTIUM_ACK_MODE="lost" if drop else "normal",
            NOCTIUM_REPLAY_APP=str(work / "recover.mjs"),
        )

    with disposable_node("noctium-sdk-web-") as endpoint:
        browser = replay([
            sys.executable, "sdk/web/tests/run-localnet.py", "--web", work / "web",
            "--provider", target / "examples/browser_localnet_provider",
            "--parameters", parameters, "--endpoint", endpoint, "--chrome", os.environ["CHROME"],
        ])

    digest = node["finalizedStateSha256"]
    if not (
        digest == "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600"
        and node["profile"] == "midnight-ledger-9-zkir-3.2.1"
        and node["fixture"]["manifestSha256"] == browser["manifestSha256"] == operation["manifestSha256"]
        and browser["planSha256"] == operation["planSha256"]
        and node["lostSubmissionAcknowledgementRecovered"] == drop and node["privateCommitted"]
        and node["recoveredInFreshProcess"] and browser["dropAck"] == drop
        and node["retryCommit"]["privateRevision"] == node["privateRevisionAfterCommit"]
        and browser["workerRestarted"] and browser["recovered"] and browser["staleRejected"] == drop
        and browser["privateCommits"] == 1 and browser["digest"] == digest
    ):
        raise RuntimeError("cross-host recovery or finality mismatch")
    print(json.dumps({
        "operationProfile": operation, "profile": node["profile"], "manifestSha256": node["fixture"]["manifestSha256"],
        "nodeFinalizedHeight": node["callReceipt"]["finalizedHeight"],
        "browserFinalizedHeight": browser["finalizedHeight"], "contractStateSha256": digest,
        "recovered": True, "privateCommitsPerCall": 1, "droppedAcknowledgement": drop,
    }), flush=True)
