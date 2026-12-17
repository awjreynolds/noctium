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


with disposable_node("noctium-sdk-native-") as endpoint:
    node = replay(
        ["node", "sdk/node/tests/localnet-replay.mjs"],
        NOCTIUM_REPLAY_ENDPOINT=endpoint,
        NOCTIUM_REPLAY_RUNTIME=str(target / f"libnoctium_runtime.{suffix}"),
        NOCTIUM_REPLAY_ADDON=str(root / "build/node-sdk/noctium_node.node"),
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
    node["lostSubmissionAcknowledgementRecovered"] and node["privateCommitted"]
    and node["retryCommit"]["privateRevision"] == node["privateRevisionAfterCommit"]
    and browser["workerRestarted"] and browser["recovered"] and browser["staleRejected"]
    and browser["privateCommits"] == 1 and browser["digest"] == digest
):
    raise RuntimeError("cross-host recovery or finality mismatch")
print(json.dumps({
    "profile": node["profile"], "manifestSha256": node["fixture"]["manifestSha256"],
    "nodeFinalizedHeight": node["callReceipt"]["finalizedHeight"],
    "browserFinalizedHeight": browser["finalizedHeight"], "contractStateSha256": digest,
    "recovered": True, "privateCommitsPerCall": 1,
}))
