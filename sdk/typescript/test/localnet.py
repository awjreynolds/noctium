"""Exercise both SDK workers against separate disposable development ledgers."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

from replay_evidence import evidence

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


operation = (work / "operation.json").read_bytes()
results = []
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

    results.append(evidence(operation, node, browser, drop))

# Publish only after both scenarios pass.
for result in results:
    print(json.dumps(result), flush=True)
