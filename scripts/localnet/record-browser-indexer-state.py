"""Reconcile one Chrome call with the pinned node and indexer, and write its receipt.

The hosted SDK qualification prepares the web directory, the bundle and the provider. This
script starts a disposable development ledger with an indexer, runs the browser deployment and
call on it, then compares the contract state that both services report at the call's block.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
live = runpy.run_path(str(ROOT / "scripts/replay-live-receipts.py"))
CHECK = ROOT / "scripts/localnet/check-indexer-sdk-state.mjs"
SOURCE = "contracts/WitnessSource.lean"
ENTRYPOINT = "TypedWitness.ScalarWitness.claim"
FIXTURE, RECEIPT = "indexer-sdk-state-fixture.json", "indexer-sdk-state-receipt.json"
EVENTS = {"event": ("Deploy", "Call")}
NUMBERS = {"k", "bytes", "contractStateBytes", "extrinsicIndex", "height", "finalizedHeight",
           "acknowledgedHead", "observedHead", "privateCommits", "storeRetries", "broadcasts", "callbacks",
           "proofMs", "publicIntentBytes"}
IDENTITIES = re.compile(r"\w+(?:Sha256|Hash|Id)|sha256|contractAddress|genesis|digest|compilerDigest")
PAGES = [ROOT / "sdk/web/tests" / name for name in
         ("transaction-replay.mjs", "witness-smoke.ts", "browser-localnet.ts", "run-localnet.py")]


def is_public(name, value, words):
    """Accept a flag, a digest, a public count or one of the words expected in this field."""
    if name in words:
        return any(type(value) is type(word) and value == word for word in words[name])
    if value is None or type(value) is bool:
        return True
    if name in NUMBERS:
        return type(value) is int or \
            type(value) is str and re.fullmatch(r"[0-9]{1,20}", value) is not None
    return type(value) is str and IDENTITIES.fullmatch(name) is not None and \
        re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", value) is not None


def require_public(host, value, words, name="report"):
    """Refuse a report that can hold private data. The error names the field, not its value."""
    if type(value) is dict:
        for key, item in value.items():
            require_public(host, item, words, key)
    elif type(value) is list:
        for item in value:
            require_public(host, item, words, name)
    elif not is_public(name, value, words):
        known = name in words or name in NUMBERS or IDENTITIES.fullmatch(name)
        raise live["ReplayError"](
            f"the {host} host reported a value that is not public in {name if known else 'a field'}")


def public_cause(output, sources):
    """Quote only the parts of a failed program's output that are text in its own source."""
    source = "\n".join(path.read_text() for path in sources)
    parts = [part.strip() for part in re.split(r"[\n\"]|: ", output)]
    phrases = [part for part in parts if re.fullmatch(r"[A-Za-z][\w ',.-]{7,120}", part)
               and (f'"{part}"' in source or f"'{part}'" in source)]
    places = re.findall(r"panicked at ((?:tests|src)/[\w/]+\.rs:\d+:\d+)", output)
    kinds = re.findall(r"^((?:[A-Za-z_]+\.)*[A-Za-z]*(?:Error|Empty|Expired))\b", output, re.M)
    return "; ".join(dict.fromkeys([*places, *kinds, *phrases])) or "its output names no known cause"


def bundle_digests(bundle):
    """Read the digests that the browser host authenticated through the bundle manifest."""
    manifest = json.loads((bundle / "manifest.json").read_bytes())
    roles = live["ROLE_KEYS"]
    return {"source": SOURCE, "entrypoint": ENTRYPOINT,
            "manifestSha256": live["replay"]["digest_path"](bundle / "manifest.json"),
            **{roles[item["role"]]: item["sha256"] for item in manifest["entries"]
               if item["role"] in roles}}


def browser_environment(chrome):
    version = subprocess.run([chrome, "--version"], capture_output=True, text=True,
                             check=True, timeout=60).stdout.strip()
    system = platform.system()
    return {"system": "macOS" if system == "Darwin" else system,
            "version": platform.mac_ver()[0] if system == "Darwin" else platform.release(),
            "architecture": platform.machine(), "chrome": version}


def fixture(browser, artifacts, port, revision, environment):
    """Describe the browser run for the check that queries the node and the indexer."""
    return {"schemaVersion": 2, "receiptPath": f"docs/development/{RECEIPT}", "source": [SOURCE],
            "sourceSha256": {SOURCE: live["replay"]["digest_path"](ROOT / SOURCE)},
            "environment": environment, "revision": revision, "target": live["PROFILE"], "genesis": live["GENESIS"],
            "nodeEndpoint": f"http://127.0.0.1:{port}",
            "indexerEndpoint": f"http://127.0.0.1:{port + 1}/api/v4/graphql",
            "nodeImage": live["NODE_IMAGE"], "indexerImage": live["INDEXER_IMAGE"],
            "artifacts": {"claim": artifacts}, "browser": browser}


def check_inclusion(endpoint, browser):
    """Find the deployment and the call in the finalized blocks that the browser named."""
    for name, record in browser["finality"].items():
        block = live["rpc"](endpoint, "chain_getBlock", f"0x{record['blockHash']}")["block"]
        extrinsic = bytes.fromhex(block["extrinsics"][record["extrinsicIndex"]][2:])
        height = live["rpc"](endpoint, "chain_getBlockHash", int(record["height"]))
        if hashlib.blake2b(extrinsic, digest_size=32).hexdigest() != record["extrinsicHash"] \
                or height != f"0x{record['blockHash']}":
            raise live["ReplayError"](f"the finalized chain does not contain the {name}")


def reconcile(path, container):
    """Bind the indexer receipt to the deployment and call finalized by the node."""
    result = subprocess.run(["node", str(CHECK), str(path), container, f"{container}-indexer"],
                            capture_output=True, text=True, check=False, timeout=240)
    if result.returncode:
        raise live["ReplayError"](f"the indexer check failed:\n{result.stderr[-1500:]}")
    receipt = json.loads(result.stdout)
    measured = json.loads(path.read_bytes())
    if receipt["environment"] != measured["environment"]:
        raise live["ReplayError"]("browser environment differs from fixture")
    endpoint = measured["nodeEndpoint"]
    deployment, call = receipt["deployment"], receipt["call"]
    observed = live["observe"](endpoint, int(deployment["height"]) - 1)
    live["check_report"]({"expect": {}}, [deployment, call], observed)
    rows = observed["transactions"]
    if [row["transactionId"] for row in rows] != [deployment["transactionId"], call["transactionId"]]:
        raise live["ReplayError"]("expected only the browser deployment and call")
    return {**receipt, "transactions": rows}


def browser_call(arguments, endpoint, words=None):
    """Run the page in its normal mode, on a copy because the mode is one of its files.

    `words` holds the values that the page may report in a named field.
    """
    with tempfile.TemporaryDirectory() as folder:
        web = Path(folder) / "web"
        shutil.copytree(arguments.web, web)
        (web / "mode.json").write_text(json.dumps({"dropAck": False}))
        result = subprocess.run(
            [sys.executable, str(ROOT / "sdk/web/tests/run-localnet.py"), "--web", str(web),
             "--provider", str(arguments.provider), "--parameters", str(arguments.parameters),
             "--chrome", str(arguments.chrome), "--endpoint", endpoint],
            capture_output=True, text=True, check=False, timeout=600)
        if result.returncode:
            raise live["ReplayError"](
                f"the browser run failed: {public_cause(result.stdout + result.stderr, PAGES)}")
        report = json.loads(result.stdout)
        require_public("browser", report, EVENTS | (words or {}))
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("web", "provider", "parameters", "chrome", "bundle", "output"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--port", type=int, default=live["PORT"])
    arguments = parser.parse_args()
    revision = live["replay"]["committed_revision"]()
    environment = browser_environment(arguments.chrome)
    arguments.output.mkdir()
    with live["disposable_ledger"](arguments.port, True) as (endpoint, container):
        browser = browser_call(arguments, endpoint)
        check_inclusion(endpoint, browser)
        path = arguments.output / FIXTURE
        live["replay"]["write_json"](path, fixture(
            browser, bundle_digests(arguments.bundle), arguments.port, revision, environment))
        live["replay"]["write_json"](arguments.output / RECEIPT, reconcile(path, container))


if __name__ == "__main__":
    main()
