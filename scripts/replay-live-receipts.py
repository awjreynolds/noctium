"""Repeat the funded development runs behind the live receipts of the native rows.

Each run builds fresh proof bundles from the current compiler output, deploys and calls them on
a disposable development ledger, and reads the finalized transactions back from the node. A
receipt is written only when the test passes and the node confirms what the test reported.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
from copy import copy
import datetime
import json
import os
from pathlib import Path
import re
import runpy
import secrets
import shutil
import signal
import threading
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
applied_labels = runpy.run_path(str(ROOT / "scripts/live_operations.py"))["applied_labels"]
sys.path.insert(0, str(ROOT / "scripts"))
from cargo_target import check_runtime_profile
from compiler_identity import check_lean_environment
import ledger_workers
import live_inputs
import native_220_receipts as receipts  # noqa: E402  The script directory is not a package.

live_execution = runpy.run_path(str(ROOT / "scripts/live_execution.py"))
replay = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
ReplayError = replay["ReplayError"]
RECIPES = ROOT / "docs/compatibility/native-live-recipes.json"
OBSERVER = ROOT / "scripts/localnet/observe-contracts.mjs"
OBSERVER_PACKAGES = Path(os.environ.get("NOCTIUM_WALLET_DEPENDENCIES", ROOT / "scripts/preview"))
PORT = 41944
WORKER = threading.local()
TREE = threading.RLock()
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
NODE_IMAGE = CHAIN["NODE_IMAGE"]
RELAY_IMAGE = CHAIN["RELAY_IMAGE"]
INDEXER_IMAGE = CHAIN["INDEXER_IMAGE"]
NODE_FIELD = re.compile(
    r"([tT]ransaction(?:Id)?|txHash|[bB]lockHash|[eE]xtrinsicHash|[eE]xtrinsicIndex|"
    r"[cC]ontractAddress|[fF]inalizedHash|[fF]inalizedHeight|[bB]lockHeight|[hH]eight)$")
CALL_HEIGHTS = (
    ("callHeights",), ("seedHeights", "clearMapHeight"),
    ("seedHeights", "missingDefaultHeight", "replacementHeight"),
    ("seedHeight", "inactiveMissingParentHeight", "activeMissingParentHeight", "resetHeight"),
    ("seedHeight", "removeHeight", "repeatHeight", "removeOwnerHeight", "repeatOwnerHeight",
     "inactiveOwnerHeight"), ("deploymentHeight", "activeHeight", "inactiveHeight"))
INDEXER_CHECK = ROOT / "scripts/localnet/check-standard-helper-events-indexer.mjs"
EVENTS_QUERY = """query($filter: ContractEventFilter!) {
  contractEvents(filter: $filter, limit: 20) {
    __typename id raw version protocolVersion contractAddress
    transaction { hash block { hash height } }
    ... on ShieldedSpendEvent { nullifier }
  }
}"""
GENESIS = CHAIN["GENESIS"]
LIMITS = ("--pull", "never", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
          "--cpus=2", "--pids-limit=512")
BUILD_OPTIONS = [*replay["BUILD_OPTIONS"], *replay["LOCALNET"]]
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
CLIENT = ["--quiet", *BUILD_OPTIONS, "--example", "native_client"]
RUNTIME_NOTE = ("For information only. This identifies the runtime sources that produced the run. "
                "No check compares it, and it does not show a match with a later runtime.")
ROLE_KEYS = {"circuit": "circuitSha256", "plan": "impactPlanSha256",
             "proverKey": "proverKeySha256", "verifierKey": "verifierKeySha256",
             "profile": "profileSha256"}


def docker(*arguments):
    try:
        return subprocess.run(["docker", *arguments], check=True, capture_output=True, text=True,
                              timeout=60).stdout.strip()
    except subprocess.CalledProcessError as error:
        reason = error.stderr.strip()[-500:]
    except subprocess.TimeoutExpired:
        reason = "no answer in 60 seconds"
    raise ReplayError(f"docker {arguments[0]} failed: {reason}")


def rpc(endpoint, method, *parameters):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": parameters})
    request = urllib.request.Request(endpoint, body.encode(), {"Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=5) as response:
        return json.load(response)["result"]


def finalized_height(endpoint):
    header = rpc(endpoint, "chain_getHeader", rpc(endpoint, "chain_getFinalizedHead"))
    return int(header["number"], 16)


def cancelled():
    return hasattr(WORKER, "stop") and WORKER.stop.is_set()


def wait_for_ledger(endpoint):
    """Wait until the development chain has finalized a few blocks of its own."""
    deadline = time.monotonic() + 180
    while not cancelled() and time.monotonic() < deadline:
        try:
            if rpc(endpoint, "chain_getBlockHash", 0) != f"0x{GENESIS}":
                raise ReplayError("the node has another genesis")
            if finalized_height(endpoint) >= 3:
                return
        except (OSError, KeyError, urllib.error.URLError):
            pass  # The node is still starting.
        time.sleep(2)
    raise ReplayError("the development ledger did not start")


def node_options(name):
    return ("--name", name, "--network", name, *LIMITS, "--memory=3g", "--env", "CFG_PRESET=dev",
            NODE_IMAGE, "--dev", "--force-authoring", "--base-path", "/tmp/noctium-dev",
            "--no-telemetry", "--reserved-only", "--state-pruning", "archive", "--blocks-pruning",
            "archive", "--rpc-external", "--rpc-cors", "all")


def relay_options(name, port, indexer):
    """Forward the node, and the indexer when there is one, to loopback ports of this computer."""
    targets = [(9944, name, port)] + [(8088, f"{name}-indexer", port + 1)] * indexer
    pairs = json.dumps([[inner, host] for inner, host, _ in targets])
    listen = (f"for(const [port,host] of {pairs})"
              "net.createServer(s=>{const t=net.connect(port,host);s.pipe(t);t.pipe(s);"
              "s.on('error',()=>t.destroy());t.on('error',()=>s.destroy());"
              "}).listen(port,'0.0.0.0');")
    ports = [word for inner, _, outer in targets
             for word in ("-p", f"127.0.0.1:{outer}:{inner}")]
    return ("--name", f"{name}-relay", *LIMITS, "--read-only", *ports, "--entrypoint", "node",
            RELAY_IMAGE, "-e", f"const net=require('net');{listen}")


def indexer_options(name):
    """Index the disposable node. The secret only encrypts the indexer's own database."""
    settings = {"INFRA__NODE__URL": f"ws://{name}:9944", "APPLICATION__NETWORK_ID": "undeployed",
                "INFRA__SECRET": secrets.token_hex(32),
                "INFRA__SPO_NODE__URL": f"ws://{name}:9944",
                "INFRA__SPO_NODE__BLOCKFROST_ID": "synthetic"}
    shown = [word for key, value in settings.items() for word in ("--env", f"APP__{key}={value}")]
    return ("--name", f"{name}-indexer", "--network", name, *LIMITS, "--memory=2g", *shown,
            INDEXER_IMAGE)


@contextmanager
def disposable_ledger(port, indexer=False):
    """Run one isolated development node with a loopback relay, and remove both afterwards."""
    name = f"noctium-rows-{secrets.token_hex(5)}"
    made = []

    def start(options):
        try:
            docker("run", "-d", *options)
        except BaseException:
            subprocess.run(["docker", "rm", "-f", "-v", options[1]], capture_output=True, timeout=60, check=False)
            raise
        made.append(("rm", "-f", "-v", options[1]))

    try:
        docker("network", "create", "--internal", name)
        made.append(("network", "rm", name))
        start(node_options(name))
        start(relay_options(name, port, indexer))
        docker("network", "connect", name, f"{name}-relay")
        endpoint = f"http://127.0.0.1:{port}"
        wait_for_ledger(endpoint)
        if indexer:
            start(indexer_options(name))
        yield endpoint, name
    finally:
        for command in reversed(made):
            subprocess.run(["docker", *command], capture_output=True, timeout=60, check=False)


def circuit_size(path):
    """Read the size that the bundler printed when it made the circuit's keys."""
    log = replay["STATE"] / replay["load_step"](path.parent.name)["log"]
    for report in test_reports(log.read_text()):
        if report.keys() >= {"k", "rows"}:
            return {"k": report["k"], "rows": report["rows"]}
    raise ReplayError(f"the bundler printed no circuit size; see {log}")


def bundle(runner, recipe, label):
    """Build one entrypoint's proof bundle and return its path and authenticated digests."""
    source, entry = recipe["entries"][label].split("#")
    step, _ = replay["emit"](source, recipe["roles"])
    if not step["ok"]:
        raise ReplayError(f"{source} did not compile; see {step['log']}")
    path = runner.assembled({"assemble": entry, "source": source, "roles": recipe["roles"],
                             "contracts": live_execution["contract_sources"](recipe),
                             "witness": f"{entry}.witness.json" in step["files"]})
    manifest = json.loads((path / "manifest.json").read_text())
    digests = {ROLE_KEYS[item["role"]]: item["sha256"] for item in manifest["entries"]
               if item["role"] in ROLE_KEYS}
    return path, {"source": source, "entrypoint": entry,
                  "manifestSha256": replay["digest_path"](path / "manifest.json"),
                  "compilerDigest": manifest["compiler"]["sourceDigest"],
                  "nativeZkirRevision": manifest["zkirRevision"],
                  **circuit_size(path), **digests}


def given_inputs(runner, recipe):
    """Build the other files that a test reads, and name them for its settings."""
    return {f"input.{slot}": str(runner.value(item, f"live-{slot}"))
            for slot, item in recipe.get("inputs", {}).items()}


def fill(template, names):
    """Replace {name} markers. Other braces belong to JSON settings."""
    def substitute(found):
        if found[1] not in names:
            raise ReplayError("unknown live receipt marker")
        return names[found[1]]

    return re.sub(r"\{([\w.-]+)\}", substitute, template)


def environment(recipe, names):
    """Expand a recipe's settings. A prefix gives the four names that most tests use."""
    settings = dict(recipe.get("env", {}))
    if "prefix" in recipe:
        shared = {"NODE": "{node}", "PARAMETER_CACHE": "{cache}", "BUNDLES": "{bundles}",
                  "MANIFESTS": "{pins}"}
        settings = {f"{recipe['prefix']}_{key}": value for key, value in shared.items()} | settings
    return {key: fill(value, names) for key, value in settings.items()}


def test_reports(output):
    """Collect the JSON objects that a test printed on lines of their own."""
    found = []
    for line in output.splitlines():
        start = line.find("{")
        if start >= 0:
            try:
                found.append(json.loads(line[start:]))
            except ValueError:
                continue  # Ordinary log text can contain braces.
    return found


def client_command(recipe, names, scratch):
    """Configure the native client example to deploy one bundle and call it once."""
    folder = Path(tempfile.mkdtemp(dir=scratch, prefix="client-"))
    private, settings = folder / "private.json", folder / "host.json"
    replay["write_json"](private, recipe["client"])
    [label] = recipe["entries"]
    replay["write_json"](settings, {
        "endpoint": names["node"], "bundle": names[f"bundle.{label}"],
        "policy": {"networkId": "undeployed", "genesis": GENESIS,
                   "specVersion": CHAIN["SPEC_VERSION"],
                   "transactionVersion": CHAIN["TRANSACTION_VERSION"], "profile": PROFILE,
                   "maxDust": 10 ** 22},
        "manifestSha256": names[f"pin.{label}"], "privateConfig": str(private),
        "parameterCache": names["cache"], "parameterSource": "https://srs.midnight.network/",
        "journalDirectory": names["journal"], "seed": {"kind": "publicDevelopmentGenesis"},
        "approve": True, "waitSeconds": 120, "resumeAttempt": None})
    return [str(client_program()), str(settings)]


def client_program():
    """Name the client that `prepare` built. `cargo run` would compile changed sources again."""
    return Path(os.environ["CARGO_TARGET_DIR"]) / "debug/examples/native_client"


def test_command(recipe):
    program = recipe.get("program", "--lib")
    targets = [program] if program == "--lib" else ["--test", program]
    built = replay["programs_for"](BUILD_OPTIONS, targets)[program]
    chosen = replay["exact_tests"](built["path"], [recipe["test"], *recipe.get("with", [])])
    which = "--include-ignored" if "with" in recipe else "--ignored"
    return [built["path"], *chosen, "--exact", which, "--show-output", "--test-threads=1"]


def funded_process(command, **options):
    deadline = time.monotonic() + 1500
    with subprocess.Popen(command, **options) as child:
        try:
            while not cancelled() and time.monotonic() < deadline:
                try:
                    output, _ = child.communicate(timeout=1)
                    return subprocess.CompletedProcess(command, child.returncode, output)
                except subprocess.TimeoutExpired:
                    continue
            raise subprocess.TimeoutExpired(command, 1500)
        finally:
            if child.poll() is None:
                child.kill()


def run_test(recipe, names, scratch, log):
    """Run one funded test or client in its own process and return the JSON that it printed."""
    test = recipe["test"]
    command = client_command(recipe, names, scratch) if "client" in recipe else \
        test_command(recipe)
    folder = ROOT if "client" in recipe else ROOT / "runtime"
    trace = log.with_suffix(".opened")
    trace.parent.mkdir(parents=True, exist_ok=True)
    trace.unlink(missing_ok=True)
    inherited = {key: os.environ[key] for key in ("HOME", "PATH", "TMPDIR") if key in os.environ}
    result = funded_process(
        command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        env={**inherited, "MIDNIGHT_PP": names["cache"], **environment(recipe, names), **replay["recording"](trace),
             "CARGO_MANIFEST_DIR": str(ROOT / "runtime")},
        text=True)
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(result.stdout)
    passed = True
    if "client" not in recipe:
        chosen = command[1:command.index("--exact")]
        passed_names = re.findall(r"^test (\S+) \.\.\. ok$", result.stdout, re.M)
        counts = re.findall(r"^test result: ok\. (\d+) passed\b", result.stdout, re.M)
        passed = sorted(passed_names) == sorted(chosen) and counts == [str(len(chosen))]
    if result.returncode or not passed:
        raise ReplayError(f"{test} failed; see {log}\n{result.stdout[-1500:]}")
    try:
        live_inputs.check_trace(ROOT, recipe, replay["opened_files"](trace), Path(names["cache"]))
    except ValueError as error:
        raise ReplayError(str(error)) from error
    reports = test_reports(result.stdout)
    if not reports:
        raise ReplayError(f"{test} printed no report; see {log}")
    return reports[-1] if len(reports) == 1 else {"steps": reports}


def compared(recipe, names):
    """Compare a run's log with another implementation, whose summary replaces the report."""
    command = [fill(word, names) for word in recipe["compare"]]
    result = subprocess.run(["node", *command], cwd=ROOT, capture_output=True, text=True,
                            check=False, timeout=120)
    if result.returncode:
        raise ReplayError(f"{command[0]} failed:\n{result.stderr[-1500:]}")
    return json.loads(result.stdout)


def rust_body(source, name, parameters=r"[^)]*", *, test=False):
    pattern = rf"^( *)(?:pub )?fn {re.escape(name)}\({parameters}\)[^\n]*\{{\n(.*?)^\1\}}"
    if f"fn {name}(" not in source:
        return ""
    source = re.sub(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/',
                    lambda m: m[0] if m[0].startswith('"') else "", source, flags=re.S)
    if test:
        pattern = r"^ *#\[test\]\n(?: *#\[[^\n]*\]\n)*" + pattern
    bodies = re.findall(pattern, source, re.M | re.S)
    return bodies[0][1] if len(bodies) == 1 else ""


def assertion_source(recipe):
    name = recipe["test"]
    runtime = ROOT / "runtime"
    program = recipe.get("program", "--lib")
    paths = (runtime / "src").rglob("*.rs") if program == "--lib" else [
        runtime / "tests" / f"{program}.rs"]
    bodies = [body for path in paths if (body := rust_body(path.read_text(), name, test=True))]
    if len(bodies) != 1:
        return ""
    body = bodies[0]
    if program == "native_composition" and "run_local_composition(LocalCase::Independent);" in body:
        run = rust_body((runtime / "tests/native_composition.rs").read_text(), "run_local_composition")
        owner = (runtime / "tests/native_composition/owner.rs").read_text()
        if ("let independent = matches!(case, LocalCase::Independent);" in run
                and "independent.then(owner::Owners::spawn)" in run
                and "Worker::spawn(" in rust_body(owner, "spawn", "")
                and '.args(["--exact", "owner::owner_worker", "--ignored", "--nocapture"])'
                in rust_body(owner, "spawn", "index: usize")):
            body += rust_body(owner, "owner_worker", test=True)
    return body


def asserted(recipe):
    """Accept only assertion messages in the selected test or its checked owner worker."""
    claims = recipe.get("asserted", {})
    body = assertion_source(recipe) if claims else ""
    for field, message in claims.items():
        if not re.search(r"(?m)^\s*(?:ensure!|assert(?:_eq|_ne)?!|refused_in)\s*\([^;]*?"
                         + re.escape(json.dumps(message)), body):
            raise ReplayError(f"no test asserts {field} with {message!r}")
    return {**dict.fromkeys(claims, True), "asserted": claims} if claims else {}


def require_observer(packages):
    """Refuse to start a long run whose finalized blocks could not be read afterwards."""
    if not (packages / "node_modules/@polkadot/api").is_dir():
        raise ReplayError(f"the block reader has no packages in {packages}; run "
                          f"npm ci --ignore-scripts --prefix {packages}")


def observe(endpoint, after):
    """Read every finalized contract transaction after a height back from the node."""
    command = ["node", str(OBSERVER), endpoint, GENESIS, str(after)]
    result = subprocess.run(command, capture_output=True, text=True, check=False, timeout=300)
    if result.returncode:
        raise ReplayError(f"reading the finalized blocks failed:\n{result.stderr[-1500:]}")
    return json.loads(result.stdout)


def indexed_events(endpoint, transaction):
    """Wait until the indexer has read a transaction's block and return its contract events."""
    wanted = {"contractAddress": transaction["contractAddress"],
              "transactionHash": transaction["transactionId"],
              "fromBlock": transaction["height"], "toBlock": transaction["height"]}
    body = json.dumps({"query": EVENTS_QUERY, "variables": {"filter": wanted}}).encode()
    deadline = time.monotonic() + 180
    while not cancelled() and time.monotonic() < deadline:
        try:
            request = urllib.request.Request(endpoint, body, {"Content-Type": "application/json"})
            with urllib.request.urlopen(request, timeout=10) as response:
                found = json.load(response)
            if found.get("errors") is None and found["data"]["contractEvents"]:
                return found["data"]["contractEvents"]
        except OSError:
            pass  # The indexer is still starting.
        time.sleep(2)
    raise ReplayError(f"the indexer has no events for {transaction['transactionId']}")


def check_indexer(value, name, port, scratch):
    """Add the indexer's records of both helper calls, then check them against the ledger."""
    calls = value["receipts"]
    endpoint = f"http://127.0.0.1:{port + 1}/api/v4/graphql"
    value |= {"nodeEndpoint": f"http://127.0.0.1:{port}", "indexerEndpoint": endpoint,
              "indexerImage": INDEXER_IMAGE, "indexerEvents": {
                  call: indexed_events(endpoint, calls | calls[call])
                  for call in ("active", "inactive")}}
    draft = Path(scratch) / "indexed.json"
    replay["write_json"](draft, value)
    result = subprocess.run(["node", str(INDEXER_CHECK), str(draft), name, f"{name}-indexer"],
                            cwd=ROOT, capture_output=True, text=True, check=False, timeout=120)
    if result.returncode:
        raise ReplayError(f"the indexer check failed:\n{result.stderr[-1500:]}")
    value["indexerRejected"] = json.loads(result.stdout)["rejected"]


def log_observed(log, observed):
    """Add the transactions that the node finalized in this run to the log of the test."""
    with log.open("a", encoding="utf-8") as output:
        output.write(f"\nfinalized by the node, blocks up to {observed['finalizedHeight']}:\n")
        for item in observed["transactions"]:
            output.write(json.dumps(item) + "\n")


def reported(value, key):
    """Yield every value that a report gives for this key, at any depth."""
    if isinstance(value, dict):
        if key in value:
            yield value[key]
        value = list(value.values())
    if isinstance(value, list):
        for item in value:
            yield from reported(item, key)


def check_transactions(report, observed):
    rows = observed["transactions"]
    hashes = observed.get("blockHashes", {})

    def match(fields, address):
        if any(value is None for value in fields.values()):
            raise ReplayError("missing transaction or finalized head field")
        fields = fields.copy()
        head = fields.pop("finalizedHash", None)
        height = fields.pop("finalizedHeight", None)
        if head is not None:
            if height is None:
                height = next((int(h) for h, digest in hashes.items() if digest == head), None)
            if height is None or hashes.get(str(height)) != head:
                raise ReplayError(f"the node did not finalize the blockHash {[head]}")
        if height is not None and (str(height) not in hashes or int(height) > observed["finalizedHeight"]):
            raise ReplayError(f"unknown finalized height {height}")
        if address is not None:
            fields.setdefault("contractAddress", address)
        candidates = rows
        for key, value in fields.items():
            candidates = [row for row in candidates if key in row and str(row[key]) == str(value)]
            if not candidates:
                raise ReplayError(f"the node did not finalize the {key} {[value]}")
        if height is not None and not any(row["height"] <= int(height) for row in candidates):
            raise ReplayError("finalized head precedes inclusion")

    def visit(value, address=None):
        if isinstance(value, list):
            for child in value:
                visit(child, address)
        if not isinstance(value, dict):
            return
        address = value.get("contractAddress", address)
        if "address" in value and ("transactionId" in value or "deploymentHeight" in value):
            address = value["address"]
        groups = {}
        for key, item in value.items():
            if key == "refusedByNode":
                if not isinstance(item, dict) or not item:
                    raise ReplayError("missing node refusals")
                for refusal in item.values():
                    if not isinstance(refusal, dict):
                        raise ReplayError("invalid node refusal")
                    details = refusal.copy()
                    match({"finalizedHeight": details.pop("bothStatesUnchangedAtHeight", None),
                           "finalizedHash": details.pop("bothStatesUnchangedAtHash", None)}, None)
                    visit(details, address)
                continue
            if key == "finalizedTip":
                match({"finalizedHeight": item["height"], "finalizedHash": item["blockHash"]}, None)
                continue
            visit(item, address)
            if key in ("acceptedClaim", "failedClaim"):
                outcome = "TxApplied" if key == "acceptedClaim" else "TxPartialSuccess"
                match({"transactionId": item, "outcome": outcome}, address if key == "acceptedClaim" else None)
            if key != "transactionIds" and key.endswith("TransactionIds"):
                for tx in item:
                    match({"transactionId": tx}, address)
            if not (suffix := NODE_FIELD.search(key)):
                continue
            field = suffix[0][0].lower() + suffix[0][1:]
            if field == "transaction" and not (isinstance(item, str) and receipts.DIGEST.fullmatch(item)):
                continue
            field = {"transaction": "transactionId", "txHash": "transactionId",
                     "blockHeight": "height"}.get(field, field)
            group = groups.setdefault(key[:suffix.start()], {})
            if field in group and group[field] != item:
                raise ReplayError(f"conflicting {field} values")
            group[field] = item
        if "transactionId" in groups.get("", {}) and isinstance(value.get("event"), dict):
            if value["event"].get("txHash", groups[""]["transactionId"]) != groups[""]["transactionId"]:
                raise ReplayError("event transaction differs from receipt")
        for prefix, fields in groups.items():
            role = prefix.removesuffix("Deployment")
            if role in ("issuer", "recipient") and role + "Address" in value:
                fields["contractAddress"] = value[role + "Address"]
            match(fields, address)
            if not prefix and "transactionId" in fields:
                for role in ("issuer", "recipient", "caller", "callee"):
                    participant = value.get(role + "Address", value.get(role))
                    if isinstance(participant, dict):
                        participant = participant.get("address")
                    if isinstance(participant, str) and receipts.DIGEST.fullmatch(participant):
                        match({**fields, "contractAddress": participant}, None)
        ids = value.get("transactionIds", [])
        if not isinstance(ids, list):
            raise ReplayError("expected a list of transaction IDs")
        keys = next((keys for keys in CALL_HEIGHTS if all(k in value for k in keys)), ())
        heights = [h for k in keys for h in (value[k] if isinstance(value[k], list) else [value[k]])]
        if ids and keys and len(ids) != len(heights):
            raise ReplayError("different transaction and height counts")
        for i, tx in enumerate(ids):
            match({"transactionId": tx, **({"height": heights[i]} if keys else {})}, address)
        if not ids:
            for h in heights:
                match({"height": h}, address)

    visit(report)


def check_rows(recipe, transactions):
    rows = recipe.get("rows", {})
    if not rows:
        return
    matrix = json.loads((ROOT / "docs/compatibility/compact-feature-matrix.json").read_bytes())
    known = {feature["id"] for feature in matrix["features"]}
    applied = applied_labels(recipe["entries"], transactions)
    for row, operations in rows.items():
        if row not in known or not isinstance(operations, list) or not operations or not set(operations) <= applied:
            raise ReplayError(f"unknown row or missing applied entry for row {row}: {operations}")


def check_report(recipe, report, observed):
    """Compare what the test reported with the recipe and with the finalized blocks."""
    for key, expected in recipe["expect"].items():
        values = list(reported(report, key)) or [None]
        if any(value != expected for value in values):
            raise ReplayError(f"{recipe['test']} reports {key} as {values}, not {expected}")
    if not observed["transactions"]:
        raise ReplayError("the node did not finalize any transaction")
    check_transactions(report, observed)
    if recipe["expect"].get("recoveredPartial"):
        digest = report.get("finalizedStateSha256")
        if not isinstance(digest, str) or not receipts.DIGEST.fullmatch(digest) or not any(
                row["outcome"] == "TxPartialSuccess" and row["transactionId"] == report.get("transactionId")
                and row.get("stateSha256") == digest for row in observed["transactions"]):
            raise ReplayError("partial checkpoint state differs from the finalized block")
    check_rows(recipe, observed["transactions"])
    outcomes = [item["outcome"] for item in observed["transactions"]]
    if unknown := set(outcomes) - {"TxApplied", "TxPartialSuccess"}:
        raise ReplayError(f"a transaction has the outcome {', '.join(sorted(unknown))}")
    partial, expected = outcomes.count("TxPartialSuccess"), recipe.get("partial", 0)
    if partial != expected:
        raise ReplayError(f"the ledger applied {partial} transactions in part, not {expected}")


def clean_runtime():
    """Make Cargo compile the runtime again, in a target directory of this checkout alone.

    Every program that a run starts is then built from the sources that its receipt names.
    """
    replay["own_cargo_target"]()
    result = subprocess.run(
        [replay["real_tool"]("cargo"), "+1.100.0", "clean", "--manifest-path",
         "runtime/Cargo.toml", "--locked", "--package", "noctium-runtime"],
        cwd=ROOT, capture_output=True, text=True, check=False)
    if result.returncode:
        raise ReplayError(f"cargo could not remove the earlier programs:\n{result.stderr}")


def program_record(recipe):
    """Name the program that a run started and the directory where this checkout built it."""
    target = Path(os.environ["CARGO_TARGET_DIR"])
    program = client_program() if "client" in recipe else \
        Path(test_command(recipe)[0])
    return {"targetDirectory": os.path.relpath(target, ROOT),
            "path": str(program.relative_to(target)), "sha256": replay["digest_path"](program)}


def receipt(recipe, revision, runner, artifacts, observed, report):
    """Describe the run beside the fields that the test reported, which other checks read.

    A recipe can `nest` the reported fields under one key when they would overlap.
    """
    sources = sorted({item["source"] for item in artifacts.values()})
    described = {
        "schemaVersion": 2, "source": sources,
        "sourceSha256": {name: replay["digest_path"](ROOT / name) for name in sources},
        "revision": revision,
        "runtimeSources": {"sha256": runner.live_compiled, "note": RUNTIME_NOTE},
        "program": program_record(recipe),
        "recordedOn": datetime.date.today().isoformat(), "test": recipe["test"],
        "target": PROFILE, "nodeImage": NODE_IMAGE,
        "network": {k: observed[k] for k in ("genesis", "specVersion", "transactionVersion")},
        "artifacts": artifacts, "rows": recipe.get("rows", {}), "transactions": observed["transactions"]}
    if "nest" in recipe:
        report = {recipe["nest"]: report}
    if clash := [k for k in described.keys() & report.keys() if described[k] != report[k]]:
        raise ReplayError(f"{recipe['test']} reports {clash}, which the receipt describes itself")
    return described | report


def check_manifests(bundles, artifacts):
    """Compare the digests of a new record with the manifests of the bundles that its run used."""
    for label, recorded in artifacts.items():
        manifest = bundles / label / "manifest.json"
        if not manifest.is_file():
            raise ReplayError(f"the bundle {label} has no manifest to compare with the record")
        found = {"manifestSha256": replay["digest_path"](manifest),
                 "compilerDigest": json.loads(manifest.read_bytes())["compiler"]["sourceDigest"]}
        for field, digest in found.items():
            if field not in recorded:
                raise ReplayError(f"the record names no {field} for {label}")
            if recorded[field] != digest:
                raise ReplayError(f"the record names the {field} {recorded[field]} for {label}, "
                                  f"but its bundle has {digest}")


def bundle_names(label, path, digests, cache):
    """Give a recipe the path, the pin and the parameter digest of one bundle."""
    parameters = Path(cache) / f"bls_midnight_2p{digests['k']}"
    return {f"bundle.{label}": str(path), f"pin.{label}": digests["manifestSha256"],
            f"srs.{label}": replay["digest_path"](parameters)}


def repeat(runner, name, recipe, ledger, cache, unchanged, built=None):
    """Repeat one recorded run and write its receipt.

    `unchanged` returns the revision of the checkout, or raises when it changed since the build.
    """
    endpoint, container = ledger
    if built is None:
        built = {label: bundle(runner, recipe, label) for label in recipe["entries"]}
    folder = Path(tempfile.mkdtemp(dir=runner.scratch, prefix="bundles-"))
    names = {"node": endpoint, "cache": str(cache), "bundles": str(folder),
             # Some tests keep an entrypoint's files in "<entrypoint>-bundle".
             "pins": json.dumps({k.removesuffix("-bundle"): item["manifestSha256"]
                                 for k, (_, item) in built.items()}),
             "journal": str(folder / "journal")}
    for label, (path, digests) in built.items():
        shutil.copytree(path, folder / label)  # The verifier refuses symbolic links.
        names |= bundle_names(label, path, digests, cache)
    names |= given_inputs(runner, recipe)
    after = finalized_height(endpoint)
    log = replay["STATE"] / "logs" / f"live-{'-'.join(Path(name).with_suffix('').parts[-2:])}.log"
    report = run_test(recipe, names, runner.scratch, log)
    claims = asserted(recipe)
    reports = [report]
    if "compare" in recipe:
        report = compared(recipe, names | {"log": str(log)})
        reports.append(report)
    for field in recipe.get("asserted", {}):
        for value in reported(reports, field):
            if value is not True:
                raise ReplayError(f"{recipe['test']} reports {field} as {value}, not True")
    report = claims | report
    observed = observe(endpoint, after)
    log_observed(log, observed)
    check_report(recipe, report, observed)
    artifacts = {label: digests for label, (_, digests) in built.items()}
    value = receipt(recipe, unchanged(), runner, artifacts, observed, report)
    if recipe.get("indexer"):
        check_indexer(value, container, urllib.parse.urlsplit(endpoint).port, runner.scratch)
    check_manifests(folder, value["artifacts"])
    unchanged()  # The receipt also holds digests that were read after the first check.
    with TREE:
        replay["write_json"](ROOT / name, value)


def checked_file(name):
    return ROOT / "build/evidence-refresh/checked" / live_execution["digest"](name)


def record_shared(runner, name, recipe, ledger, arguments, unchanged):
    """Record a new run on the ledger of the batch and bind the inputs that it ran with.

    The native rows accept a live receipt only with these inputs. No earlier run is read.
    """
    checked_file(name).unlink(missing_ok=True)
    built = {label: bundle(runner, recipe, label) for label in recipe["entries"]}

    def subject():
        try:
            return live_execution["subject_for"](name, recipe, built, arguments.cache, runner, globals(),
                                                 live_execution["SHARED_LEDGER"])
        except (ValueError, KeyError) as error:
            raise ReplayError(f"{name}: execution inputs cannot be bound: {error}") from error
    before = subject()
    if before is None:
        raise ReplayError(f"{name}: the execution inputs of this recipe are not known")
    repeat(runner, name, recipe, ledger, arguments.cache, unchanged, built)
    if subject() != before:
        raise ReplayError(f"{name}: execution inputs changed during the run")
    recorded = {"inputs": before, "receipt": replay["digest_path"](ROOT / name)}
    replay["write_json"](checked_file(name), {"recorded": recorded, "current": before})


def refresh_one(runner, name, recipe, arguments, unchanged):
    built = {label: bundle(runner, recipe, label) for label in recipe["entries"]}
    identity = live_execution["subject_for"]
    subject = identity(name, recipe, built, arguments.cache, runner, globals())
    checkpoint = ROOT / "build/evidence-refresh/live" / live_execution["digest"](name)
    checked = checked_file(name)
    checked.unlink(missing_ok=True)
    path = ROOT / name
    unchanged()
    if subject and not live_execution["extra_inputs"](recipe) and checkpoint.is_file() and path.is_file():
        try:
            stored = json.loads(checkpoint.read_bytes(), object_pairs_hook=live_execution["unique"])
            raw = path.read_bytes()
            message = live_execution["decision"](stored, subject, recipe, raw)
            value = json.loads(raw)
            if message and not receipts.invalid_run(name, value, True):
                check_rows(recipe, value["transactions"])
                unchanged()
                replay["write_json"](checked, {"recorded": stored, "current": subject})
                print(f"{name}: {message}", flush=True)
                return
        except (ValueError, KeyError, TypeError, AttributeError, ReplayError):
            print(f"{name}: incomplete execution evidence", flush=True)
    with disposable_ledger(arguments.port, recipe.get("indexer", False)) as ledger:
        repeat(runner, name, recipe, ledger, arguments.cache, unchanged, built)
    if subject:
        if identity(name, recipe, built, arguments.cache, runner, globals()) != subject:
            raise ReplayError(f"{name}: execution inputs changed during the run")
        checkpoint.parent.mkdir(parents=True, exist_ok=True)
        stored = {"inputs": subject, "receipt": replay["digest_path"](path)}
        replay["write_json"](checkpoint, stored)
        replay["write_json"](checked, {"recorded": stored, "current": subject})
    print(f"recorded {name}", flush=True)


def prepare(runner, recipes):
    """Build every bundle and test program before a ledger starts."""
    programs = {}
    for recipe in recipes.values():
        for label in recipe["entries"]:
            bundle(runner, recipe, label)
        given_inputs(runner, recipe)
        if "client" in recipe:
            subprocess.run([replay["real_tool"]("cargo"), "+1.100.0", "build", *CLIENT],
                           cwd=ROOT, check=True, capture_output=True)
        else:
            executable = Path(test_command(recipe)[0])
            live_inputs.require_listed(replay["compiled_files"](executable),
                                       live_inputs.run_files(ROOT, recipe, programs))


def compiled_in():
    """Name every file that Cargo compiled into the runtime and its programs in this run.

    The compiler lists the files itself, so the form of an include does not matter.
    """
    built = Path(os.environ["CARGO_TARGET_DIR"]) / "debug/build/noctium-runtime"
    lists = list(built.rglob("*.d"))
    if not lists:
        raise ReplayError(f"Cargo left no list of the compiled files in {built}")
    named = {name.replace("\\ ", " ") for path in lists
             for name in re.findall(r"^(.+):$", path.read_text(), re.M)}
    return {os.path.relpath(ROOT / "runtime" / name, ROOT) for name in named}


def compiled_digest(included):
    return replay["digest_files"](ROOT / name for name in included)


def write_prepared(runner, recipes, revision, included):
    """Record what `--prepare` built, for a later start with `--prepared`."""
    programs = {name: program_record(recipe) for name, recipe in recipes.items()}
    replay["write_json"](replay["STATE"] / "prepared.json", {
        "revision": revision, "compiler": runner.compiler,
        "compiledIn": sorted(included), "compiledDigest": compiled_digest(included),
        "programs": programs})


def read_prepared(runner, recipes, revision):
    """Return the files that `--prepare` compiled in, if its programs and sources are current.

    A test also reads recorded runs, and an earlier part of the batch may have replaced one.
    Only the compiled files must be unchanged.
    """
    path = replay["STATE"] / "prepared.json"
    if not path.is_file():
        raise ReplayError("nothing is prepared: run the same command with --prepare first")
    built = json.loads(path.read_text())
    now = {"revision": revision, "compiler": runner.compiler,
           "compiledDigest": compiled_digest(built["compiledIn"])}
    if changed := [name for name in now if built[name] != now[name]]:
        raise ReplayError(f"the checkout changed after --prepare: {changed}")
    if missing := sorted(recipes.keys() - built["programs"].keys()):
        raise ReplayError(f"--prepare did not build {missing}")
    if other := [name for name, recipe in recipes.items()
                 if program_record(recipe) != built["programs"][name]]:
        raise ReplayError(f"another program replaced the prepared one of {other}")
    return set(built["compiledIn"])


def verify_ledger(ledger, port, indexer):
    endpoint, name = ledger
    if endpoint != f"http://127.0.0.1:{port}":
        raise ReplayError("crossed live worker endpoint")
    for inner, outer in [(9944, port)] + [(8088, port + 1)] * indexer:
        if docker("port", f"{name}-relay", f"{inner}/tcp") != f"127.0.0.1:{outer}":
            raise ReplayError("crossed live worker relay")
    if docker("inspect", "-f", "{{.State.Running}}", name) != "true":
        raise ReplayError(f"dead ledger {name}")
    if rpc(endpoint, "chain_getBlockHash", 0) != f"0x{GENESIS}":
        raise ReplayError("the node has another genesis")


def assignments(recipes, included, ports):
    names = sorted(recipes, key=lambda n: (n in included, live_inputs.run_order(n)))
    if len(set(ports)) != len(ports) or not ports:
        raise ReplayError("duplicate or missing worker port")
    groups = [names[i::len(ports)] for i in range(len(ports))]
    reference = live_inputs.INDEXER_REFERENCE
    for name in names:
        if recipes[name].get("indexer") and reference in recipes:
            groups[names.index(name) % len(ports)].remove(name)
            groups[names.index(reference) % len(ports)].append(name)
    return names, groups


def run_workers(runner, recipes, arguments, unchanged, included, ports):
    replay["recorder"]()
    names, groups = assignments(recipes, included, ports)
    scheduled = [name for group in groups for name in group]
    if sorted(scheduled) != sorted(recipes) or len({(ROOT / n).resolve() for n in scheduled}) != len(recipes):
        raise ReplayError("duplicate or missing live receipt")
    stopped = threading.Event()

    def worker(port, group):
        WORKER.stop = stopped
        local = copy(runner)
        outcomes = {}
        with tempfile.TemporaryDirectory(dir=runner.scratch, prefix=f"worker-{port}-") as folder, ExitStack() as stack:
            local.scratch = Path(folder)
            local.environment = local.shim_environment()
            indexer = any(recipes[n].get("indexer") for n in group)
            ledger = None
            for name in group:
                if stopped.is_set():
                    break
                try:
                    if recipes[name].get("indexer") and outcomes.get(live_inputs.INDEXER_REFERENCE):
                        raise ReplayError("the helper receipt failed")
                    if ledger is None:
                        ledger = stack.enter_context(disposable_ledger(port, indexer))
                    verify_ledger(ledger, port, indexer)
                    record_shared(local, name, recipes[name], ledger, arguments, unchanged)
                    verify_ledger(ledger, port, indexer)
                    outcomes[name] = ""
                except (ReplayError, OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
                    checked_file(name).unlink(missing_ok=True)
                    outcomes[name] = str(error) or type(error).__name__
                    stack.close()
                    ledger = None
        return outcomes

    def interrupt(*_):
        stopped.set()
        raise KeyboardInterrupt

    previous = signal.signal(signal.SIGTERM, interrupt)
    try:
        with ThreadPoolExecutor(max_workers=len(ports)) as pool:
            jobs = [pool.submit(worker, port, group) for port, group in zip(ports, groups, strict=True)]
            try:
                outcomes = {name: result for job in jobs for name, result in job.result().items()}
            finally:
                stopped.set()
    finally:
        signal.signal(signal.SIGTERM, previous)
    if outcomes.keys() != recipes.keys():
        raise ReplayError("missing live receipt result")
    unchanged()
    for name in names:
        print(f"FAILED {name}: {outcomes[name]}" if outcomes[name] else f"recorded {name}", flush=True)
    return [name for name in names if outcomes[name]]


def run(arguments, recipes):
    check_lean_environment()
    check_runtime_profile()
    # Receipts recorded a moment ago are results, so they do not make the checkout unclean.
    results = set(json.loads(RECIPES.read_bytes()))

    def current_revision():
        return replay["head_revision"]() if arguments.draft else \
            replay["committed_revision"](results)

    def unchanged():
        with TREE:
            if current_revision() != revision:
                raise ReplayError("the checkout changed after the programs were built")
        return revision
    revision = current_revision()
    replay["STATE"].mkdir(parents=True, exist_ok=True)
    failed = []
    with tempfile.TemporaryDirectory(dir=replay["STATE"], prefix="scratch-") as scratch:
        if arguments.prepared:
            replay["own_cargo_target"]()
        else:
            clean_runtime()
        runner = replay["Runner"](replay["Inventory"](), Path(scratch))
        if arguments.prepared:
            included = read_prepared(runner, recipes, revision)
        else:
            prepare(runner, recipes)
            included = compiled_in()
        runner.live_compiled = compiled_digest(included)
        if not arguments.draft:
            live_inputs.check_compiled(ROOT, recipes, included)
        # But a receipt that a program compiles in changes that program. It must be committed
        # before the build, and this run records it last.
        results -= included
        unchanged()
        if arguments.prepare:
            write_prepared(runner, recipes, revision, included)
            return failed
        if getattr(arguments, "reuse", False):
            if arguments.draft:
                raise ReplayError("draft receipts cannot establish reuse")
            for name in sorted(recipes, key=lambda name: (name in included, live_inputs.run_order(name))):
                refresh_one(runner, name, recipes[name], arguments, unchanged)
            return failed
        if getattr(arguments, "ledger_helper", None):
            count = arguments.workers or ledger_workers.capacity(int(docker("info", "--format", "{{.MemTotal}}")))
            graph = json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())
            ports = ledger_workers.ports_for(min(count, len(recipes)), graph)
            with ledger_workers.reserve(arguments.ledger_helper, ports):
                return run_workers(runner, recipes, arguments, unchanged, included, ports)
        indexer = any(recipe.get("indexer") for recipe in recipes.values())
        with disposable_ledger(arguments.port, indexer) as ledger:
            for name in sorted(recipes, key=lambda name: (name in included, live_inputs.run_order(name))):
                started = time.monotonic()
                try:
                    if arguments.draft:
                        repeat(runner, name, recipes[name], ledger, arguments.cache, unchanged)
                    else:
                        record_shared(runner, name, recipes[name], ledger, arguments, unchanged)
                    print(f"{name} took {time.monotonic() - started:.0f}s", flush=True)
                    print(f"recorded {name}", flush=True)
                except (ReplayError, subprocess.TimeoutExpired) as error:
                    failed.append(name)
                    print(f"FAILED {name}: {error}", flush=True)
    return failed


def choose(known, wanted):
    """Select recipes by receipt path or by file name without its suffix."""
    chosen = {part: name for part in wanted for name in known if part in (name, Path(name).stem)}
    if missing := set(wanted) - chosen.keys():
        raise ReplayError(f"no live recipe for {sorted(missing)}")
    return {name: recipe for name, recipe in known.items() if name in chosen.values()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="+", help="receipt paths, or file names without .json")
    parser.add_argument("--cache", type=Path, required=True,
                        help="directory with the public proof parameters")
    parser.add_argument("--port", type=int, default=PORT)
    parser.add_argument("--ledger-helper", type=Path)
    parser.add_argument("--workers", type=int, choices=range(1, 5))
    phase = parser.add_mutually_exclusive_group()
    phase.add_argument("--prepare", action="store_true",
                       help="build the bundles and the programs, and stop before the node")
    phase.add_argument("--prepared", action="store_true",
                       help="run what --prepare built, if the checkout is still the same")
    parser.add_argument("--reuse", action="store_true",
                        help="compare authenticated run inputs before starting a fresh isolated ledger")
    parser.add_argument("--draft", action="store_true",
                        help="allow local changes, to try a recipe before committing it")
    arguments = parser.parse_args()
    if arguments.ledger_helper and arguments.workers is None and "NOCTIUM_LIVE_WORKERS" in os.environ:
        arguments.workers = int(os.environ["NOCTIUM_LIVE_WORKERS"])
    if arguments.workers is not None and (not arguments.ledger_helper or arguments.workers not in range(1, 5)):
        parser.error("one to four workers require --ledger-helper")
    if arguments.ledger_helper and (not arguments.prepared or arguments.reuse or arguments.draft):
        parser.error("worker ledgers require fresh --prepared runs")
    chosen = choose(json.loads(RECIPES.read_bytes(), object_pairs_hook=live_execution["unique"]), arguments.receipts)
    if arguments.ledger_helper and len(chosen) != len(arguments.receipts):
        parser.error("repeated live receipt")
    require_observer(OBSERVER_PACKAGES)
    failed = run(arguments, chosen)
    if failed:
        sys.exit(f"{len(failed)} of {len(chosen)} runs failed: {failed}")


if __name__ == "__main__":
    try:
        main()
    except (ReplayError, ValueError) as error:
        sys.exit(str(error))
