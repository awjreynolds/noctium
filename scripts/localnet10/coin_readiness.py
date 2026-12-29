import argparse
import copy
import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
identity = importlib.import_module("execution_identity")
FIELDS = identity.FIELDS
reusable_run = identity.reusable_run
execution_payload = importlib.import_module("live_execution").payload
published_files = importlib.import_module("proving_parameters").published_files


def unique(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate JSON field")
    return dict(pairs)


RECORD = "docs/development/coin-claims-localnet-receipt-v2.json"
RUN_CONFIG = json.loads((ROOT / "scripts/localnet10/coin-run.json").read_bytes(), object_pairs_hook=unique)
SOURCE = RUN_CONFIG["source"]
TEST = RUN_CONFIG["test"]
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
COIN_ROWS = RUN_CONFIG["rows"]
CONTRACTS = RUN_CONFIG["contracts"]
REQUIRED_ROWS = {row: COIN_ROWS[row] for row in RUN_CONFIG["qualifyingRows"]}
EXPECTED_LABELS = {f"{contract}.{entry}" for contract, entries in CONTRACTS.items() for entry in entries}
OPERATION_CONTRACT = {entry: contract for contract, entries in CONTRACTS.items() for entry in entries}
DIGEST = re.compile(r"[0-9a-f]{64}\Z")
CHECKPOINT_RESULTS = {"applied before the checkpoint only"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def canonical_digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode())


def digest_files(paths, root=ROOT):
    values = []
    for path in sorted({Path(item) for item in paths}, key=lambda item: str(item)):
        absolute = path if path.is_absolute() else root / path
        if absolute.is_symlink() or not absolute.is_file():
            raise ValueError(f"missing or linked execution input {absolute}")
        values.append([str(absolute.relative_to(root)), sha256(absolute.read_bytes())])
    return canonical_digest(values)


def digest_tree(directory):
    root = Path(directory).resolve()
    if not root.is_dir() or root.is_symlink():
        raise ValueError("missing parameter directory")
    files = sorted(root.rglob("*"))
    if any(path.is_symlink() for path in files):
        raise ValueError("linked parameter input")
    published = published_files()
    regular = [path for path in files if path.is_file() and str(path.relative_to(root)) in published]
    if not regular:
        raise ValueError("empty parameter directory")
    return canonical_digest([[str(path.relative_to(root)), sha256(path.read_bytes())] for path in regular])


def check_emitted_files(receipt, compiled):
    compiled = Path(compiled)
    circuits, impacts = receipt.get("circuits"), receipt.get("impacts")
    if type(circuits) is not dict or type(impacts) is not dict or set(circuits) != EXPECTED_LABELS or set(impacts) != EXPECTED_LABELS:
        raise ValueError("receipt artifact labels differ from the 24 required operations")
    found = {path.name for path in compiled.iterdir() if path.is_file() and path.suffix in (".zkir", ".json")
             and (path.suffix == ".zkir" or path.name.endswith(".impact.json"))}
    expected = {f"{label}.zkir" for label in EXPECTED_LABELS} | {f"{label}.impact.json" for label in EXPECTED_LABELS}
    if found != expected:
        raise ValueError(f"fresh emission file set differs: missing {sorted(expected - found)}; extra {sorted(found - expected)}")
    changed = []
    for label in sorted(EXPECTED_LABELS):
        for extension, expected_digest, field in ((".zkir", circuits[label], "circuit"),
                                                  (".impact.json", impacts[label], "Impact plan")):
            if type(expected_digest) is not str or not DIGEST.fullmatch(expected_digest):
                raise ValueError(f"invalid recorded {field} digest for {label}")
            path = compiled / f"{label}{extension}"
            if path.is_symlink() or not path.is_file() or sha256(path.read_bytes()) != expected_digest:
                changed.append(f"{label}{extension}")
    if changed:
        raise ValueError(f"fresh circuit or plan differs for {', '.join(changed)}")
    return len(EXPECTED_LABELS)


def validate_transaction_records(record):
    calls = record.get("calls")
    transactions = record.get("transactions")
    if (type(calls) is not list or len(calls) != RUN_CONFIG["calls"] or
            type(transactions) is not list):
        raise ValueError(f"coin receipt must have {RUN_CONFIG['calls']} calls and a transaction list")
    if any(type(call) is not dict for call in calls):
        raise ValueError("coin receipt call inventory contains a malformed call")
    allowed = {"applied", *CHECKPOINT_RESULTS}
    if any(call.get("result") not in allowed or call.get("state") != "as expected" for call in calls):
        raise ValueError("coin receipt has an unlisted call outcome or state")
    partial = [call for call in calls if call["result"] in CHECKPOINT_RESULTS]
    expected_partial = {tuple(name.split(".", 1)) for name in RUN_CONFIG["partialCalls"]}
    if {(call.get("contract"), call.get("operation")) for call in partial} != expected_partial or len(partial) != len(expected_partial):
        raise ValueError("both named partial checkpoint controls are required")
    if any(not call.get("nodeReason") or not valid_finality(call.get("finality")) for call in partial):
        raise ValueError("partial checkpoint control lacks finalized node evidence")
    applied = [call for call in calls if call["result"] == "applied"]
    expected_transactions = []
    by_id = {}
    for call in applied:
        name = f"{call.get('contract')}.{call.get('operation')}"
        finality = call.get("finality")
        if not valid_finality(finality):
            raise ValueError(f"applied call has invalid finality {name}")
        txid = finality["transactionId"]
        identity = (finality["blockHash"].removeprefix("0x"), finality["blockHeight"])
        previous = by_id.setdefault(txid, {"identity": identity, "operations": []})
        if previous["identity"] != identity:
            raise ValueError("one transaction ID names different finalized blocks")
        previous["operations"].append(name)
    for txid, item in by_id.items():
        block_hash, height = item["identity"]
        expected_transactions.append({"transactionId": txid, "height": height, "blockHash": block_hash,
                                      "outcome": "TxApplied", "operations": item["operations"]})
    pair = [call for call in applied if (call.get("contract"), call.get("operation")) in {
        ("CoinRelay", "passOn"), ("CoinInbox", "take")}]
    if len(pair) != 2 or pair[0]["finality"]["transactionId"] != pair[1]["finality"]["transactionId"]:
        raise ValueError("both payment legs must be applied in one transaction")
    pair_name = f"{pair[0]['contract']}.{pair[0]['operation']}"
    paired_name = f"{pair[1]['contract']}.{pair[1]['operation']}"
    if not any(set(item["operations"]) == {pair_name, paired_name} for item in transactions):
        raise ValueError("finalized transaction does not contain both payment legs")
    expected_transaction_count = RUN_CONFIG["calls"] - len(RUN_CONFIG["partialCalls"]) - 1
    if len(transactions) != expected_transaction_count or transactions != expected_transactions:
        raise ValueError("finalized transaction groups do not match fully applied calls in order")


def valid_finality(finality):
    return type(finality) is dict and DIGEST.fullmatch(str(finality.get("transactionId", ""))) is not None and (
        DIGEST.fullmatch(str(finality.get("blockHash", "").removeprefix("0x"))) is not None and
        type(finality.get("blockHeight")) is int and finality["blockHeight"] > 0 and
        finality.get("finalizedHash", "").removeprefix("0x") == finality.get("blockHash", "").removeprefix("0x"))


def validate_refusals(record):
    refusals = record.get("refusals")
    if type(refusals) is not list or len(refusals) != RUN_CONFIG["refusals"]:
        raise ValueError(f"coin receipt must have {RUN_CONFIG['refusals']} refusals")
    if any(type(refusal) is not dict for refusal in refusals):
        raise ValueError("coin receipt refusal inventory contains a malformed refusal")
    for refusal in refusals:
        if refusal.get("contractStateAndCoins") != "unchanged" or not refusal.get("nodeReason"):
            raise ValueError("refusal lacks unchanged-state or node-reason evidence")
        if "answer" in refusal:
            if not DIGEST.fullmatch(str(refusal.get("refusedTransaction", ""))):
                raise ValueError("pre-submit refusal lacks a transaction identity")
            answer = refusal["answer"]
            if type(answer) is not dict or answer.get("message") != "Invalid Transaction":
                raise ValueError("pre-submit refusal lacks a rejected ledger answer")
        elif "finality" in refusal:
            if not valid_finality(refusal["finality"]):
                raise ValueError("partial refusal lacks finalized transaction evidence")
        else:
            raise ValueError("refusal has no listed rejection or partial-finality form")


def validate_candidate_rows(calls):
    if type(calls) is not list:
        raise ValueError("coin receipt has no calls")
    for row in REQUIRED_ROWS:
        validate_candidate_row(calls, row)


def validate_candidate_row(calls, row):
    applied = {(call.get("contract"), call.get("operation")) for call in calls if call.get("result") == "applied"}
    for entry in REQUIRED_ROWS[row]:
        if (OPERATION_CONTRACT.get(entry), entry) not in applied:
            raise ValueError(f"{row} lacks fully applied call {entry}")


def validate_coverage(record):
    if record.get("schemaVersion") != 2 or record.get("target") != "midnight-ledger-10-zkir-4.0.0-rc.2":
        raise ValueError("coin receipt has the wrong schema or target")
    if record.get("rows") != COIN_ROWS:
        raise ValueError("coin receipt capability rows differ from the fixed inventory")
    circuits, impacts = record.get("circuits"), record.get("impacts")
    if type(circuits) is not dict or type(impacts) is not dict or set(circuits) != EXPECTED_LABELS or set(impacts) != EXPECTED_LABELS:
        raise ValueError("coin receipt must bind exactly 24 circuits and 24 Impact plans")
    for labels in (circuits, impacts):
        if any(type(value) is not str or not DIGEST.fullmatch(value) for value in labels.values()):
            raise ValueError("coin receipt has an invalid artifact digest")
    calls = record.get("calls")
    validate_candidate_rows(calls)
    validate_transaction_records(record)
    validate_refusals(record)


def receipt_digest(record):
    value = copy.deepcopy(record)
    execution = value.get("execution")
    if type(execution) is not dict:
        raise ValueError("coin receipt lacks execution identity")
    execution.pop("receiptDigest", None)
    return canonical_digest(value)


def verify_seal(record):
    execution = record.get("execution")
    if type(execution) is not dict or execution.keys() != {"inputs", "receiptDigest"}:
        raise ValueError("coin receipt lacks a complete execution identity")
    if execution["receiptDigest"] != receipt_digest(record):
        raise ValueError("coin receipt execution identity checksum differs")
    inputs = execution["inputs"]
    if type(inputs) is not dict or inputs.keys() != FIELDS | {"bundles"}:
        raise ValueError("coin receipt execution identity has missing or unknown inputs")
    if record.get("compilerDigest") != inputs.get("compiler"):
        raise ValueError("coin receipt compiler differs from its execution identity")
    if record.get("runtime", {}).get("binarySha256") != inputs.get("runtimeBinary"):
        raise ValueError("coin receipt runtime binary differs from its execution identity")
    source = record.get("source")
    if (type(source) is not dict or source.get("path") != SOURCE or
            source.get("sha256") != sha256((ROOT / SOURCE).read_bytes()) or
            inputs.get("sourceClosure") != digest_files([SOURCE])):
        raise ValueError("coin receipt source differs from its execution identity")
    if record.get("test") != TEST or record.get("node", {}).get("image") is None:
        raise ValueError("coin receipt lacks its exact test or node image")
    if inputs.get("nodeImage") != sha256(record["node"]["image"].encode()):
        raise ValueError("coin receipt node image differs from its execution identity")
    if inputs.get("genesis") != record.get("genesis", "").removeprefix("0x"):
        raise ValueError("coin receipt genesis differs from its execution identity")
    for label in EXPECTED_LABELS:
        bundle = inputs["bundles"][label]
        if record["circuits"].get(label) != bundle["circuit"] or record["impacts"].get(label) != bundle["plan"]:
            raise ValueError(f"coin receipt artifacts differ from its execution identity for {label}")


def check_reuse(record, current, labels=EXPECTED_LABELS):
    validate_coverage(record)
    verify_seal(record)
    if not reusable_run(record["execution"]["inputs"], current, set(labels)):
        return None
    return f"run reused, made on compiler {record['compilerDigest']}; the present compiler emits the same bytes"


def seal(record, inputs):
    validate_coverage(record)
    value = copy.deepcopy(record)
    value["execution"] = {"inputs": inputs, "receiptDigest": ""}
    value["test"] = TEST
    value.setdefault("runtime", {})["binarySha256"] = inputs["runtimeBinary"]
    value.setdefault("node", {})["image"] = node_image()
    value["execution"]["receiptDigest"] = receipt_digest(value)
    verify_seal(value)
    return value


def write_current_inputs(inputs):
    destination = os.environ.get("NOCTIUM_COIN_INPUTS")
    if not destination:
        return
    path = Path(destination)
    if not path.is_absolute():
        path = ROOT / path
    if path.is_symlink():
        raise ValueError("current coin input output is a linked file")
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(descriptor, "w") as stream:
            stream.write(json.dumps(inputs, sort_keys=True, indent=2) + "\n")
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def node_image():
    chain = runpy_chain()
    return chain["NODE_IMAGE"]


def runpy_chain(root=ROOT):
    import runpy
    return runpy.run_path(str(root / "scripts/development_chain.py"))


def build_inputs(work, runtime_binary, parameters, compiler):
    work = Path(work)
    compiler = str(compiler)
    if not DIGEST.fullmatch(compiler):
        raise ValueError("current compiler digest is invalid")
    binary = Path(runtime_binary)
    if binary.is_symlink() or not binary.is_file():
        raise ValueError("current runtime test binary is missing or linked")
    manifest_names = json.loads((work / "manifests.json").read_bytes(), object_pairs_hook=unique)
    expected_entries = {entry for entries in CONTRACTS.values() for entry in entries}
    if set(manifest_names) != expected_entries:
        raise ValueError("fresh bundle manifest index differs from the 24 expected entries")
    profile = json.loads((ROOT / PROFILE).read_bytes(), object_pairs_hook=unique)
    bundle_inputs = {}
    for label in sorted(EXPECTED_LABELS):
        contract, entry = label.split(".", 1)
        folder = work / "bundles" / entry
        manifest_path = folder / "manifest.json"
        manifest_raw = manifest_path.read_bytes()
        artifact = {"source": SOURCE, "entrypoint": label, "manifestSha256": manifest_names[entry],
                    "compilerDigest": compiler}
        if artifact["manifestSha256"] != sha256(manifest_raw):
            raise ValueError(f"fresh manifest digest differs for {label}")
        bundle_inputs[label] = execution_payload(folder, artifact, compiler, profile["name"])
    return checkout_inputs(ROOT, parameters) | {
        "compiler": compiler, "runtimeBinary": sha256(binary.read_bytes()), "bundles": bundle_inputs,
    }


DRIVERS = (
    "scripts/localnet10/coins.mjs", "scripts/localnet10/bundle.mjs", "scripts/localnet10/coin-receipt.mjs",
    "scripts/localnet10/service-release.mjs", "scripts/localnet10/node-reasons.mjs",
    "scripts/localnet10/stack.mjs", "scripts/localnet10/coin_readiness.py",
    "scripts/localnet10/coin-run.json", "scripts/cargo_target.py",
    "scripts/live_execution.py", "scripts/execution_identity.py", "scripts/compiler_identity.py",
    "scripts/zkir/bootstrap-native.mjs", "scripts/development_chain.py", "scripts/proving_parameters.py",
)


def checkout_inputs(root, parameters):
    chain = runpy_chain(root)
    runtime_paths = [path for path in (root / "runtime").rglob("*") if path.is_file() and "target" not in path.parts]
    tool_paths = ["runtime/Cargo.lock", "runtime/Cargo.toml", "midnight-releases.json", "lean-toolchain"]
    rust_toolchain = root / "runtime/rust-toolchain.toml"
    if rust_toolchain.is_file():
        tool_paths.append("runtime/rust-toolchain.toml")
    test_name_digest = canonical_digest(TEST)
    recipe = RUN_CONFIG
    build_options = {"compile": ["lake", "exe", "noctium", "compile", SOURCE, "--emit", "ledger"],
                     "bundle": ["cargo", "+1.100.0", "run", "--locked", "--manifest-path", "runtime/Cargo.toml",
                                "--features", "localnet", "--bin", "noctium-bundle", "assemble"],
                     "testBuild": ["cargo", "+1.100.0", "test", "--locked", "--manifest-path", "runtime/Cargo.toml",
                                   "--features", "localnet", "--lib", "--no-run", "--message-format=json"],
                     "testRun": [TEST, "--ignored", "--exact", "--nocapture"]}
    parameter_digest = digest_tree(parameters)
    tools = {"files": digest_files(tool_paths, root),
             "cargo": subprocess.check_output(["cargo", "+1.100.0", "--version"], text=True).strip(),
             "node": subprocess.check_output(["node", "--version"], text=True).strip()}
    return {
        "runtimeInputs": digest_files(runtime_paths, root),
        "sourceClosure": digest_files([SOURCE], root),
        "test": test_name_digest,
        "recipe": canonical_digest(recipe),
        "driver": digest_files(DRIVERS, root),
        "parameters": parameter_digest,
        "profile": sha256((root / PROFILE).read_bytes()),
        "nodeImage": sha256(chain["NODE_IMAGE"].encode()),
        "genesis": chain["GENESIS"],
        "network": canonical_digest([chain["SPEC_VERSION"], chain["TRANSACTION_VERSION"], "undeployed"]),
        "buildOptions": canonical_digest(build_options),
        "tools": canonical_digest(tools),
        "initialState": canonical_digest([chain["GENESIS"], "fresh-development-ledger"]),
        "receiptPath": canonical_digest(RECORD),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("inspect", "seal"))
    parser.add_argument("--record", required=True)
    parser.add_argument("--work", required=True)
    parser.add_argument("--compiled", required=True)
    parser.add_argument("--runtime-binary", required=True)
    parser.add_argument("--parameters", required=True)
    parser.add_argument("--compiler", required=True)
    arguments = parser.parse_args()
    path = Path(arguments.record)
    record = json.loads(path.read_bytes(), object_pairs_hook=unique)
    validate_coverage(record)
    try:
        check_emitted_files(record, arguments.compiled)
    except ValueError as error:
        if arguments.mode == "inspect":
            print(json.dumps({"status": "stale", "reason": str(error)}))
            return 0
        raise
    current = build_inputs(arguments.work, arguments.runtime_binary, arguments.parameters, arguments.compiler)
    if arguments.mode == "seal":
        value = seal(record, current)
        path.write_text(json.dumps(value, indent=2) + "\n")
        write_current_inputs(current)
        print(json.dumps({"status": "sealed", "artifacts": len(EXPECTED_LABELS)}))
        return 0
    if "execution" not in record:
        print(json.dumps({"status": "stale", "reason": "coin receipt has no authenticated execution inputs"}))
        return 0
    try:
        message = check_reuse(record, current)
    except (KeyError, TypeError, ValueError) as error:
        message = None
        reason = str(error)
    else:
        reason = "execution inputs changed"
    if message:
        write_current_inputs(current)
        print(json.dumps({"status": "reused", "message": message}))
    else:
        print(json.dumps({"status": "stale", "reason": reason}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
