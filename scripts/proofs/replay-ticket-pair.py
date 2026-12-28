#!/usr/bin/env python3
"""Settle the certified booth and quota pair on a new local chain and try to misuse it.

`--live` needs Docker, the pinned node images and the official parameters. It rechecks its own
transactions and refuses altered copies of its record. `--check` reads only the retained record.
`--audit` proves the two certificates, compiles the operations, makes their keys with the published
program and compares them with the record. It needs no chain.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import runpy
import secrets
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FINALITY = runpy.run_path(str(HERE / "replay-bounded-scalars-finality.py"))
FUNDS = runpy.run_path(str(HERE / "replay-eligibility-escrow-funded.py"))
docker, digest = FINALITY["docker"], FUNDS["digest"]
GENESIS = FINALITY["GENESIS"]
committed_compiler = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["committed_compiler"]
published_program = runpy.run_path(str(ROOT / "scripts/zkir/published_tool.py"))["published_program"]
EXERCISE = ROOT / "tests/exercises/exercise.py"
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
TOOLCHAIN = ROOT / "tests/fixtures/caller-artifact/native-zkir.json"
RECORD = ROOT / "docs/development/ticket-pair-receipt.json"
PIN = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("ticket-pair")["ticket-pair-receipt"]
CARGO_OPTIONS = ["--locked", "--offline", "--manifest-path", "runtime/Cargo.toml", "--features", "localnet"]
CARGO_BUILD = ["cargo", "+1.100.0", "build", *CARGO_OPTIONS]
CARGO = ["cargo", "+1.100.0", "test", *CARGO_OPTIONS, "--test", "ticket_pair"]
PARAMETERS = {"9": FUNDS["SRS"][9]}
# bundle name: contract, entrypoint, source
OPERATIONS = {
    "booth": ("Booth", "sell", "tests/exercises/reference/Booth.lean"),
    "quota": ("Quota", "take", "tests/exercises/reference/Quota.lean"),
    "loose": ("LooseQuota", "take", "tests/exercises/start/LooseQuota.lean"),
}
ARTIFACTS = [f"{contract}.{entry}.{kind}" for contract, entry, _ in OPERATIONS.values()
             for kind in ("zkir", "impact.json", "verifier")]
ROLES = ("booth", "looseQuota", "quota", "strayBooth", "twinQuota")
DEPLOYMENTS = ("quota", "twinQuota", "looseQuota", "booth", "strayBooth")
SELECTOR = "82ea7af29f79916cd27cc6d3f1d81d2b175e7d2ee36613dd3324b40e5fa6de34"
SOLD, LEFT, COUNT = 3, 42, 12
CERTIFICATES = {
    "fixedStatements": 19,
    "axioms": ["Classical.choice", "Quot.sound", "propext"],
    "filesMatchCertifiedOperations": True,
    "saleReproducedByCertifiedPair": True,
}
# The node's own error number for each refused transaction.
NODE_ERRORS = {step: {"code": 1010, "message": "Invalid Transaction", "data": f"Custom error: {number}"}
               for step, number in (("mismatchedCallee", 212), ("changedCount", 212), ("changedTranscript", 115),
                                    ("uncertifiedOperation", 115), ("reversedOrder", 219), ("callerAlone", 212),
                                    ("secondSale", 104))}
# What each row holds, by kind of step.
FIELDS = {
    "deploy": {"step", "outcome", "role", "transaction", "extrinsicPrefix", "receipt"},
    "accepted": {"step", "outcome", "transaction", "extrinsicPrefix", "receipt", "audited"},
    "refused": {"step", "outcome", "transaction", "ledgerReason", "hostReason", "nodeError", "atHeight",
                "blockTime", "audited"},
    "overdraw": {"step", "outcome", "count", "sold", "left", "callerPrepared", "calleeReason"},
    "admissible": {"step", "outcome", "atHeight"},
}
OVERDRAW = {"step": "overdraw", "outcome": "refused", "count": 31, "sold": 15, "left": 30, "callerPrepared": True,
            "calleeReason": "unsigned subtraction underflow"}
ADMISSIONS = {
    "booth+quota": None,
    "booth+twinQuota": "caller state or callee address",
    "booth+looseQuota": "callee operation",
    "strayBooth+looseQuota": "callee operation",
}
# step: reason of the pinned ledger rules, reason of the composition host
REFUSALS = {
    "mismatchedCallee": ("ClaimedCallMissing", "InvalidIntent"),
    "changedCount": ("ClaimedCallMissing", "InvalidIntent"),
    "changedTranscript": ("InvalidProof", None),
    "uncertifiedOperation": ("InvalidProof", "BindingMismatch"),
    "reversedOrder": ("CallSequencingViolation", "InvalidIntent"),
    "callerAlone": ("ClaimedCallMissing", "InvalidIntent"),
    "secondSale": ("ReadMismatch", None),
}
STEPS = [("deploy", "accepted")] * 5 + [
    (name, "refused") for name in list(REFUSALS)[:6]] + [
    ("secondSaleAdmitted", "admissible"), ("sale", "accepted"), ("secondSale", "refused"),
    ("overdraw", "refused"), ("uncertifiedPair", "accepted"), ("calleeAlone", "accepted")]
# accepted step: calls in intent order, then [sold, left] before and after
SETTLED = {
    "sale": (("booth", "quota"), [3, 42], [15, 30]),
    "uncertifiedPair": (("strayBooth", "looseQuota"), [3, 42], [15, 42]),
    "calleeAlone": (("quota",), [15, 30], [15, 29]),
}
# refused step: calls in intent order, the operation which proved each call, and whether the
# booth's claim names the second call
REFUSED = {
    "mismatchedCallee": (("booth", "twinQuota"), ["booth", "quota"], False),
    "changedCount": (("booth", "quota"), ["booth", "quota"], False),
    "changedTranscript": (("booth", "quota"), ["booth", None], True),
    "uncertifiedOperation": (("booth", "quota"), ["booth", "loose"], True),
    "reversedOrder": (("quota", "booth"), ["quota", "booth"], None),
    "callerAlone": (("booth",), ["booth"], None),
    "secondSale": (("booth", "quota"), ["booth", "quota"], True),
}
RECEIPT = {"blockHash", "height", "finalizedHash", "finalizedHeight", "extrinsicHash", "extrinsicIndex",
           "transactionId", "intentId", "states"}


def require(ok, label):
    if not ok:
        raise ValueError("ticket pair: " + label)


def same(value, expected):
    """Equal values of equal types. JSON true must not pass for 1."""
    return json.dumps(value, sort_keys=True) == json.dumps(expected, sort_keys=True)


def unique(pairs):
    require(len({key for key, _ in pairs}) == len(pairs), "duplicate JSON key")
    return dict(pairs)


def is_digest(value):
    return type(value) is str and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def raw(value, label):
    require(type(value) is str and value and value == value.lower(), label)
    try:
        return bytes.fromhex(value)
    except ValueError:
        raise ValueError("ticket pair: " + label) from None


def validate_receipt(row, addresses, previous):
    receipt = row["receipt"]
    require(type(receipt) is dict and set(receipt) == RECEIPT, "receipt fields")
    require(all(is_digest(receipt[k]) for k in ("blockHash", "finalizedHash", "extrinsicHash",
                                                 "transactionId", "intentId")), "receipt digests")
    height, finalized = receipt["height"], receipt["finalizedHeight"]
    require(type(height) is int and type(finalized) is int and type(receipt["extrinsicIndex"]) is int
            and previous < height <= finalized, "receipt order")
    require((height == finalized) == (receipt["blockHash"] == receipt["finalizedHash"]), "finalized head")
    require(sorted(receipt["states"]) == sorted(addresses), "changed contracts")
    for state in receipt["states"].values():
        raw(state, "state bytes")
    return height


def validate_transaction(row):
    """The finalized extrinsic is its short prefix followed by the retained transaction."""
    transaction = raw(row["transaction"], "transaction bytes")
    if "receipt" in row:
        prefix = raw(row["extrinsicPrefix"], "extrinsic prefix")
        require(hashlib.blake2b(prefix + transaction, digest_size=32).hexdigest()
                == row["receipt"]["extrinsicHash"], "extrinsic hash")
    return transaction


def validate_calls(audited, addresses, roles):
    """Compare the audited calls with the deployed addresses, in intent order."""
    calls = audited["calls"]
    require([call["address"] for call in calls] == [addresses[role] for role in roles], "call order")
    for call in calls:
        booth = call["address"] in (addresses["booth"], addresses["strayBooth"])
        require(call["entrypoint"] == ("sell" if booth else "take") and len(call["claims"]) == booth
                and (booth or call["selector"] == SELECTOR), "entrypoints")
    if len(calls) == 2 and roles[0] in ("booth", "strayBooth"):
        claim = {"target": calls[1]["address"], "selector": SELECTOR, "commitment": calls[1]["commitment"]}
        return same(calls[0]["claims"], [claim])
    return None


def validate_settled(audited, addresses, step):
    roles, before, after = SETTLED[step]
    require(set(audited) == {"calls", "provedBy", "before", "after"}, step + " audit")
    require(validate_calls(audited, addresses, roles) in (None, True), step + " claim")
    provers = ["loose" if role == "looseQuota" else "booth" if "ooth" in role else "quota" for role in roles]
    require(same(audited["provedBy"], provers), step + " proofs")
    require(same([audited["before"], audited["after"]], [before, after]), step + " totals")


def validate_refused(audited, addresses, step):
    roles, provers, claimed = REFUSED[step]
    require(set(audited) == {"calls", "provedBy", "ledgerReason"}, step + " audit")
    require(validate_calls(audited, addresses, roles) is claimed, step + " claim")
    require(same(audited["provedBy"], provers), step + " proofs")
    require(audited["ledgerReason"] == REFUSALS[step][0], step + " audited reason")


def validate_scope(report):
    fields = {"schemaVersion", "releaseCredit", "independentAuthors", "genesis", "start", "blocksScanned",
              "compilerRevision", "artifacts", "bundles", "certificates", "runtimeCodeHash", "metadataSha256",
              "addresses", "admissions", "steps"}
    require(type(report) is dict and set(report) == fields, "record fields")
    require(same([report["schemaVersion"], report["releaseCredit"], report["independentAuthors"]],
                 [1, False, False]) and report["genesis"] == GENESIS, "scope")
    artifacts = report["artifacts"]
    require(sorted(artifacts) == sorted(ARTIFACTS) and all(map(is_digest, artifacts.values()))
            and len(set(artifacts.values())) == len(ARTIFACTS), "artifacts")
    require(set(report["bundles"]) == set(OPERATIONS) and all(map(is_digest, report["bundles"].values())), "bundles")
    revision = report["compilerRevision"]
    require(type(revision) is str and len(revision) == 40, "compiler revision")
    require(same(report["certificates"], CERTIFICATES), "certificates")
    require(is_digest(report["runtimeCodeHash"]) and is_digest(report["metadataSha256"]), "runtime identity")
    addresses = report["addresses"]
    require(sorted(addresses) == sorted(ROLES) and all(map(is_digest, addresses.values()))
            and len(set(addresses.values())) == len(ROLES), "addresses")
    require(same(report["admissions"], ADMISSIONS), "admissions")


def validate_rows(steps):
    require([(row["step"], row["outcome"]) for row in steps] == STEPS, "steps")
    for row in steps:
        kind = row["step"] if row["step"] in FIELDS else row["outcome"]
        require(set(row) == FIELDS[kind], row["step"] + " fields")
    require([row["role"] for row in steps[:5]] == list(DEPLOYMENTS), "deployment role")
    require(same(steps[-3], OVERDRAW), "overdraw")
    transactions = [validate_transaction(row) for row in steps if "transaction" in row]
    require(len(set(transactions)) == len(transactions), "repeated transaction")


def validate_step(row, addresses, height):
    """Check one row and return the height which the next row may not precede."""
    step = row["step"]
    if "receipt" in row:
        roles = [row["role"]] if step == "deploy" else SETTLED[step][0]
        height = validate_receipt(row, [addresses[role] for role in roles], height)
        if step != "deploy":
            validate_settled(row["audited"], addresses, step)
    elif "atHeight" in row:
        require(type(row["atHeight"]) is int and row["atHeight"] >= height, step + " height")
        height = row["atHeight"]
    if step in REFUSALS:
        require(same([row["ledgerReason"], row["hostReason"]], list(REFUSALS[step])), step + " reason")
        require(same(row["nodeError"], NODE_ERRORS[step]), step + " node error")
        require(type(row["blockTime"]) is int, step + " block time")
        validate_refused(row["audited"], addresses, step)
    return height


def validate(report):
    """Check everything that needs no compiled tool. `audit` in Rust rechecks the bytes."""
    validate_scope(report)
    start, steps = report["start"], report["steps"]
    require(set(start) == {"height", "blockHash"} and type(start["height"]) is int
            and is_digest(start["blockHash"]), "start")
    validate_rows(steps)
    height = start["height"]
    for row in steps:
        height = validate_step(row, report["addresses"], height)
    require(type(report["blocksScanned"]) is int and report["blocksScanned"] >= height, "scanned blocks")
    return {"saleHeight": settled_sale(report)["receipt"]["height"], "steps": len(steps)}


def run(args, env, label, timeout=1800):
    result = subprocess.run([str(a) for a in args], cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout)
    require(result.returncode == 0, f"{label} failed:\n{result.stdout[-6000:]}")
    return result.stdout


def certify(work, env):
    """Judge both teams' files and the joint invariant, then lower the certified operations."""
    exercise = work / "joint"
    run([sys.executable, "-B", EXERCISE, "start", "joint-invariant", exercise], env, "exercise start")
    for name in ("Booth", "BoothProof", "Quota", "QuotaProof", "Joint"):
        shutil.copy(ROOT / f"tests/exercises/reference/{name}.lean", exercise)
    output = run([sys.executable, "-B", EXERCISE, "check", "joint-invariant", exercise], env, "exercise check")
    require("19 fixed statements hold and replay in an empty kernel" in output, "joint statements")
    run(["lake", "build", "Noctium.Verification.CallCertificate", "Noctium.Verification.ShippedCertificate"],
        env, "lake build")
    env = dict(env, **json.loads((exercise / "support/environment.json").read_text()))
    emitted, artifacts = work / "emitted", {}
    for contract, entry, source in OPERATIONS.values():
        run(["noctium", "compile", exercise / f"{contract}.lean", "--target", PROFILE, "--emit", "ledger",
             "--output", emitted / contract], env, f"compile {contract}")
        for suffix in ("zkir", "impact.json"):
            name = f"{contract}.{entry}.{suffix}"
            artifacts[name] = digest(emitted / contract / name)
        require((exercise / f"{contract}.lean").read_bytes() == (ROOT / source).read_bytes(), "source")
    return env, emitted, artifacts


def check_receipt(env, emitted, sale=None):
    """Compare the certified operations with the emitted files, and with the settled sale."""
    extra = []
    if sale:
        path = emitted.parent / "sale.json"
        path.write_text(json.dumps(sale))
        extra = [path]
    output = run(["lean", "-D", "warningAsError=true", "--run", "scripts/proofs/TicketPairReceipt.lean",
                  emitted, *extra], env, "receipt comparison").splitlines()
    expected = ["three certified operations lower to the emitted files"]
    require(output == expected + ["the certified pair reproduces the recorded sale"] * len(extra), "receipt output")


def generate_verifier(work, env, program, bundle):
    """Make the keys with the published program, which shares no code with the bundler."""
    contract, entry, _ = OPERATIONS[bundle]
    circuit, keys = work / "emitted" / contract / f"{contract}.{entry}.zkir", work / f"{bundle}-keys"
    keys.mkdir()
    run([program, "compile", circuit, keys / "entrypoint.prover", keys / "entrypoint.verifier"],
        dict(env, MIDNIGHT_PP=str(work / "params")), f"keys for {bundle}")
    return {f"{contract}.{entry}.verifier": digest(keys / "entrypoint.verifier")}


def assemble(work, env, compiler):
    """Pin one bundle per operation. The bundler makes the keys from the emitted circuit."""
    env = dict(env, MIDNIGHT_PP=str(work / "params"))
    run([*CARGO_BUILD, "--bin", "noctium-bundle"], env, "bundler build")
    bundler = Path(env["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
    (work / "bundles").mkdir()
    pins, verifiers = {}, {}
    for bundle, (contract, entry, source) in OPERATIONS.items():
        base, name = work / "emitted" / contract, f"{contract}.{entry}"
        parts = {"source": (source, ROOT / source), "circuit": (f"{name}.zkir", base / f"{name}.zkir"),
                 "plan": (f"{name}.impact.json", base / f"{name}.impact.json"),
                 "metadata": ("noctium.json", base / "noctium.json"),
                 "abi": ("noctium_native.h", compiler.header),
                 "profile": ("target.json", PROFILE),
                 "toolchain": ("native-zkir.json", TOOLCHAIN)}
        recipe = work / f"{bundle}.json"
        recipe.write_text(json.dumps({"schemaVersion": 2, "compilerDigest": compiler.digest, "files": [
            {"role": role, "name": label, "input": str(path)} for role, (label, path) in parts.items()]}))
        output = work / "bundles" / bundle
        pins[bundle] = json.loads(run([bundler, "assemble", recipe, output], env, "bundle"))["manifestSha256"]
        run([bundler, "verify", output, pins[bundle]], env, "bundle check")
        verifiers[f"{name}.verifier"] = digest(output / "keys/entrypoint.verifier")
    return pins, verifiers


def rpc(endpoint, method, params=()):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": list(params)}).encode()
    request = urllib.request.Request(endpoint, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=10) as response:
        return json.load(response)["result"]


def remove(commands):
    """Remove only the containers and networks named here, and report the first failure."""
    first = None
    for command in commands:
        try:
            docker(*command)
        except Exception as error:
            first = first or error
    if first:
        raise RuntimeError("owned Docker cleanup failed") from first


@contextmanager
def disposable_node():
    """Start one offline development node behind a relay on a free loopback port."""
    name, owned = "noctium-pair-" + secrets.token_hex(5), []
    try:
        for network, flags in ((name, ["--internal"]), (name + "-bridge", [])):
            docker("network", "create", *flags, network)
            owned.insert(0, ("network", "rm", network))
        limits = ("--cap-drop", "ALL", "--security-opt", "no-new-privileges")
        docker("create", "--pull", "never", "--network", name, "--name", name, *limits, "--cpus=2",
               "--memory=3g", "--pids-limit=512", "--env", "CFG_PRESET=dev", FINALITY["NODE_IMAGE"], "--dev",
               "--force-authoring", "--base-path", "/tmp/noctium-dev", "--no-telemetry", "--reserved-only",
               "--state-pruning", "archive", "--blocks-pruning", "archive", "--rpc-external", "--rpc-cors", "all")
        owned.insert(0, ("rm", "-f", "-v", name))
        docker("start", name)
        forward = ("const net=require('net');net.createServer(s=>{const t=net.connect(9944,'" + name
                   + "');s.pipe(t);t.pipe(s);s.on('error',()=>t.destroy());t.on('error',()=>s.destroy());"
                   "}).listen(9944,'0.0.0.0');")
        relay = name + "-relay"
        docker("create", "--pull", "never", "--network", name + "-bridge", "--read-only", "--name", relay, *limits,
               "-p", "127.0.0.1::9944", "--entrypoint", "node", FINALITY["RELAY_IMAGE"], "-e", forward)
        owned.insert(0, ("rm", "-f", "-v", relay))
        docker("start", relay)
        docker("network", "connect", name, relay)
        endpoint = "http://" + docker("port", relay, "9944/tcp").splitlines()[0]
        wait_for_genesis(endpoint)
        yield endpoint
    finally:
        remove(owned)


def wait_for_genesis(endpoint):
    for _ in range(90):
        try:
            found = rpc(endpoint, "chain_getBlockHash", [0])
            height = int(rpc(endpoint, "chain_getHeader", [rpc(endpoint, "chain_getFinalizedHead")])["number"], 16)
        except (OSError, KeyError, ValueError, TypeError):
            found, height = None, 0
        require(found in (None, "0x" + GENESIS), "unexpected genesis")
        if found and height > 1:
            return
        time.sleep(1)
    raise RuntimeError("disposable node unavailable")


def cargo_test(name, env):
    output = run([*CARGO, name, "--", "--ignored", "--exact", "--nocapture"], env, f"{name} test")
    require(output.count("1 passed; 0 failed") == 1
            and output.splitlines().count(f"test {name} ... ok") == 1, f"{name} test did not run")
    return output


def read_chain(endpoint, live, start):
    """Take each accepted extrinsic from its canonical block, and look for refused ones."""
    tip = int(rpc(endpoint, "chain_getHeader", [rpc(endpoint, "chain_getFinalizedHead")])["number"], 16)
    refused = [row["transaction"] for row in live["steps"] if "ledgerReason" in row]
    blocks = {}
    for height in range(start["height"] + 1, tip + 1):
        block_hash = rpc(endpoint, "chain_getBlockHash", [height])
        blocks[height] = block_hash, rpc(endpoint, "chain_getBlock", [block_hash])["block"]["extrinsics"]
        require(not any(item in extrinsic for item in refused for extrinsic in blocks[height][1]),
                "a refused transaction was included")
    for row in live["steps"]:
        if "receipt" in row:
            block_hash, extrinsics = blocks[row["receipt"]["height"]]
            require(block_hash == "0x" + row["receipt"]["blockHash"], "canonical block")
            head = row["receipt"]["finalizedHeight"]
            require(head in blocks and blocks[head][0] == "0x" + row["receipt"]["finalizedHash"],
                    "canonical finalized head")
            extrinsic = extrinsics[row["receipt"]["extrinsicIndex"]][2:]
            require(extrinsic.endswith(row["transaction"]), "finalized extrinsic")
            row["extrinsicPrefix"] = extrinsic.removesuffix(row["transaction"])
    return tip


def audit(work, env, report):
    """Let the Rust test derive every call, state, proof owner and refusal from the bytes."""
    (work / "record.json").write_text(json.dumps(report))
    cargo_test("audit", env)
    found = json.loads((work / "audit.json").read_text())
    require(same(found["admissions"], report["admissions"]), "audited admissions")
    require(same(found["verifiers"], {bundle: report["artifacts"][f"{contract}.{entry}.verifier"]
                                      for bundle, (contract, entry, _) in OPERATIONS.items()}), "audited keys")
    return found["steps"]


def recheck(work, env, report):
    """Audit a finished record and require the same calls, proof owners and reasons."""
    found = audit(work, env, report)
    recorded = {row["step"]: row["audited"] for row in report["steps"] if "audited" in row}
    differing = [step for step in recorded if not same(found.get(step), recorded[step])]
    require(not differing and set(found) == set(recorded), f"audited steps differ: {differing}")
    return len(found)


def altered_records(report):
    """Records with one false statement each, and the audit's reason to refuse them."""
    def alter(change):
        copy = json.loads(json.dumps(report))
        rows = {row.get("role", row["step"]): row for row in copy["steps"]}
        change(rows, copy["addresses"])
        return copy

    def keep_quota(rows, at):
        rows["sale"]["receipt"]["states"][at["quota"]] = rows["quota"]["receipt"]["states"][at["quota"]]

    def rename_deployment(rows, at):
        states = rows["looseQuota"]["receipt"]["states"]
        states[at["looseQuota"]] = rows["quota"]["receipt"]["states"][at["quota"]]

    def refuse_sale(rows, _):
        rows["reversedOrder"]["transaction"] = rows["sale"]["transaction"]

    def change_refusal(rows, _):
        rows["reversedOrder"]["audited"]["ledgerReason"] = "InvalidProof"

    def accept_second_sale(rows, _):
        rows["calleeAlone"]["transaction"] = rows["secondSale"]["transaction"]

    return [(alter(keep_quota), "replayed state differs from the receipt"),
            (alter(rename_deployment), "deployment transaction differs from its receipt"),
            (alter(refuse_sale), "the ledger rules accept a refused transaction"),
            (alter(change_refusal), "audited steps differ: ['reversedOrder']"),
            (alter(accept_second_sale), "accepted call fails: ReadMismatch")]


def refuse_altered(work, env, report):
    altered = altered_records(report)
    for record, reason in altered:
        try:
            recheck(work, env, record)
        except ValueError as error:
            require(reason in str(error), "altered record failed for another reason:\n" + str(error))
        else:
            require(False, "the audit accepts an altered record: " + reason)
    return len(altered)


def sale_values(row):
    """The public values of the settled sale, in the form which the Lean comparison reads."""
    (sold, left), (sold_after, left_after) = row["audited"]["before"], row["audited"]["after"]
    claim = row["audited"]["calls"][0]["claims"][0]
    return {"address": list(bytes.fromhex(claim["target"])), "selector": list(bytes.fromhex(claim["selector"])),
            "commitment": claim["commitment"], "count": sold_after - sold, "sold": sold, "left": left,
            "soldAfter": sold_after, "leftAfter": left_after}


def environment(work, pins, cache):
    exchange = work / "exchange"
    exchange.mkdir(mode=0o700)
    FUNDS["prepare_parameters"](work, cache=cache)
    return dict(os.environ, NOCTIUM_PAIR_ROOT=str(work), CARGO_NET_OFFLINE="true",
                NOCTIUM_PAIR_PINS=json.dumps({"bundles": pins, "parameters": PARAMETERS}))


def settled_sale(report):
    return next(row for row in report["steps"] if row["step"] == "sale")


def run_live(work, output):
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    compiler = committed_compiler(
        ROOT, *(source for _, _, source in OPERATIONS.values()), PROFILE.relative_to(ROOT),
        proof_imports=("tests/exercises/start/Terms.lean",), proof=True)
    env = environment(work, {}, cache)
    lean_env, emitted, artifacts = certify(work, env)
    check_receipt(lean_env, emitted)
    pins, verifiers = assemble(work, env, compiler)
    artifacts |= verifiers
    env["NOCTIUM_PAIR_PINS"] = json.dumps({"bundles": pins, "parameters": PARAMETERS})
    run([*CARGO, "--no-run"], env, "test build")
    with disposable_node() as endpoint:
        head = rpc(endpoint, "chain_getFinalizedHead")
        start = {"blockHash": head[2:], "height": int(rpc(endpoint, "chain_getHeader", [head])["number"], 16)}
        print(cargo_test("live", dict(env, NOCTIUM_PAIR_NODE=endpoint)), file=sys.stderr)
        live = json.loads((work / "live.json").read_text())
        scanned = read_chain(endpoint, live, start)
    report = {"schemaVersion": 1, "releaseCredit": False, "independentAuthors": False, "genesis": GENESIS,
              "start": start, "blocksScanned": scanned, "compilerRevision": compiler.commit, "artifacts": artifacts,
              "bundles": pins, "certificates": CERTIFICATES, **live}
    for step, found in audit(work, env, report).items():
        next(row for row in report["steps"] if row["step"] == step)["audited"] = found
    audited, refused = recheck(work, env, report), refuse_altered(work, env, report)
    check_receipt(lean_env, emitted, sale_values(settled_sale(report)))
    output.write_text(json.dumps(report, sort_keys=True, indent=1) + "\n")
    return {"liveLedgerRun": True, "recordSha256": digest(output), "auditedSteps": audited,
            "alteredRecordsRefused": refused, **validate(report)}


def check_live_summary(output, summary):
    report = json.loads(output.read_bytes())
    expected = {"liveLedgerRun": True, "recordSha256": digest(output), "auditedSteps": 10,
                "alteredRecordsRefused": 5, **validate(report)}
    require(same(summary, expected), "live summary differs from the audited ticket record")


def check_record(content, pin):
    require(hashlib.sha256(content).hexdigest() == pin, "record pin")
    report = json.loads(content, object_pairs_hook=unique)
    return report, {"liveLedgerRun": False, "recordSha256": pin, **validate(report)}


def run_audit(work):
    """Prove both certificates, then compare fresh files and keys with those of the record."""
    recorded = check_record(RECORD.read_bytes(), PIN)[0]["artifacts"]
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    program, identity = published_program(cache / "build/published/zkir-v4")
    env = environment(work, {}, cache)
    lean_env, emitted, artifacts = certify(work, env)
    check_receipt(lean_env, emitted)
    for bundle in OPERATIONS:
        artifacts |= generate_verifier(work, env, program, bundle)
    differing = sorted(name for name in recorded if artifacts.get(name) != recorded[name])
    require(not differing, f"files differ from the record: {differing}")
    return {"liveLedgerRun": False, "tool": identity, "artifacts": artifacts, "certificates": CERTIFICATES}


def main():
    signal.signal(signal.SIGTERM, lambda number, _: sys.exit(128 + number))
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--live", type=Path, metavar="NEW_RECORD")
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    if args.check:
        result = check_record(RECORD.read_bytes(), PIN)[1]
    else:
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch, prefix="ticket-pair.") as directory:
            work = Path(directory)
            result = run_live(work, args.live.resolve()) if args.live else run_audit(work)
    if args.live:
        check_live_summary(args.live, result)
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
