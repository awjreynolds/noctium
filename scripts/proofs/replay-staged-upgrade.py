"""Run the same-schema staged verifier change on a new local Ledger 10 chain."""
import argparse
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import re
import runpy
import signal
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARCHIVE = runpy.run_path(str(ROOT / "sdk/typescript/test/installed/archive.py"))
COUNTER = runpy.run_path(str(HERE / "replay-private-counter-finality.py"))
AUDIT = COUNTER["AUDIT"]
IDENTITY = runpy.run_path(str(HERE.parent / "compiler_identity.py"))
is_digest = IDENTITY["is_digest"]
SCOPE = {"start", "genesis", "compilerDigest", "releaseCredit", "pins", "receipts"}
PINS = {
    "prior": "bf05b9ca0369f9e04236138b3b1a892b94af83fb69f201333e5db027d8c77fc6",
    "replacement": "b2548b7e8ad9cc00c20545664c8bc70e856d5b8d3daa24365fba710065ce56ae",
    "sibling": "f9d6486423046be6dce6cdccd3716dc74ff0266f4163d9d0c786692eac5608f7",
}
CASE = "localnet::tests::staged_upgrade::finalized_calls_survive_staged_replacement_and_lock"
RECOVERY_CASE = "localnet::tests::staged_upgrade::recovers_replacement_and_lock_after_broadcast"
CARGO = ["cargo", "+1.100.0", "test", "--locked", "--offline", "--manifest-path", "runtime/Cargo.toml",
         "--features", "localnet", "--lib"]
EVENTS = ("Deploy", "Call", "Maintain", "Call", "Maintain")
PROPOSAL_RECORD = ROOT / "docs/development/sdk-staged-upgrade-proposal.json"
PROPOSAL_PIN = "4c49782f3756526b335ecd900c30b7464316474bbd8b47debfcfd03bb5c6abdc"
INSTALLED_PROPOSAL_RECORD = ROOT / "docs/development/sdk-staged-upgrade-proposal-installed.json"
INSTALLED_PROPOSAL_PIN = "ecaa9346a05a807a4b8141bf7dcd18a409df9f1b373b4eed9650805066ba6924"
INSTALLED_RECORD = ROOT / "docs/development/sdk-staged-upgrade-installed.json"
INSTALLED_PIN = "518cadbfe0ff2fba0f262a25f05fe3c92a7c3a1366a35d2ed2d274a0e80b4876"
NODE_RECORD = ROOT / "docs/development/sdk-staged-upgrade-node.json"
NODE_PIN = "12e4e865fd991d6b7951cd673c5b8e19bcf5d484f4f5e4e078ab27a3b9e7539d"
RECOVERY_RECORD = ROOT / "docs/development/sdk-staged-upgrade-recovery.json"
RECOVERY_PIN = "03467ea243e6c9f6033752ac76cfd3bc2d36ffd8f3ec433aba4167ace9c070a7"
RECORD = ROOT / "docs/development/sdk-staged-upgrade.json"
PIN = "a4b01fa7420ee0b8e7e9b36b4f2d8ff74583d0a55cf1a2ff95e9d7133c299f8c"


PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
OPERATION = "updateValue"
VERIFIERS = {
    "prior": "2090541963108e7c59573570204f942173e6b614e02428ae5b32e9eec0302ea6",
    "replacement": "45232b4871f079cee3f6bb719c0765399c64fb6c92493056e3326faffe20dbc9",
}
REFUSALS = ["foreignSigner", "alteredBytes", "fundingApproval", "signingApproval"]
LOCK_REFUSALS = ["crossedUpdate", "spentUpdate"]
KEY_TAG = b"midnight:signature-verifying-key[v1]:".hex()
SIGNING_TAG = b"midnight:contract-maintenance-update-signing-envelope[v3]:".hex()
PROPOSAL_FIELDS = {"profile", "action", "counter", "ttl", "authorityKeyHex", "currentStateSha256",
                   "expectedStateSha256", "verifierChanges", "locksContract", "signingBytesHex", "signingBytesSha256",
                   "approvals", "refusals"}


def require(ok, label):
    if not ok:
        raise ValueError("staged upgrade: " + label)


def validate(report):
    require(type(report) is dict, "report type")
    IDENTITY["check_compiler"](report)
    require(set(report) == SCOPE, "scope fields")
    require(report["releaseCredit"] is False, "scope releaseCredit")
    require(report["genesis"] == AUDIT["GENESIS"], "scope genesis")
    require(report["pins"] == PINS, "scope pins")
    return validate_receipts(report["start"], report["receipts"], EVENTS)


def validate_receipts(start, rows, events):
    """Require one contract's finalized receipts in order, each with its exact state bytes."""
    previous = AUDIT["start_height"](start)
    require(type(rows) is list and len(rows) == len(events), "receipt count")
    for event, row in zip(events, rows, strict=True):
        require(type(row) is dict and set(row) == AUDIT["FIELDS"] | {"contractStateHex", "contractStateBytes"},
                "receipt fields")
        text, size = row["contractStateHex"], row["contractStateBytes"]
        require(type(size) is int and 0 < size < 65536 and type(text) is str and len(text) == 2 * size, "state size")
        try:
            state = bytes.fromhex(text)
        except ValueError:
            raise ValueError("staged upgrade: state hex") from None
        require(text == state.hex(), "state bytes")
        AUDIT["validate_row"]({k: row[k] for k in AUDIT["FIELDS"]}, event, hashlib.sha256(state).hexdigest())
        require(row["contractAddress"] == rows[0]["contractAddress"], "contract address")
        require(int(row["height"]) > previous, "inclusion order")
        require({row["blockHash"], row["finalizedHash"]}.isdisjoint({AUDIT["GENESIS"], start["blockHash"]}),
                "reused start or genesis")
        previous = int(row["finalizedHeight"])
    for first, second in combinations(rows, 2):
        AUDIT["distinct_receipts"](first, second)
    return rows


def check_recovery_entry(entry, expected):
    require(type(entry) is dict and entry.keys() == expected.keys(), "maintenance recovery fields")
    for key, value in expected.items():
        require(type(entry[key]) is type(value) and entry[key] == value, f"maintenance recovery {key}")


def validate_recovery(report, *, node=False):
    require(type(report) is dict and "recoveries" in report, "missing recovery evidence")
    rows = validate({key: value for key, value in report.items() if key != "recoveries"})
    recoveries = report["recoveries"]
    require(type(recoveries) is list and len(recoveries) == 2, "recovery count")
    phases = ("Submitted" if node else "AwaitingCas", "AwaitingCas")
    for entry, row, phase in zip(recoveries, (rows[2], rows[4]), phases, strict=True):
        expected = {
            "transactionId": row["transactionId"],
            "deploymentTransactionId": rows[0]["transactionId"],
            "phaseAfterLostAcknowledgement": "Submitted",
            "terminalPhase": "Committed",
            "terminalReplayMatched": True,
            "publicClientResumePhase": phase,
            "childExitCode": 42,
            "submissions": 1,
            "recoverySubmissions": 0,
        }
        check_recovery_entry(entry, expected)
    return rows


def validate_observation(entry, row, phase, count):
    """Match one host's recovery with the finalized inclusion."""
    fields = AUDIT["FIELDS"] | {"contractStateBytes", "resumePhase", "casRequests"}
    require(type(entry) is dict and set(entry) == fields and type(entry["contractStateBytes"]) is int,
            "recovery receipt fields")
    require(entry["resumePhase"] == phase and type(entry["casRequests"]) is int
            and entry["casRequests"] == count, "private commit")
    AUDIT["validate_row"]({k: entry[k] for k in AUDIT["FIELDS"]}, "Maintain", row["contractStateSha256"])
    require(all(entry[k] == row[k] for k in fields - {"finalizedHeight", "finalizedHash", "resumePhase", "casRequests"}),
            "recovery inclusion")


def validate_node_recovery(report):
    require(type(report) is dict and "nodeRecoveries" in report, "missing Node recovery")
    rows = validate_recovery({key: value for key, value in report.items() if key != "nodeRecoveries"}, node=True)
    observed = report["nodeRecoveries"]
    require(type(observed) is list and len(observed) == 2, "Node recovery count")
    for pair, row, recovery in zip(observed, (rows[2], rows[4]), report["recoveries"], strict=True):
        require(type(pair) is dict and set(pair) == {"accepted", "terminal"}, "Node phases")
        for key, phase, count, tip in (("accepted", recovery["publicClientResumePhase"], 1, row),
                                       ("terminal", "Committed", 0, rows[-1])):
            entry = pair[key]
            validate_observation(entry, row, phase, count)
            require(int(entry["finalizedHeight"]) >= int(tip["finalizedHeight"])
                    and (entry["finalizedHeight"] != tip["finalizedHeight"]
                         or entry["finalizedHash"] == tip["finalizedHash"]), "Node head")
    # The first private commit must precede the successor call. Terminal replays follow the lock.
    observations = [observed[0]["accepted"], observed[1]["accepted"],
                    observed[0]["terminal"], observed[1]["terminal"]]
    require(int(observations[0]["finalizedHeight"]) < int(rows[3]["height"]), "Node commit order")
    require(heads_advance(observations), "Node replay order")
    return rows


def heads_advance(observations):
    """A finalized head never moves back, and one height has one block."""
    return all(int(left["finalizedHeight"]) <= int(right["finalizedHeight"])
               and (left["finalizedHeight"] != right["finalizedHeight"]
                    or left["finalizedHash"] == right["finalizedHash"])
               for left, right in zip(observations, observations[1:]))


def file_digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def install_sdk(work, source, pin):
    archive = work / "sdk.tgz"
    shutil.copyfile(source, archive)
    require(file_digest(archive) == pin, "SDK archive pin")
    (work / "package.json").write_text('{"private":true,"type":"module"}')
    subprocess.run(["npm", "install", "--offline", "--ignore-scripts", "--no-audit", "--no-fund",
                    "--cache", str(work / "cache"), "--prefix", str(work), str(archive)],
                   cwd=work, check=True, stdout=sys.stderr, timeout=120)
    package = work / "node_modules/@noctium/sdk"
    web = work / "web"
    web.mkdir()
    for name in ARCHIVE["WASM"]:
        shutil.copyfile(package / name, work / name)
    subprocess.run([sys.executable, "-B", str(ROOT / "sdk/typescript/test/check-replay-package.py"),
                    str(work), str(archive)], cwd=ROOT, check=True, stdout=sys.stderr, timeout=120)
    return package


def install_node_sdk(work, source, pin, env):
    package = install_sdk(work, source, pin)
    env["NOCTIUM_STAGED_NODE_PACKAGE"] = str(package)
    env["NOCTIUM_REPLAY_ADDON"] = str(package / "node/noctium_node.node")
    return installed_identity(work, env)


def archive_identity(work):
    archive = work / "sdk.tgz"
    return {"archiveSha256": file_digest(archive), "files": ARCHIVE["verify_archive"](work, archive)}


def installed_identity(work, env):
    return archive_identity(work) | {"nativeRuntimeSha256": file_digest(Path(env["NOCTIUM_REPLAY_RUNTIME"]))}


def prepare_browser_site(work, bundles, source, pin):
    """Serve the installed SDK's browser files, the scenario and the public bundles."""
    install_sdk(work, source, pin)
    site, tools, tests = work / "web", ROOT / "sdk/typescript/node_modules/.bin", ROOT / "sdk/web/tests"
    subprocess.run([str(tools / "esbuild"), "node_modules/@noctium/sdk/web/transaction.mjs", "--bundle",
                    "--format=esm", "--platform=browser", "--outfile=web/transaction.mjs"],
                   cwd=work, check=True, stdout=sys.stderr, timeout=120)
    shutil.copyfile(work / "params/bls_midnight_2p9", site / "srs")
    for name in ("maintenance.html", "maintenance-replay.mjs", "browser-localnet.ts"):
        shutil.copyfile(tests / name, site / name)
    subprocess.run([str(tools / "tsc"), "--strict", "--target", "ES2022", "--module", "ES2022",
                    "--moduleResolution", "bundler", "--lib", "ES2022,ESNext.Disposable,WebWorker",
                    str(site / "browser-localnet.ts")], cwd=work, check=True, stdout=sys.stderr, timeout=120)
    for name in PINS:
        shutil.copytree(bundles / name, site / "bundles" / name)
    return site


def prepare_browser_host(work, bundles, source, pin, chrome):
    """Return the paths the Rust parent gives to the browser runner."""
    site = prepare_browser_site(work, bundles, source, pin)
    example = "browser_localnet_provider"
    subprocess.run(["cargo", "+1.100.0", "build", "--locked", "--offline", "--manifest-path", "runtime/Cargo.toml",
                    "--features", "localnet", "--example", example],
                   cwd=ROOT, check=True, stdout=sys.stderr, timeout=1200)
    provider = Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "debug/examples" / example
    return {"site": str(site), "provider": str(provider), "parameters": str(work / "params"),
            "chrome": str(chrome)}


def validate_installed_recovery(report):
    require(type(report) is dict and "installedSdk" in report, "missing installed SDK")
    identity = report["installedSdk"]
    require(type(identity) is dict and set(identity) == {"archiveSha256", "nativeRuntimeSha256", "files"},
            "installed SDK fields")
    for field in ("archiveSha256", "nativeRuntimeSha256"):
        require(is_digest(identity[field]), f"installed SDK digest {field}")
    ARCHIVE["validate_archive_pins"](identity["files"])
    return validate_node_recovery({key: value for key, value in report.items() if key != "installedSdk"})


def validate_submission(report, *, node, installed=False):
    """Require explicit submission provenance on both actions in new runs."""
    require(type(report) is dict and type(report.get("recoveries")) is list, "submission evidence")
    entries = report["recoveries"]
    host = "node" if node else "rust"
    require(len(entries) == 2 and all(type(entry) is dict and entry.get("submissionHost") == host
                                      for entry in entries), "submission host")
    normalized = report | {"recoveries": [
        {key: value for key, value in entry.items() if key != "submissionHost"} for entry in entries
    ]}
    if installed:
        require(node, "installed host")
        return validate_installed_recovery(normalized)
    return validate_node_recovery(normalized) if node else validate_recovery(normalized)


def checkout_identity(env):
    return {"addonSha256": file_digest(Path(env["NOCTIUM_REPLAY_ADDON"])),
            "nativeRuntimeSha256": file_digest(Path(env["NOCTIUM_REPLAY_RUNTIME"]))}


def maintenance_extrinsics(rows):
    """Read the finalized extrinsic of each maintenance change from the chain."""
    extrinsics = []
    for row in rows:
        if row["event"] == "Maintain":
            block = AUDIT["rpc"]("chain_getBlock", ["0x" + row["blockHash"]])["block"]
            extrinsics.append(AUDIT["binary"](block["extrinsics"][row["extrinsicIndex"]]).hex())
    return extrinsics


def check_extrinsic(value, row, ttl):
    """The receipt's hash authenticates these bytes. The WASM checker decodes the whole update."""
    require(type(value) is str and value == value.lower() and len(value) % 2 == 0, "maintenance extrinsic encoding")
    try:
        raw = bytes.fromhex(value)
    except ValueError:
        raise ValueError("staged upgrade: maintenance extrinsic hex") from None
    require(hashlib.blake2b(raw, digest_size=32).hexdigest() == row["extrinsicHash"], "maintenance extrinsic digest")
    # The maintenance and fee intents each carry the TTL as a prefix and four little-endian bytes.
    require(2**30 <= ttl < 2**32 and raw.count(b"\x03" + ttl.to_bytes(4, "little")) == 2, "finalized ttl")


def validate_proposal(report, *, installed=False):
    """Bind each Node proposal to the finalized states before and after its change."""
    if not installed:
        identity = report.get("checkoutSdk") if type(report) is dict else None
        require(type(identity) is dict and set(identity) == {"addonSha256", "nativeRuntimeSha256"}
                and all(map(is_digest, identity.values())), "checkout SDK")
        report = {key: value for key, value in report.items() if key != "checkoutSdk"}
    require(type(report) is dict and type(report.get("recoveries")) is list, "proposal evidence")
    entries = report["recoveries"]
    require(len(entries) == 2 and all(type(entry) is dict and {"proposal", "extrinsicHex"} <= set(entry)
                                      for entry in entries), "missing proposal")
    rows = validate_submission(report | {"recoveries": [
        {key: value for key, value in entry.items() if key not in ("proposal", "extrinsicHex")}
        for entry in entries
    ]}, node=True, installed=installed)
    validate_changes(rows, entries)
    return rows


def validate_changes(rows, entries):
    """Match the replacement and the lock with the states and extrinsics around them."""
    replacement = {"operation": OPERATION, "priorVerifierSha256": VERIFIERS["prior"],
                   "nextVerifierSha256": VERIFIERS["replacement"]}
    stages = (
        ({"kind": "replaceVerifier", "operation": OPERATION}, [replacement], REFUSALS),
        ({"kind": "lock"}, [], REFUSALS + LOCK_REFUSALS),
    )
    proposals = [entry["proposal"] for entry in entries]
    for counter, (entry, proposal, (action, changes, refusals)) in enumerate(
            zip(entries, proposals, stages, strict=True)):
        require(type(proposal) is dict and set(proposal) == PROPOSAL_FIELDS, "proposal fields")
        before, after = rows[2 * counter + 1], rows[2 * counter + 2]
        expected = {
            "profile": PROFILE, "action": action, "counter": counter, "verifierChanges": changes,
            "locksContract": action["kind"] == "lock",
            "currentStateSha256": before["contractStateSha256"],
            "expectedStateSha256": after["contractStateSha256"],
            "approvals": ["funding.native.v1", "approval.sign.v1"], "refusals": refusals,
        }
        for key, value in expected.items():
            require(type(proposal[key]) is type(value) and proposal[key] == value, f"proposal subject {key}")
        ttl, message = proposal["ttl"], proposal["signingBytesHex"]
        require(type(ttl) is str and ttl.isascii() and ttl.isdecimal() and ttl == str(int(ttl)) and int(ttl) > 0,
                "proposal ttl")
        check_extrinsic(entry["extrinsicHex"], after, int(ttl))
        require(type(message) is str and message.startswith(SIGNING_TAG + before["contractAddress"])
                and message == message.lower(), "signing bytes")
        require(hashlib.sha256(bytes.fromhex(message)).hexdigest() == proposal["signingBytesSha256"], "signing digest")
        # An unlocked state ends with its only key, the threshold and the counter.
        require(proposal["authorityKeyHex"] == KEY_TAG + before["contractStateHex"][-68:-4], "proposal authority")
    first, second = proposals
    require(first["authorityKeyHex"] == second["authorityKeyHex"] and first["ttl"] == second["ttl"]
            and first["signingBytesSha256"] != second["signingBytesSha256"], "proposal sequence")


def validate_browser_proposal(report):
    """Require both changes to be proposed, broadcast once and recovered by the installed browser SDK."""
    require(type(report) is dict and set(report) == SCOPE | {"recoveries", "installedSdk"}, "browser evidence")
    identity = report["installedSdk"]
    require(type(identity) is dict and set(identity) == {"archiveSha256", "files"}, "browser SDK fields")
    require(is_digest(identity["archiveSha256"]), "browser SDK archive digest")
    ARCHIVE["validate_archive_pins"](identity["files"])
    rows = validate({key: report[key] for key in SCOPE})
    entries = report["recoveries"]
    require(type(entries) is list and len(entries) == 2, "browser recovery count")
    observations = []
    for entry, row in zip(entries, (rows[2], rows[4]), strict=True):
        expected = {"transactionId": row["transactionId"], "deploymentTransactionId": rows[0]["transactionId"],
                    "submissionHost": "browser", "submissions": 1}
        require(type(entry) is dict and set(entry) == set(expected) | {
            "chrome", "proposal", "extrinsicHex", "accepted", "terminal"}, "browser recovery fields")
        for key, value in expected.items():
            require(type(entry[key]) is type(value) and entry[key] == value, f"browser submission {key}")
        require(type(entry["chrome"]) is str and re.fullmatch(r"[1-9][0-9]*(\.[0-9]+){0,3}", entry["chrome"]),
                "browser version format")
        # The first fresh worker starts from the lost acknowledgement. The second repeats a settled change.
        validate_observation(entry["accepted"], row, "Submitted", 1)
        validate_observation(entry["terminal"], row, "Committed", 0)
        # Rust reads the inclusion from the chain after both workers.
        pair = [entry["accepted"], entry["terminal"], row]
        require(heads_advance(pair), "browser head")
        observations.extend(pair)
    require(heads_advance(observations), "browser replay order")
    require(entries[0]["chrome"] == entries[1]["chrome"], "browser version mismatch")
    validate_changes(rows, entries)
    return rows


def run(bundles, work, *, restart=False, node=False, propose=False, archive=None, archive_pin=None, chrome=None):
    compiler = IDENTITY["bundled_compiler"](ROOT, {name: bundles / name for name in PINS})
    case = RECOVERY_CASE if restart else CASE
    cache = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    COUNTER["FUNDS"]["prepare_parameters"](work, cache=cache)
    output = work / "receipts.json"
    env = dict(os.environ, NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES=str(bundles),
               NOCTIUM_VERIFIER_MAINTENANCE_PINS=json.dumps(PINS), NOCTIUM_STAGED_UPGRADE_REPORT=str(output),
               NOCTIUM_STAGED_UPGRADE_CACHE=str(work / "params"), MIDNIGHT_PP=str(work / "params"),
               CARGO_NET_OFFLINE="true")
    env.pop("NOCTIUM_STAGED_UPGRADE_NODE_REPLAY", None)
    env.pop("NOCTIUM_STAGED_UPGRADE_NODE_PROPOSAL", None)
    env.pop("NOCTIUM_STAGED_NODE_PACKAGE", None)
    env.pop("NOCTIUM_STAGED_UPGRADE_BROWSER", None)
    if chrome is not None:
        require(restart and propose and not node and archive is not None, "a browser proposal needs an SDK archive")
        env["NOCTIUM_STAGED_UPGRADE_BROWSER"] = json.dumps(
            prepare_browser_host(work, bundles, archive, archive_pin, chrome))
        identity = archive_identity(work)
    elif archive is not None:
        require(node and env.get("NOCTIUM_REPLAY_RUNTIME") and Path(env["NOCTIUM_REPLAY_RUNTIME"]).is_absolute()
                and Path(env["NOCTIUM_REPLAY_RUNTIME"]).is_file(), "native runtime")
        identity = install_node_sdk(work, archive, archive_pin, env)
    if node:
        require(restart and all(env.get(name) and Path(env[name]).is_absolute() and Path(env[name]).is_file()
                                for name in ("NOCTIUM_REPLAY_ADDON", "NOCTIUM_REPLAY_RUNTIME")), "native libraries")
        env["NOCTIUM_STAGED_UPGRADE_NODE_REPLAY"] = "1"
    if propose and chrome is None:
        require(node, "a proposal needs the Node host")
        env["NOCTIUM_STAGED_UPGRADE_NODE_PROPOSAL"] = "1"
        checkout = checkout_identity(env)
    subprocess.run([*CARGO, case, "--no-run"], cwd=ROOT, env=env, check=True, timeout=1200)
    with COUNTER["CHAIN"]["disposable_node"]("noctium-upgrade-", separate_relay_bridge=True) as endpoint:
        start = AUDIT["capture_start"](endpoint)
        env["NOCTIUM_STAGED_UPGRADE_NODE"] = endpoint
        if restart:
            journal = work / "journal"
            journal.mkdir(mode=0o700)
            env.update(NOCTIUM_STAGED_UPGRADE_JOURNAL=str(journal), NOCTIUM_STAGED_UPGRADE_START=start["height"])
        result = subprocess.run([*CARGO, case, "--", "--ignored", "--nocapture", "--exact", "--format", "pretty", "--color", "never"],
                                cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, timeout=1200)
        require(result.returncode == 0 and result.stdout.splitlines().count(f"test {case} ... ok") == 1,
                "funded test failed or missing")
        data = json.loads(output.read_bytes(), object_pairs_hook=AUDIT["unique"])
        if restart:
            require(type(data) is dict and set(data) == ({"receipts", "recoveries", "nodeRecoveries"} if node else {"receipts", "recoveries"}), "restart fields")
        else:
            data = {"receipts": data}
        report = {"start": start, "genesis": AUDIT["GENESIS"], "compilerDigest": compiler,
                  "pins": PINS, "releaseCredit": False, **data}
        if propose:
            for entry, extrinsic in zip(report["recoveries"], maintenance_extrinsics(report["receipts"]), strict=True):
                entry["extrinsicHex"] = extrinsic
            rows = validate_browser_proposal(report | {"installedSdk": identity}) if chrome is not None \
                else validate_proposal(report | {"checkoutSdk": checkout})
        else:
            rows = validate_submission(report, node=node) if restart else validate(report)
        if node or chrome is not None:
            tip, _ = AUDIT["finalized_tip"]()
            pairs = report["nodeRecoveries"] if node else report["recoveries"]
            for entry in (pair[phase] for pair in pairs for phase in ("accepted", "terminal")):
                height = int(entry["finalizedHeight"])
                require(height <= tip and AUDIT["rpc"]("chain_getBlockHash", [height]) == "0x" + entry["finalizedHash"],
                        "finalized head")
        COUNTER["check_chain"](rows, start)
    if chrome is not None:
        require(archive_identity(work) == identity, "installed SDK archive changed during replay")
        report["installedSdk"] = identity
        validate_browser_proposal(report)
        return report
    if propose:
        require(checkout_identity(env) == checkout, "native libraries changed during replay")
        if archive is None:
            report["checkoutSdk"] = checkout
    if archive is not None:
        require(installed_identity(work, env) == identity, "installed SDK changed during replay")
        report["installedSdk"] = identity
        if propose:
            validate_proposal(report, installed=True)
        else:
            validate_submission(report, node=True, installed=True)
    return report


def check_record(raw, pin, verify):
    require(hashlib.sha256(raw).hexdigest() == pin, "record pin")
    rows = verify(json.loads(raw, object_pairs_hook=AUDIT["unique"]))
    return {"releaseCredit": False, "liveLedgerRun": False, "recordSha256": pin,
            "heights": [row["height"] for row in rows]}


def main():
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--live", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--live-node-recovery", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--live-node-proposal", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--live-browser-proposal", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--live-recovery", type=Path, metavar="BUNDLE_PARENT")
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--check-node-proposal", action="store_true")
    modes.add_argument("--check-installed-proposal", action="store_true")
    modes.add_argument("--check-installed-recovery", action="store_true")
    modes.add_argument("--check-node-recovery", action="store_true")
    modes.add_argument("--check-recovery", action="store_true")
    modes.add_argument("--check-browser-report", type=Path, metavar="REPORT")
    parser.add_argument("--sdk-archive", type=Path)
    parser.add_argument("--sdk-sha256")
    parser.add_argument("--chrome", type=Path)
    args = parser.parse_args()
    if (args.live_browser_proposal is None) != (args.chrome is None):
        parser.error("--live-browser-proposal and --chrome require each other")
    if args.live_browser_proposal is not None and args.sdk_archive is None:
        parser.error("--live-browser-proposal requires --sdk-archive")
    if args.sdk_archive is not None or args.sdk_sha256 is not None:
        if not ((args.live_node_recovery or args.live_node_proposal or args.live_browser_proposal)
                and args.sdk_archive and args.sdk_sha256):
            parser.error("--sdk-archive and --sdk-sha256 require each other and a live SDK mode")
    if args.check_node_proposal:
        result = check_record(PROPOSAL_RECORD.read_bytes(), PROPOSAL_PIN, validate_proposal)
    elif args.check_installed_proposal:
        result = check_record(INSTALLED_PROPOSAL_RECORD.read_bytes(), INSTALLED_PROPOSAL_PIN,
                              lambda report: validate_proposal(report, installed=True))
    elif args.check_installed_recovery:
        result = check_record(INSTALLED_RECORD.read_bytes(), INSTALLED_PIN,
                              lambda report: validate_submission(report, node=True, installed=True))
    elif args.check_node_recovery:
        result = check_record(NODE_RECORD.read_bytes(), NODE_PIN,
                              lambda report: validate_submission(report, node=True))
    elif args.check_recovery:
        result = check_record(RECOVERY_RECORD.read_bytes(), RECOVERY_PIN,
                              lambda report: validate_submission(report, node=False))
    elif args.check_browser_report is not None:
        raw = args.check_browser_report.read_bytes()
        result = check_record(raw, hashlib.sha256(raw).hexdigest(), validate_browser_proposal)
    elif args.check:
        result = check_record(RECORD.read_bytes(), PIN, validate)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments", prefix="upgrade.") as directory:
            node = args.live_node_proposal or args.live_node_recovery
            propose = args.live_node_proposal or args.live_browser_proposal
            bundles = node or propose or args.live_recovery or args.live
            result = run(bundles.resolve(strict=True), Path(directory), restart=args.live is None,
                         node=node is not None, propose=propose is not None, archive=args.sdk_archive,
                         archive_pin=args.sdk_sha256, chrome=args.chrome and args.chrome.resolve(strict=True))
    print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
