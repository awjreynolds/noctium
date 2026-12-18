"""Stage audited K9 inputs and read the two existing funded SDK test reports."""

from hashlib import file_digest, sha256
import json
from pathlib import Path
import re
import runpy
import shutil


ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / "scripts/proofs"
K9 = runpy.run_path(str(PROOFS / "replay-private-claim-hosts.py"))
K7 = runpy.run_path(str(PROOFS / "check-sdk-scalar-finality.py"))
FUNDING = runpy.run_path(str(PROOFS / "replay-eligibility-escrow-funded.py"))
SWIFT_SELECTOR = "NoctiumTests.WitnessSessionTests/testOriginalPrivateClaimLocalnet"
SWIFT_RECOVERY_SELECTOR = "NoctiumTests.WitnessSessionTests/testOriginalPrivateClaimRecoversLostSubmitReply"
SWIFT_RECOVERY_MARKER = "NOCTIUM_SWIFT_PRIVATE_CLAIM_LOST_SUBMIT "
SWIFT_CASE = "Test Case '-[" + SWIFT_SELECTOR.replace("/", " ") + "]'"
SWIFT_MARKER = "NOCTIUM_SWIFT_PRIVATE_CLAIM "
SWIFT_ENV = "NOCTIUM_SWIFT_PRIVATE_CLAIM_FIXTURE"
ANDROID_SELECTOR = "org.noctium.sdk.tests/.DevelopmentSmoke"
ANDROID_MARKER = "Noctium Android K9 private claim passed"
ANDROID_RECOVERY_MARKER = "Noctium Android K9 private claim recovery passed"
ANDROID_STATE = "NOCTIUM_PUBLIC_STATE "
STATE = {
    "Deploy": (1689, "4452a624accc739ff2b4dfcc050a514a1d2a996a7f7d9fca11c5cccea402f06e"),
    "Call": (1874, "d03deaed2a47e077412acd4db0fb3069e47cd41d05472eebb3c8182f0c938dc3"),
}
# Ordered public operation fields after the two per-proof binding fields.
PUBLIC_SUFFIX = {
    "arity": 75,
    "sha256": "3def0c27b32f5ccf9273048b8a657233d938f1974fbad462063f7f2547e2cd68",
}
MAX_STREAM = 128 * 1024


def require(ok):
    if not ok:
        raise ValueError("K9 development handoff rejected")


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def digest(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value) and value != "0" * 64


def file_pin(path):
    require(path.is_file() and path.resolve(strict=True) == path)
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def reviewed_record():
    audit = K9["AUDIT"]
    return K9["read"](audit["CURRENT"], K9["RECORD"])


def retained_fixture(work, raw):
    """Recheck retained public deployment inputs and stage the pinned synthetic case."""
    require(raw.is_dir() and raw.resolve(strict=True) == raw)
    record = K9["audit"](raw)
    material = record["material"]
    source = raw / "material/native-bundle"
    manifest = K9["read"](source / "manifest.json", material["manifestSha256"])
    fixture = work / "proof-fixture"
    fixture.mkdir(mode=0o700)
    try:
        copy_pinned(source / "manifest.json", fixture / "bundle/manifest.json", material["manifestSha256"])
        for entry in manifest["entries"]:
            name = entry["path"]
            require(not {"", ".", ".."}.intersection(name.split("/")) and "\\" not in name)
            copy_pinned(source / name, fixture / "bundle" / name, entry["sha256"])
        copy_pinned(raw / "params/bls_midnight_2p9", fixture / "srs", material["srsSha256"])
        copy_pinned(raw / "private/synthetic-claim.json", fixture / "synthetic-claim.json", K9["SYNTHETIC"])
        (fixture / "target.json").write_bytes(K9["target_bytes"](material))
        K9["verify_fixture"](fixture, K9["fixture_pins"](fixture, material))
        return fixture
    except (OSError, ValueError):
        shutil.rmtree(fixture)
        raise


def stage(host, work, proof_fixture, funding_cache):
    """Copy a verified proof fixture into a new directory for the chosen SDK."""
    require(host in ("swift", "android"))
    require(work.is_dir() and work.resolve(strict=True) == work)
    for source in (proof_fixture, funding_cache):
        require(source.is_dir() and source.resolve(strict=True) == source)
    spec = reviewed_record()
    require(file_pin(proof_fixture / "bundle/manifest.json") == spec["material"]["manifestSha256"])
    proof_pins = K9["fixture_pins"](proof_fixture, spec["material"])
    K9["verify_fixture"](proof_fixture, proof_pins)
    funding_pins = {"bls_midnight_2p13": FUNDING["SRS"][13], **FUNDING["DUST"]}
    for name, expected in funding_pins.items():
        require(file_pin(funding_cache / name) == expected)

    output = work / "funded-fixture"
    output.mkdir(mode=0o700)
    try:
        config = output / "localnet" if host == "android" else output
        params = config / "params"
        for name, expected in proof_pins.items():
            if name != "target.json":
                if host == "swift" and name == "synthetic-claim.json":
                    copy_pinned(proof_fixture / name, output / "runtime-config.json", expected)
                else:
                    copy_pinned(proof_fixture / name, output / name, expected)
        for name, expected in funding_pins.items():
            copy_pinned(funding_cache / name, params / name, expected)

        target = json.loads(K9["target_bytes"](spec["material"]))
        target["ttl"] = 1  # Both funded SDK selectors replace TTL with node time.
        if host == "swift":
            target.update(bundleDirectory=str(output / "bundle"), proofServiceCapability="host.prover",
                          maxResponseBytes=1_048_576)
        (output / ("proof.json" if host == "swift" else "target.json")).write_bytes(encode(target))
        policy = dict(spec["specification"]["policy"])
        policy["maxDust"] = str(policy["maxDust"])
        require(policy["genesis"] == K7["GENESIS"] and policy["profile"] == K9["PROFILE"])
        client = dict(abiVersion=1, policy=policy,
                      capabilities=dict(chain="localnet", funding="development", signing="approval", journal="store"))
        settings = dict(client, endpoint=K7["ENDPOINT"], timeoutMillis=30000, maxResponseBytes=67108864,
                        maxReplayBlocks="100000", publicDevelopmentGenesis=True,
                        parameterSource=K7["ENDPOINT"], dustSrsSha256=funding_pins["bls_midnight_2p13"])
        if host == "swift":
            settings["parameterCache"] = str(params)
        # Both SDK selectors supply their own journal path. Android also supplies its device cache path.
        (config / "client.json").write_bytes(encode(client))
        (config / "localnet.json").write_bytes(encode(settings))
        return output
    except (OSError, ValueError):
        shutil.rmtree(output)
        raise


def copy_pinned(source, destination, expected):
    require(file_pin(source) == expected)
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    require(file_pin(destination) == expected)


def project(report, start):
    """Validate the full SDK receipts before projecting the public audit fields."""
    require(type(report) is dict and report.keys() == {"deployment", "call"})
    pair = {}
    for name, event in (("deployment", "Deploy"), ("call", "Call")):
        row = report[name]
        require(type(row) is dict and row.keys() == K7["FIELDS"] | {"intentId", "contractStateBytes"})
        size, state = STATE[event]
        require(row["event"] == event and row["contractStateSha256"] == state
                and type(row["contractStateBytes"]) is int and row["contractStateBytes"] == size)
        require(all(digest(row[field]) for field in K7["DIGESTS"] | {"intentId"}))
        index = row["extrinsicIndex"]
        require(type(index) is int and 0 <= index < 2**32)
        height, finalized = map(K7["number"], (row["height"], row["finalizedHeight"]))
        require(height <= finalized and (height == finalized) == (row["blockHash"] == row["finalizedHash"]))
        pair[name] = {field: row[field] for field in K7["FIELDS"] | {"intentId", "contractStateBytes"}}
    deploy, call = pair["deployment"], pair["call"]
    require(deploy["contractAddress"] == call["contractAddress"]
            and K7["number"](deploy["finalizedHeight"]) < K7["number"](call["height"]))
    require(all(deploy[field] != call[field] for field in ("intentId", "transactionId", "extrinsicHash")))
    require({deploy["blockHash"], deploy["finalizedHash"]}.isdisjoint({call["blockHash"], call["finalizedHash"]}))
    K7["after_start"](pair, start)
    return pair


CALL_RECOVERY = {
    "boundary": "lostSubmitAcknowledgement",
    "callSubmitDispatches": 1,
    "recoveredSameTransaction": True,
    "seedless": True,
}


def project_result(record, start, drop_call_submit):
    require(type(drop_call_submit) is bool and type(record) is dict)
    if drop_call_submit:
        recovery = record.pop("recovery", None)
        require(encode(recovery) == encode(CALL_RECOVERY))
        return project(record, start), recovery
    return project(record, start)


def receipts(host, stdout, result_code, start, *, swift_fixture=None, drop_call_submit=False):
    """Read successful SDK output and return only the validated public receipt pair."""
    require(type(result_code) is int and result_code == 0 and isinstance(stdout, bytes) and len(stdout) <= MAX_STREAM)
    lines = [line for line in stdout.decode().splitlines() if line]
    if host == "swift":
        require(swift_fixture is not None and swift_fixture.resolve(strict=True) == swift_fixture)
        # XCTest progress and buffered Swift stdout may flush in different orders.
        cases = [line for line in lines if line.startswith("Test Case ")]
        selector = SWIFT_RECOVERY_SELECTOR if drop_call_submit else SWIFT_SELECTOR
        case = "Test Case '-[" + selector.replace("/", " ") + "]'"
        marker = SWIFT_RECOVERY_MARKER if drop_call_submit else SWIFT_MARKER
        markers = [line for line in lines if line.startswith((SWIFT_MARKER, SWIFT_RECOVERY_MARKER))]
        require(len(cases) == 2 and cases[0] == case + " started."
                and cases[1].startswith(case + " passed ") and len(markers) == 1 and markers[0].startswith(marker))
        record = json.loads(markers[0][len(marker):], object_pairs_hook=K7["unique"])
        require(type(record) is dict and "stateFile" in record)
        name = record.pop("stateFile")
        require(type(name) is str and re.fullmatch(r"swift-claim-[a-f0-9]{16}\.state", name))
        size, expected = STATE["Call"]
        path = swift_fixture / name
        require(path.is_file() and path.stat().st_size == size and file_pin(path) == expected)
    else:
        require(host == "android" and swift_fixture is None)
        require(len(lines) == 5 and lines[:2] == [
            "INSTRUMENTATION_RESULT: stream=Noctium Android witness passed",
            ANDROID_RECOVERY_MARKER if drop_call_submit else ANDROID_MARKER,
        ] and lines[-1] == "INSTRUMENTATION_CODE: -1" and lines[3].startswith(ANDROID_STATE))
        size, expected = STATE["Call"]
        hex_state = lines[3][len(ANDROID_STATE):]
        require(len(hex_state) == 2 * size and re.fullmatch("[0-9a-f]+", hex_state)
                and sha256(bytes.fromhex(hex_state)).hexdigest() == expected)
        record = json.loads(lines[2], object_pairs_hook=K7["unique"])
    return project_result(record, start, drop_call_submit)
