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
    "Deploy": (1693, "0f206d51701b46958af098d2d026cdc4358d09c67ade02da1b1787c30fdb0edb"),
    "Call": (1878, "843a8cbaa90dfd3a5846586091e068e8b2c293622b6eb693a360c9691a2950a3"),
}
# Ordered public operation fields after the two per-proof binding fields.
PUBLIC_SUFFIX = {
    "arity": 75,
    "sha256": "0af16c3eae73e872694156ac19ba675f6b2597eb2ff884f30f7ef609719d0958",
}
MAX_STREAM = 128 * 1024


class HandoffError(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(f"K9 development handoff rejected: {reason}")


def require(ok, reason):
    if not ok:
        raise HandoffError(reason)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def digest(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value) and value != "0" * 64


def file_pin(path):
    require(path.is_file() and path.resolve(strict=True) == path, "regular file path")
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def reviewed_record():
    audit = K9["AUDIT"]
    return K9["read"](audit["CURRENT"], K9["RECORD"])


def retained_fixture(work, raw):
    """Recheck retained public deployment inputs and stage the pinned synthetic case."""
    require(raw.is_dir() and raw.resolve(strict=True) == raw, "retained directory")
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
            require(not {"", ".", ".."}.intersection(name.split("/")), "fixture components")
            require("\\" not in name, "fixture separator")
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
    require(host in ("swift", "android"), "mobile host")
    require(work.is_dir() and work.resolve(strict=True) == work, "work directory")
    for source in (proof_fixture, funding_cache):
        require(source.is_dir() and source.resolve(strict=True) == source, "source directory")
    spec = reviewed_record()
    require(file_pin(proof_fixture / "bundle/manifest.json") == spec["material"]["manifestSha256"], "manifest digest")
    proof_pins = K9["fixture_pins"](proof_fixture, spec["material"])
    K9["verify_fixture"](proof_fixture, proof_pins)
    funding_pins = {"bls_midnight_2p12": FUNDING["SRS"][12], **FUNDING["DUST"]}
    for name, expected in funding_pins.items():
        require(file_pin(funding_cache / name) == expected, "funding digest")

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
        require(policy["genesis"] == K7["GENESIS"], "mobile genesis")
        require(policy["profile"] == K9["PROFILE"], "mobile profile")
        client = dict(abiVersion=1, policy=policy,
                      capabilities=dict(chain="localnet", funding="development", signing="approval", journal="store"))
        settings = dict(client, endpoint=K7["ENDPOINT"], timeoutMillis=30000, maxResponseBytes=67108864,
                        maxReplayBlocks="100000", publicDevelopmentGenesis=True,
                        parameterSource=K7["ENDPOINT"], dustSrsSha256=funding_pins["bls_midnight_2p12"])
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
    require(file_pin(source) == expected, "source digest")
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    require(file_pin(destination) == expected, "copy digest")


def project(report, start):
    """Validate the full SDK receipts before projecting the public audit fields."""
    require(type(report) is dict and report.keys() == {"deployment", "call"}, "receipt pair fields")
    pair = {}
    for name, event in (("deployment", "Deploy"), ("call", "Call")):
        row = report[name]
        require(type(row) is dict and row.keys() == K7["FIELDS"] | {"intentId", "contractStateBytes"}, "receipt fields")
        size, state = STATE[event]
        require(row["event"] == event, "receipt event")
        require(row["contractStateSha256"] == state, "state digest")
        require(type(row["contractStateBytes"]) is int and row["contractStateBytes"] == size, "state size")
        require(all(digest(row[field]) for field in K7["DIGESTS"] | {"intentId"}), "receipt digest encoding")
        index = row["extrinsicIndex"]
        require(type(index) is int and 0 <= index < 2**32, "extrinsic index")
        height, finalized = map(K7["number"], (row["height"], row["finalizedHeight"]))
        require(height <= finalized, "finalized block order")
        require((height == finalized) == (row["blockHash"] == row["finalizedHash"]), "finalized block hash")
        pair[name] = {field: row[field] for field in K7["FIELDS"] | {"intentId", "contractStateBytes"}}
    deploy, call = pair["deployment"], pair["call"]
    require(deploy["contractAddress"] == call["contractAddress"], "contract address")
    require(K7["number"](deploy["finalizedHeight"]) < K7["number"](call["height"]), "call order")
    for field in ("intentId", "transactionId", "extrinsicHash"):
        require(deploy[field] != call[field], f"reused {field}")
    require({deploy["blockHash"], deploy["finalizedHash"]}.isdisjoint({call["blockHash"], call["finalizedHash"]}), "reused block")
    K7["after_start"](pair, start)
    return pair


CALL_RECOVERY = {
    "boundary": "lostSubmitAcknowledgement",
    "callSubmitDispatches": 1,
    "recoveredSameTransaction": True,
    "seedless": True,
}


def project_result(record, start, drop_call_submit):
    require(type(drop_call_submit) is bool, "recovery flag")
    require(type(record) is dict, "result object")
    if drop_call_submit:
        recovery = record.pop("recovery", None)
        require(encode(recovery) == encode(CALL_RECOVERY), "recovery payload")
        return project(record, start), recovery
    return project(record, start)


def receipts(host, stdout, result_code, start, *, swift_fixture=None, drop_call_submit=False):
    """Read successful SDK output and return only the validated public receipt pair."""
    require(type(result_code) is int and result_code == 0, "test exit code")
    require(isinstance(stdout, bytes) and len(stdout) <= MAX_STREAM, "test stream")
    lines = [line for line in stdout.decode().splitlines() if line]
    if host == "swift":
        require(swift_fixture is not None, "Swift fixture presence")
        require(swift_fixture.resolve(strict=True) == swift_fixture, "Swift fixture path")
        # XCTest progress and buffered Swift stdout may flush in different orders.
        cases = [line for line in lines if line.startswith("Test Case ")]
        selector = SWIFT_RECOVERY_SELECTOR if drop_call_submit else SWIFT_SELECTOR
        case = "Test Case '-[" + selector.replace("/", " ") + "]'"
        marker = SWIFT_RECOVERY_MARKER if drop_call_submit else SWIFT_MARKER
        markers = [line for line in lines if line.startswith((SWIFT_MARKER, SWIFT_RECOVERY_MARKER))]
        require(len(cases) == 2, "Swift case count")
        require(cases[0] == case + " started.", "Swift case start")
        require(cases[1].startswith(case + " passed "), "Swift case result")
        require(len(markers) == 1, "Swift marker count")
        require(markers[0].startswith(marker), "Swift marker")
        record = json.loads(markers[0][len(marker):], object_pairs_hook=K7["unique"])
        require(type(record) is dict, "Swift result object")
        require("stateFile" in record, "Swift state field")
        name = record.pop("stateFile")
        require(type(name) is str and re.fullmatch(r"swift-claim-[a-f0-9]{16}\.state", name), "Swift state filename")
        size, expected = STATE["Call"]
        path = swift_fixture / name
        require(path.is_file(), "Swift state file")
        require(path.stat().st_size == size, "Swift state size")
        require(file_pin(path) == expected, "Swift state digest")
    else:
        require(host == "android", "Android host")
        require(swift_fixture is None, "unexpected Swift fixture")
        require(len(lines) == 5, "Android line count")
        require(lines[0] == "INSTRUMENTATION_RESULT: stream=Noctium Android witness passed", "Android result")
        require(lines[1] == (ANDROID_RECOVERY_MARKER if drop_call_submit else ANDROID_MARKER), "Android marker")
        require(lines[-1] == "INSTRUMENTATION_CODE: -1", "Android instrumentation code")
        require(lines[3].startswith(ANDROID_STATE), "Android state marker")
        size, expected = STATE["Call"]
        hex_state = lines[3][len(ANDROID_STATE):]
        require(len(hex_state) == 2 * size, "Android state size")
        require(re.fullmatch("[0-9a-f]+", hex_state), "Android state encoding")
        require(sha256(bytes.fromhex(hex_state)).hexdigest() == expected, "Android state digest")
        record = json.loads(lines[2], object_pairs_hook=K7["unique"])
    return project_result(record, start, drop_call_submit)
