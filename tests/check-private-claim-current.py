#!/usr/bin/env python3
"""Offline consistency checks for one public development audit. No node or private inputs."""
import argparse
import copy
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
LEDGER = HERE.parent / "docs/development/private-claim-ledger-review-2026-12-18.json"
HISTORICAL = HERE / "private-claim-deployment-evidence.json"
CURRENT = HERE / "private-claim-current.json"

# Independent pins from the retained public inputs and controller outputs.
LEDGER_PIN = "099c7b0d32636b918cc5c17fbdbffedcf2687bb03291555d4013c264e419e781"
SPEC_PIN = "73a71d1ba0cb64bd353083f079ba1df3cef2499f878a76475e2fb9bd103aeacc"
HELPER_PIN = "ed816548077a08591dd29c06a91e796ec9ad135d40851f8d9871944c8245f7a8"
DEPLOYMENT_PIN = "8c805761163cb2c5584622f8a6010a7e76d631abf34b6e781f5474542b86b291"
AUDIT_PIN = "fa3605e7be1d2dd2dcb177a3dd4678b35c42ad059c559b81ad00c9eea0559a73"
HEADER = {
    "schemaVersion": 1,
    "recordKind": "private-claim-development-deployment",
    "operation": "PrivateClaim.claim",
    "operationSlot": "ContractOperation.v3",
    "releaseApproved": False,
    "compiledContractVerified": False,
    "specificationSha256": SPEC_PIN,
    "runtimeSourceCommit": "09c8596c686f95c88e0f6c18708659170c7de970",
    "runtimeSourceTree": "f6fa144c9340df7510ff99c37f895020ccecdbe2",
    "helperProvenanceSha256": "6678c1ffd6df2b77eb42f3fcb756d242816fb1757d7886f9cffa219341589794",
    "materialManifestSha256": "46767569d5ddad92c51fcbad43de659e135055d05d3be5f004c9f4014c3642c8",
    "keygenInvocationSha256": "9e5de6b4f80b736db822567e7adbfc6709f71cb7e138577f8b622e30cbd65f2d",
    "deploymentSha256": DEPLOYMENT_PIN,
    "auditSha256": AUDIT_PIN,
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    # Match the controller's public file encoding. Keep booleans distinct from 0 and 1.
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "duplicate JSON field")
    return dict(pairs)


def read(path, pin=None):
    require(path.is_file() and not path.is_symlink(), "expected regular file " + path.name)
    data = path.read_bytes()
    if pin is not None:
        require(digest(data) == pin, "digest mismatch " + path.name)
    value = json.loads(data, object_pairs_hook=unique)
    require(isinstance(value, dict), "expected JSON object " + path.name)
    return value


def check(record, ledger, old):
    payload = dict(record)
    spec, material, audit = (payload.pop(key) for key in ("specification", "material", "audit"))
    require(encode(payload) == encode(HEADER), "unexpected record fields or pins")
    require(digest(encode(spec)) == SPEC_PIN, "public specification")
    source = ledger["artifactAudit"]
    require(spec["authoritySha256"] == source["externalAuthoritySha256"]
            and spec["sourceCommit"] == source["sourceCommit"]
            and spec["sourceTree"] == source["sourceTree"], "source identity")
    expected = {
        "externalAuthoritySha256": spec["authoritySha256"],
        "certificateSha256": ledger["certificateSha256"],
        "nativeSourceRevision": "7a51b3385bbf4bce3604df87a7c70867c9ab43c0",
        "ledgerRevision": "a2b30128ca4b660b73a068e29b56b48ede8c9a74",
        "manifestSha256": "2ee04b05fec96356c88c14837854afce33f54e6205d58b4a83cae1df2b2c3523",
        "callCircuitSha256": ledger["ledgerSha256"]["PrivateClaim.claim.zkir"],
        "planSha256": ledger["ledgerSha256"]["PrivateClaim.claim.impact.json"],
        "proverKeySha256": "6144bc9291c947d7be37f69aa5fcd4bd0ac679c315146ec48bb1b20614a6be7c",
        "verifierKeySha256": "bc1e417d74922fee9a97778a0a00e7f9910e38f356cba94aa2dee0788b3fa536",
        "initialContractStateSha256": "4452a624accc739ff2b4dfcc050a514a1d2a996a7f7d9fca11c5cccea402f06e",
        "ledgerParametersSha256": spec["ledgerParametersSha256"],
        "srsSha256": spec["srsSha256"],
        "independentRustKeyRegenerationMatched": True,
    }
    require(encode(material) == encode(expected), "material identity")
    require(encode(audit["sourceAudit"]) == encode({
        **source,
        "scope": "actual PrivateClaim 27-instruction scalar / 55-instruction call / 21-operation state plan",
        "remainingRequiredBridge": "issue57 key/deployment identity",
    }), "source audit")
    require(audit["status"] == "selected-private-claim-deployment-identity-qualified"
            and audit["guaranteeVersion"] == spec["guaranteeVersion"]
            and audit["sourceAuthoritySha256"] == spec["authoritySha256"]
            and audit["auditorRustHelperSha256"] == HELPER_PIN, "audit identity")
    for key in ("publicOnly", "sourceAndKeyDeploymentJoinChecked", "currentOperationRevisionMatched",
                "nativeKeygenAndImplementationAssumptionsRequired", "trustedNodeFinalityRequired"):
        require(audit[key] is True, key)
    for key in ("consensusLightClient", "businessSpecificationReviewed", "universalCompilerVerified"):
        require(audit[key] is False, key)
    require(audit["assumptions"] == [
        "qualified native key generation and selected Rust/parser/prover implementations",
        "SRS provenance and ceremony relations",
        "host toolchain and durable-store policy for execution",
        "trusted node canonical history and finality, not a consensus light client",
        "public initialization is caller-specified, not an unconditional business specification",
    ], "audit assumptions")
    deploy, call = audit["observations"]
    require(deploy["event"] == "Deploy" and call["event"] == "Call"
            and deploy["height"] < call["height"] <= audit["currentFinalizedHeight"]
            and deploy["transactionId"] != call["transactionId"]
            and deploy["contractStateSha256"] == material["initialContractStateSha256"]
            and call["contractStateSha256"] != deploy["contractStateSha256"], "ordered observations")
    previous = {tx["transactionId"] for tx in old["observedTransactions"]}
    require(old["historicalDisplayOnly"] is True and old["currentSourceQualified"] is False
            and old["sourceCommit"] != spec["sourceCommit"]
            and old["sourceAuthoritySha256"] != spec["authoritySha256"]
            and old["contractAddress"] != audit["address"]
            and previous.isdisjoint({deploy["transactionId"], call["transactionId"]}), "historical substitution")
    # Bind every remaining field, including finalized hashes, indices and the exact public field set.
    require(digest(encode(audit)) == AUDIT_PIN, "public audit digest")


def check_raw(root, record):
    """Read only named public outputs from the local run, without invoking the controller."""
    public, work = root / "public", root / "material"
    spec = read(public / "specification.json", SPEC_PIN)
    helper = read(public / "helper-provenance.json", HEADER["helperProvenanceSha256"])
    runtime = read(public / "helper-source-commit.json")
    require(helper["helperSha256"] == HELPER_PIN and all(runtime[key] == HEADER[key] for key in
            ("runtimeSourceCommit", "runtimeSourceTree", "helperProvenanceSha256")), "helper provenance")
    authority = read(work / "verified-authority.json", spec["authoritySha256"])
    package = read(work / "manifest.json", HEADER["materialManifestSha256"])
    invocation = read(work / "keygen-invocation.json", HEADER["keygenInvocationSha256"])
    deployment = read(root / "execution/deployment.json", DEPLOYMENT_PIN)
    audit = read(root / "audit/audit.json", AUDIT_PIN)
    require(encode(audit) == encode(record["audit"]) and encode(spec) == encode(record["specification"]),
            "retained inputs")
    identity = package["materialIdentity"]
    require(identity["sourceRecord"] == authority["record"] and identity["build"] == authority["build"]
            and identity["certificateSha256"] == authority["certificateSha256"]
            and package["sourceAudit"] == audit["sourceAudit"]
            and package["producerRustHelperSha256"] == HELPER_PIN
            and package["specificationSha256"] == SPEC_PIN
            and package["keygenInvocationSha256"] == HEADER["keygenInvocationSha256"]
            and all(identity[k] == v for k, v in record["material"].items()), "material source binding")
    require(invocation["privateInvocationInputsConsumed"] is False
            and invocation["inputCallSha256"] == invocation["retainedInputCallSha256"] == identity["callCircuitSha256"]
            and invocation["srsSha256"] == spec["srsSha256"]
            and invocation["toolchainManifestSha256"] == spec["nativeToolchainSha256"]
            and invocation["tool"] == read(public / "native-toolchain.json", spec["nativeToolchainSha256"]),
            "key generation inputs")
    native = work / "native-bundle"
    # Only a digest-pinned native manifest supplies paths for public product checks.
    manifest = read(native / "manifest.json", identity["manifestSha256"])
    for entry in manifest["entries"]:
        path = native / entry["path"]
        require(path.is_file() and not path.is_symlink() and digest(path.read_bytes()) == entry["sha256"],
                "native product " + entry["role"])
    for role in ("prover", "verifier"):
        key = role + "KeySha256"
        require(digest((native / "keys" / ("entrypoint." + role)).read_bytes())
                == digest((work / "keygen" / ("claim." + role)).read_bytes())
                == identity[key] == invocation[key], key)
    require(deployment["materialIdentity"] == identity and deployment["address"] == audit["address"]
            and deployment["specificationSha256"] == SPEC_PIN, "deployment binding")
    chain = {k: v for k, v in spec["policy"].items() if k != "maxDust"}
    for name, observation in zip(("deployment", "call"), audit["observations"], strict=True):
        transaction = deployment[name]
        receipt, quote = transaction["receipt"], transaction["fundingQuote"]
        require(quote["height"] == transaction["afterHeight"] < receipt["height"]
                and digest(bytes.fromhex(quote["ledgerParametersHex"])) == quote["ledgerParametersSha256"],
                "funding quote")
        require(receipt["chain"] == chain and receipt["contractAddress"] == audit["address"]
                and all(receipt[k] == v for k, v in observation.items() if k != "contractStateSha256")
                and digest(bytes(receipt["contractState"])) == observation["contractStateSha256"], name)


def controls(record, ledger, old):
    mutations = [
        (("schemaVersion",), True), (("releaseApproved",), True), (("privateConfig",), "excluded"),
        (("specification", "authoritySha256"), old["sourceAuthoritySha256"]),
        (("material", "verifierKeySha256"), record["material"]["proverKeySha256"]),
        (("material", "independentRustKeyRegenerationMatched"), 1),
        (("audit", "observations", 0, "transactionId"), old["observedTransactions"][0]["transactionId"]),
        (("audit", "observations", 1, "blockHash"), "0" * 64),
        (("audit", "address"), old["contractAddress"]), (("audit", "assumptions"), []),
        (("audit", "publicOnly"), 1), (("audit", "status"), "passed"),
        (("audit", "sourceAudit", "compiledContractVerified"), True),
        (("audit", "observations", 1, "witness"), "excluded"),
    ]
    for path, value in mutations:
        changed = copy.deepcopy(record)
        parent = changed
        for component in path[:-1]:
            parent = parent[component]
        parent[path[-1]] = value
        try:
            check(changed, ledger, old)
        except ValueError:
            continue
        raise AssertionError(f"accepted mutation at {path}")
    return len(mutations)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--raw", type=Path, help="optional retained local deployment directory")
    args = parser.parse_args()
    record, ledger, old = read(CURRENT), read(LEDGER, LEDGER_PIN), read(HISTORICAL)
    check(record, ledger, old)
    if args.raw:
        check_raw(args.raw, record)
    count = controls(record, ledger, old)
    print(f"PrivateClaim development evidence matched, {count} mutations rejected, raw checks {bool(args.raw)}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError) as error:
        raise SystemExit(f"PrivateClaim evidence rejected: {error}") from None
