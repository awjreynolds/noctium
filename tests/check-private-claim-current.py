#!/usr/bin/env python3
"""Offline consistency checks for one public development audit. No node or private inputs."""
import argparse
import copy
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
LEDGER = HERE.parent / "docs/development/private-claim-ledger-review-2026-12-18.json"
CURRENT = HERE / "private-claim-current.json"

# Independent pins from the retained public inputs and controller outputs.
LEDGER_PIN = "b58c2af9cf4bdd98d340fafbbb4b1e4afc4eb84393f2580335b6a399c348b3bc"
SPEC_PIN = "309bd711037b5c801cf9bf9de4d188df7dea23416bb1d147619119e02b8fbba6"
HELPER_PIN = "02050bebaec76aa8844fcdc179fda0b098d8e02853fed51f593c68a0a39f375a"
DEPLOYMENT_PIN = "5dfc48dfd406851f0992239ef18eb08c77e2ac791e070c9a552ebaaf00826400"
AUDIT_PIN = "29becb92c1c1cd1c3f66b103d0db1021c59808662b377988a14aacc50fb42694"
HEADER = {
    "schemaVersion": 1,
    "recordKind": "private-claim-development-deployment",
    "operation": "PrivateClaim.claim",
    "operationSlot": "ContractOperation.v4",
    "releaseApproved": False,
    "compiledContractVerified": False,
    "specificationSha256": SPEC_PIN,
    "runtimeSourceCommit": "f333a23a9815bcf3ab2423a54e0f26038d722f35",
    "runtimeSourceTree": "3b9bd3164a6e6008718d8c8ec5a82f877abaef03",
    "helperProvenanceSha256": "133ded306960c85ceb1727f190a0581f69a448fcf37b665b7fcc49e291d15adf",
    "materialManifestSha256": "827fc0b7a89a11c0c6a579ce57e26a66430891d6a2a6908595d9bb759a21d9e1",
    "keygenInvocationSha256": "a223dce93f33e232c3c65d439393da4d25cec8b30be5492a7afecd38b29e828c",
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


def check(record, ledger):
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
        "nativeSourceRevision": "57039d9cb4648424f563197b07be89dd198df704",
        "ledgerRevision": "e95ea686c5c586be7607af360b24f8e296cf6114",
        "manifestSha256": "7096ae13c13bb3a98a49edc7c458b21ec86283a691321dd4a32c6f8d513327f5",
        "callCircuitSha256": ledger["ledgerSha256"]["PrivateClaim.claim.zkir"],
        "planSha256": ledger["ledgerSha256"]["PrivateClaim.claim.impact.json"],
        "proverKeySha256": "2c0be1e27595ac05cfa9be161926d01196adfe259a7a645a198253bdbeda8438",
        "verifierKeySha256": "4533a65273ee1513eab8c85fcfb2e027695fa89627589cfcf7704535a4cd6e84",
        "initialContractStateSha256": "0f206d51701b46958af098d2d026cdc4358d09c67ade02da1b1787c30fdb0edb",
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
    require(audit["deploymentRecordSha256"] == DEPLOYMENT_PIN, "deployment record digest")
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


def controls(record, ledger):
    mutations = [
        (("audit", "deploymentRecordSha256"), "0" * 64),
        (("operationSlot",), "ContractOperation.v3"),
        (("schemaVersion",), True), (("releaseApproved",), True), (("privateConfig",), "excluded"),
        (("specification", "authoritySha256"), ledger["certificateSha256"]),
        (("material", "verifierKeySha256"), record["material"]["proverKeySha256"]),
        (("material", "independentRustKeyRegenerationMatched"), 1),
        (("audit", "observations", 0, "transactionId"), record["audit"]["observations"][1]["transactionId"]),
        (("audit", "observations", 1, "blockHash"), "0" * 64),
        (("audit", "address"), "0" * 64), (("audit", "assumptions"), []),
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
            check(changed, ledger)
        except ValueError:
            continue
        raise AssertionError(f"accepted mutation at {path}")
    return len(mutations)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--raw", type=Path, help="optional retained local deployment directory")
    args = parser.parse_args()
    record, ledger = read(CURRENT), read(LEDGER, LEDGER_PIN)
    check(record, ledger)
    if args.raw:
        check_raw(args.raw, record)
    count = controls(record, ledger)
    print(f"PrivateClaim development evidence matched, {count} mutations rejected, raw checks {bool(args.raw)}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError) as error:
        raise SystemExit(f"PrivateClaim evidence rejected: {error}") from None
