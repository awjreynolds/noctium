"""Join retained ScalarWitness K7 deployment evidence offline."""
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FINALITY = runpy.run_path(str(HERE / "check-sdk-scalar-finality.py"))

OPERATION = "TypedWitness.ScalarWitness.claim"
DECLARATION = "TypedWitness.ScalarWitness"
PROFILE = "midnight-ledger-9-zkir-3.2.1"
REGISTRY = "64472b8eb1e7057c31c8f7712746ce6c48f6ee9f80c0057737160e8b0414b6ac"
TARGET = f"profiles/{PROFILE}-target.json"
SOURCE = "tests/WitnessSource.lean"
EDITION = "docs/development/sdk-scalar-edition-call-host.json"
REBUILD_EDITION = "docs/development/sdk-scalar-edition-v1.json"
REBUILD = "docs/development/sdk-module-rebuild-2026-12-18.json"
HOSTS = "docs/development/sdk-scalar-recovery-2026-12-17.json"
AUDIT = "docs/development/native-k7-audit-2026-12-18.json"
RUST = "docs/development/rust-typed-witness-localnet-receipt.json"
KEY_TEST = "runtime/tests/sdk_scalar_key.rs"
LOCK = "runtime/Cargo.lock"
VERIFIER = "68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482"
BUNDLE_MANIFEST = "700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc"
STATES = {role: f"tests/witness62-public/states/321-{role}.bin" for role in ("deploy", "call")}
PINS = {
    TARGET: "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093",
    SOURCE: "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8",
    EDITION: "b41bcb5b6e06bdc71b474ed97f87a35defc72e7d38cb4c65bd2f1ed77fdc650c",
    REBUILD_EDITION: "9a23a916626263cc6a7f0921bd38973571ecc6be3544560c6b67fca3cb5b1438",
    REBUILD: "8c26f4fd3e7a2c2bfd99cfe11b6b28bf001c383d4dae0c894492b764c96e22ff",
    HOSTS: "be3132a2257176d84efafe8ca923814a1c74268f0e87ecdaac1f020b9c29f9ef",
    AUDIT: "82543efd477ff67da8665c41b74cf47c0962deb7d8324edc49e601f296d67e97",
    RUST: "e670e0a27acf373dce769c5a5473be761c0aa61cc755d198d22d59aedd2c7ee5",
    KEY_TEST: "b53fe9425508764eeeb7c020d1cb83a184aae55b3da30732fb2b24a778240213",
    LOCK: "4bc3c5b2ecef7ff69d5d600a310601ef19ca257bc077d1b5aa1bde9b75a2cd90",
    "runtime/examples/sdk_scalar_receipt_audit.rs":
        "256f7d74a29fec318766778031d45d19370d7e63f6e79a0a72ab9c8f0e0377ff",
    "scripts/proofs/replay-native-k7-audit.py":
        "8258dc5dcd45fb9af31ee641075bb946b5b15a6de8ad0e760611387aeaf931ab",
    "scripts/proofs/check-sdk-scalar-finality.py":
        "f0ae5b12dda2c9a96569e6803d518aebf460886ee077fba7e3c73f0d27d66839",
    STATES["deploy"]: FINALITY["STATES"]["Deploy"],
    STATES["call"]: FINALITY["STATES"]["Call"],
}


def require(condition, context):
    if not condition:
        raise ValueError(f"invalid ScalarWitness deployment identity: {context}")


def read_inputs(root):
    inputs = {}
    for name, pin in PINS.items():
        path = root / name
        require(path.is_file() and not path.is_symlink(), f"missing regular file {name}")
        with path.open("rb") as stream:
            raw = stream.read(2**20 + 1)
        require(len(raw) <= 2**20 and hashlib.sha256(raw).hexdigest() == pin, f"changed {name}")
        inputs[name] = raw
    return inputs


def bind_artifacts(row, target, registry_sha256, editions, rebuild):
    require(registry_sha256 == REGISTRY == rebuild["registrySha256"]
            and target.get("name") == PROFILE and target.get("sha256") == PINS[TARGET]
            and all(target == edition["target"] and edition["registrySha256"] == REGISTRY for edition in editions),
            "crossed target or registry")
    require(rebuild["editionSha256"] == PINS[REBUILD_EDITION], "crossed cold rebuild edition")
    identity = {key: row.get(key) for key in ("operation", "index", "kind", "declaration", "circuit", "source",
                                             "sourceSha256", "binding", "plan", "zkir")}
    require(identity == {"operation": OPERATION, "index": 0, "kind": "entrypoint", "declaration": DECLARATION,
                         "circuit": "TypedWitness.scalarRelation", "source": SOURCE, "sourceSha256": PINS[SOURCE],
                         "binding": f"bindings/typescript/{OPERATION}.ts", "plan": f"{OPERATION}.impact.json",
                         "zkir": f"{OPERATION}.zkir"} and type(row["index"]) is int
            and rebuild["operation"] == OPERATION and rebuild["releaseApproved"] is False
            and all(edition["operation"] == OPERATION and edition["circuit"] == row["circuit"]
                    and type(edition["entrypointIndex"]) is int and edition["entrypointIndex"] == row["index"]
                    and edition["sourceSha256"][SOURCE] == row["sourceSha256"] and edition["releaseApproved"] is False
                    for edition in editions), "crossed scalar subject")
    artifacts = row["artifactSha256"]
    require(all(artifacts == edition["artifacts"]["sha256"] for edition in editions)
            and all(rebuild["emissionSha256"].get(f"WitnessSource/{name}") == pin for name, pin in artifacts.items()),
            "crossed scalar artifacts")
    return artifacts


def bind_native(row, artifacts, hosts, audit, rust):
    common = {"profile": PROFILE, "genesis": FINALITY["GENESIS"], "entrypoint": OPERATION, "k": 7,
              "manifestSha256": BUNDLE_MANIFEST, "parametersSha256": FINALITY["SRS"],
              "circuitSha256": artifacts[row["zkir"]], "impactSha256": artifacts[row["plan"]],
              "witnessControlSha256": artifacts[OPERATION + ".witness.control.json"]}
    require(audit["preflightOnly"] is False
            and all(type(record.get(key)) is type(value) and record[key] == value
                    for record in (audit, rust) for key, value in common.items()),
            "crossed K7 audit or Rust receipt")
    metadata = artifacts["noctium.json"]
    bridge = {"operation": OPERATION, "declaration": DECLARATION, "entrypointIndex": 0,
              "registrySha256": REGISTRY, "sourceSha256": PINS[SOURCE], "targetSha256": PINS[TARGET],
              "metadataSha256": metadata, "manifestSha256": BUNDLE_MANIFEST, "planSha256": artifacts[row["plan"]],
              "bindingSha256": artifacts[row["binding"]]}
    require(metadata != BUNDLE_MANIFEST and len(hosts) == 2
            and all(record["manifestSha256"] == BUNDLE_MANIFEST and record["profile"] == PROFILE
                    and all(type(record["operationProfile"].get(key)) is type(value)
                            and record["operationProfile"][key] == value for key, value in bridge.items())
                    for record in hosts), "crossed bundle manifest and compiler metadata")
    require(set(audit["receipts"]) == set(audit["starts"]) == {"rust", "cpp"}, "unexpected audited host coverage")
    pairs = {host: FINALITY["validate"](pair) for host, pair in audit["receipts"].items()}
    for host, pair in pairs.items():
        FINALITY["after_start"](pair, audit["starts"][host])
    historical = {role: {field: rust[name][field] for field in FINALITY["FIELDS"]}
                  for role, name in (("deployment", "deployment"), ("call", "receipt"))}
    pairs_with_history = [*pairs.values(), FINALITY["validate"](historical)]
    for field in ("transactionId", "extrinsicHash"):
        require(len({receipt[field] for pair in pairs_with_history for receipt in pair.values()}) == 6,
                f"reused native receipt {field}")
    require(len({pair["deployment"]["contractAddress"] for pair in pairs_with_history}) == 3,
            "reused native contract address")
    return pairs


def check(index, target, registry_sha256, *, root=ROOT):
    """Return reviewed development identity evidence for the exact indexed scalar claim."""
    inputs = read_inputs(root)
    edition, rebuild_edition, rebuild, hosts, audit, rust = (
        json.loads(inputs[path], object_pairs_hook=FINALITY["unique"])
        for path in (EDITION, REBUILD_EDITION, REBUILD, HOSTS, AUDIT, RUST)
    )
    row = index[OPERATION]
    artifacts = bind_artifacts(row, target, registry_sha256, (edition, rebuild_edition), rebuild)
    states = {role: hashlib.sha256(inputs[name]).hexdigest() for role, name in STATES.items()}
    require(all(len(inputs[name]) == 1482 for name in STATES.values())
            and rebuild["keyRegeneration"] == {
                "test": "emitted_scalar_key_matches_both_retained_states", "statesReconstructed": 2,
                "stateSha256": states, "parametersSha256": FINALITY["SRS"], "verifierKeySha256": VERIFIER,
                "testSourceSha256": PINS[KEY_TEST], "cargoLockSha256": PINS[LOCK],
            }, "crossed K7 verifier or retained states")
    receipts = bind_native(row, artifacts, hosts, audit, rust)
    for pair in receipts.values():
        require(pair["deployment"]["contractStateSha256"] == states["deploy"]
                and pair["call"]["contractStateSha256"] == states["call"], "crossed receipt state bytes")

    return {
        "scope": "retained-scalar-k7-development-finality",
        "operation": OPERATION, "entrypointIndex": row["index"], "releaseCredit": False,
        "reportSha256": PINS[AUDIT], "evidenceSha256": dict(PINS),
        "registrySha256": REGISTRY, "targetProfile": {key: target[key] for key in ("name", "sha256")},
        "compilerManifestSha256": artifacts["noctium.json"], "bundleManifestSha256": BUNDLE_MANIFEST,
        "artifactSha256": dict(artifacts), "verifierKeySha256": VERIFIER, "parametersSha256": FINALITY["SRS"],
        "k": 7, "stateSha256": states, "genesis": FINALITY["GENESIS"], "receipts": receipts,
        "limits": [
            "Retained audit of disposable Ledger 9 nodes. Current canonical blocks and transaction bodies require an online audit.",
            "Bundle identity comes from retained replay records. The original bundle files are outside this check.",
            "Key regeneration comes from the pinned cold rebuild report.",
        ],
    }
