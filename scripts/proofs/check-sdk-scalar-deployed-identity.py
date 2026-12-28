"""Join the ScalarWitness bundle and verifier key to its compiled operation offline.

The build needs no run. A deployment counts only when the review signs its runs.
"""
import hashlib
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TESTS = ROOT / "sdk/typescript/test"
sys.path.insert(0, str(TESTS))
try:
    import scalar_review
finally:
    sys.path.remove(str(TESTS))

FINALITY = runpy.run_path(str(HERE / "check-sdk-scalar-finality.py"))
NATIVE = runpy.run_path(str(HERE / "check-native-k7-audit.py"))

OPERATION = "TypedWitness.ScalarWitness.claim"
DECLARATION = "TypedWitness.ScalarWitness"
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
TARGET = f"profiles/{PROFILE}-target.json"
SOURCE = "contracts/WitnessSource.lean"
BUNDLE = "docs/development/sdk-scalar-bundle-manifest.json"
REBUILD = "docs/development/sdk-module-rebuild-current.json"
KEY_TEST = "runtime/tests/sdk_scalar_key.rs"
LOCK = "runtime/Cargo.lock"
STATES = FINALITY["STATE_FILES"]
PINS = {
    TARGET: "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
    SOURCE: "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad",
    **runpy.run_path(str(ROOT / "scripts/record_pins.py"))["load"]("sdk-rebuild", (REBUILD, BUNDLE)),
    KEY_TEST: "aacdd985f8b02893082bfb175552c947350c176d91b588f2939b9c41e3bbd050",
    LOCK: "b3052a79c696cc19fde84e5ca72b2ef7b50eddbeddcb77e77b250178c013a279",
    "runtime/examples/sdk_scalar_receipt_audit.rs":
        "28184a50e3843e98f5b72c3189756aefdefe38179cf7d1c6a688209822fe423e",
    "scripts/proofs/replay-native-k7-audit.py":
        "e612a4df2317e553f8c77904f5359f1bd5c7b05696e1ce455b70b8679eccf5fa",
    "scripts/proofs/check-sdk-scalar-finality.py":
        "e2acdba4a47a75e92fa18d2a4bbbf3c3522ce5407d1536347bd824bfeeb2eaac",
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


def bind_target(target, registry_sha256, pinned, rebuild):
    expected = {**{key: pinned[key] for key in ("name", "ledger", "zkir")}, "sha256": PINS[TARGET]}
    require(pinned["name"] == PROFILE and registry_sha256 == rebuild["registrySha256"]
            and all(target.get(key) == value for key, value in expected.items()),
            "crossed target or registry")


def bind_artifacts(row, rebuild):
    identity = {key: row.get(key) for key in ("operation", "index", "kind", "declaration", "circuit", "source",
                                             "sourceSha256", "binding", "plan", "zkir")}
    require(identity == {"operation": OPERATION, "index": 0, "kind": "entrypoint", "declaration": DECLARATION,
                         "circuit": "TypedWitness.scalarRelation", "source": SOURCE, "sourceSha256": PINS[SOURCE],
                         "binding": f"bindings/typescript/{OPERATION}.ts", "plan": f"{OPERATION}.impact.json",
                         "zkir": f"{OPERATION}.zkir"} and type(row["index"]) is int
            and rebuild["operation"] == OPERATION and rebuild["releaseApproved"] is False, "crossed scalar subject")
    artifacts = row["artifactSha256"]
    require(set(artifacts) == {"noctium.json", row["binding"], row["plan"], row["zkir"],
                               OPERATION + ".witness.json", OPERATION + ".witness.control.json"}
            and all(rebuild["emissionSha256"].get(f"WitnessSource/{name}") == pin for name, pin in artifacts.items()),
            "crossed scalar artifacts")
    return artifacts


def bind_bundle(row, artifacts, bundle):
    """Return the verifier key of the deployed bundle after joining it to the compiled operation."""
    entries = {entry["role"]: entry for entry in bundle["entries"]}
    expected = {"source": (SOURCE, PINS[SOURCE]), "profile": ("target.json", PINS[TARGET]),
                "circuit": (row["zkir"], artifacts[row["zkir"]]), "plan": (row["plan"], artifacts[row["plan"]])}
    for role, suffix in (("witnessBinding", ".witness.json"), ("witnessControl", ".witness.control.json")):
        expected[role] = (OPERATION + suffix, artifacts[OPERATION + suffix])
    require(len(entries) == len(bundle["entries"]) and bundle["profile"] == PROFILE
            and entries.keys() >= {*expected, "verifierKey"}
            and all((entries[role]["name"], entries[role]["sha256"]) == pair for role, pair in expected.items()),
            "crossed bundle and compiled operation")
    return entries["verifierKey"]["sha256"]


def identity(index, target, registry_sha256, *, root=ROOT):
    """Join the compiled claim, its bundle and its regenerated key. No run is evidence here."""
    inputs = read_inputs(root)
    pinned, bundle, rebuild = (json.loads(inputs[path], object_pairs_hook=FINALITY["unique"])
                               for path in (TARGET, BUNDLE, REBUILD))
    require("registrySha256" in rebuild, "missing current rebuild")
    row = index[OPERATION]
    bind_target(target, registry_sha256, pinned, rebuild)
    artifacts = bind_artifacts(row, rebuild)
    verifier = bind_bundle(row, artifacts, bundle)
    states = {role: hashlib.sha256(inputs[name]).hexdigest() for role, name in STATES.items()}
    require(rebuild["keyRegeneration"] == {
                "test": "emitted_scalar_key_matches_both_retained_states", "statesReconstructed": 2,
                "stateSha256": states, "parametersSha256": FINALITY["SRS"], "verifierKeySha256": verifier,
                "testSourceSha256": PINS[KEY_TEST], "cargoLockSha256": PINS[LOCK],
            }, "crossed verifier key or retained states")
    return {
        "operation": OPERATION, "entrypointIndex": row["index"], "evidenceSha256": dict(PINS),
        "registrySha256": registry_sha256, "targetProfile": {key: target[key] for key in ("name", "sha256")},
        "compilerManifestSha256": artifacts["noctium.json"], "bundleManifestSha256": PINS[BUNDLE],
        "artifactSha256": dict(artifacts), "verifierKeySha256": verifier, "parametersSha256": FINALITY["SRS"],
        "stateSha256": states,
    }


def bind_hosts(build, row, operation):
    """Require that the Node and Chrome runs used this compiled operation and bundle."""
    artifacts, manifest = build["artifactSha256"], build["bundleManifestSha256"]
    bridge = {"operation": OPERATION, "declaration": DECLARATION, "entrypointIndex": 0,
              "registrySha256": build["registrySha256"], "sourceSha256": PINS[SOURCE], "targetSha256": PINS[TARGET],
              "metadataSha256": artifacts["noctium.json"], "manifestSha256": manifest,
              "planSha256": artifacts[row["plan"]], "bindingSha256": artifacts[row["binding"]]}
    require(artifacts["noctium.json"] != manifest
            and all(type(operation[key]) is type(value) and operation[key] == value
                    for key, value in bridge.items()), "crossed bundle manifest and compiler metadata")


def bind_native(build, row, raw):
    """Require that the native runs used this bundle, and return their receipts."""
    artifacts = build["artifactSha256"]
    k = json.loads(raw, object_pairs_hook=FINALITY["unique"])["k"]
    require(type(k) is int and k > 0, "invalid circuit size")
    subject = {"profile": PROFILE, "entrypoint": OPERATION, "k": k, "genesis": FINALITY["GENESIS"],
               "parametersSha256": build["parametersSha256"], "manifestSha256": build["bundleManifestSha256"],
               "impactSha256": artifacts[row["plan"]], "circuitSha256": artifacts[row["zkir"]],
               "witnessControlSha256": artifacts[OPERATION + ".witness.control.json"]}
    return k, NATIVE["review"](raw, "native", subject)


def check(index, target, registry_sha256, *, root=ROOT):
    """Return the deployment evidence of the indexed scalar claim. Unsigned runs are no evidence."""
    build, row = identity(index, target, registry_sha256, root=root), index[OPERATION]
    hosts, native = scalar_review.signed_run("hosts"), scalar_review.signed_run("native")
    bind_hosts(build, row, json.loads(hosts, object_pairs_hook=FINALITY["unique"])["operationProfile"])
    k, receipts = bind_native(build, row, native)
    runs = {scalar_review.RUNS[name]: hashlib.sha256(raw).hexdigest()
            for name, raw in (("hosts", hosts), ("native", native))}
    return {
        **build, "scope": "retained-scalar-development-finality", "releaseCredit": False,
        "reportSha256": runs[scalar_review.RUNS["native"]], "evidenceSha256": {**PINS, **runs},
        "k": k, "genesis": FINALITY["GENESIS"], "receipts": receipts,
        "limits": [
            "Retained audit of disposable nodes. Current canonical blocks and transaction bodies require an online audit.",
            "The bundle manifest is a retained copy. The key and circuit files that it names are outside this check.",
            "Key regeneration comes from the pinned cold rebuild report.",
        ],
    }
