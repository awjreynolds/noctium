#!/usr/bin/env python3
"""Check recorded host results against retained bundle identity, not a live run."""
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
TABLE = "docs/compatibility/host-evidence.json"
DIR = "docs/development/"
MANIFEST = DIR + "sdk-scalar-bundle-manifest.json"
STATES = "tests/fixtures/scalar-witness/states.json"
REBUILD = DIR + "sdk-module-rebuild-current.json"
RECOVERY = DIR + "k7-host-recovery-receipt.json"
DEMANDS = ("package", "generated files", "app hash", "callbacks", "approval refusal",
           "no submission after refusal", "normal reply", "lost reply", "finality",
           "restart", "stale write", "one private update")
GROUPS = {
    ("rust", DIR + "host-conformance/rust.json"): "statement",
    ("node", DIR + "host-conformance/node.json"): "statement",
    ("rust", RECOVERY): "rust",
    ("chrome", RECOVERY): "browserResult",
}
FIELDS = {
    "statement": {"callbacks": "statement.callbacks", "lost reply": "submission",
                  "finality": "finalizedState"},
    "rust": {"callbacks": "rust.providerCalls", "approval refusal": "rust.approvalDenied",
             "lost reply": "rust.recovery", "finality": "rust.receipt",
             "restart": "rust.recovery.journalReloaded", "one private update": "rust.privateCommits"},
    "browserResult": {"callbacks": "browserResult.callbacks",
                      "approval refusal": "browserResult.localnet.approvalDenied",
                      "lost reply": "browserResult.localnet.recoveredWithoutReproof",
                      "finality": "browserResult.localnet.receipt", "restart": "browserResult.workerRestarted",
                      "one private update": "browserResult.localnet.privateCommits"},
}
VERDICTS = {"current", "same circuit and key, older bundle", "older build", "no result"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(root, path):
    require(path in {TABLE, MANIFEST, STATES, REBUILD, *(p for _, p in GROUPS)},
            "unexpected record " + path)
    return json.loads((root / path).read_bytes())


def field(record, path):
    for name in path.split("."):
        require(isinstance(record, dict) and name in record, "missing field " + path)
        record = record[name]
    return record


def value_hash(value):
    return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def identity(root, host, path, record, states, manifest, manifest_hash):
    if path == RECOVERY:
        build = record["bundleManifestSha256"]
        circuit, key = record["bundleCircuitSha256"], record["bundleVerifierKeySha256"]
        require(field(record, GROUPS[(host, path)] + ".manifestSha256") == build,
                "crossed recovery bundle")
        source = None
    else:
        build = record["operation"]["manifestSha256"]
        # Only the exact retained manifest establishes the circuit/key join.
        entries = {x["role"]: x["sha256"] for x in manifest["entries"]}
        circuit, key = (entries["circuit"], entries["verifierKey"]) if build == manifest_hash else (None, None)
        source = record["source"]["sha256"]
    return {"bundle": build, "circuit": circuit, "key": key, "source": source,
            "referenceBundle": states["manifestSha256"],
            "referenceCircuit": states["circuitSha256"], "referenceKey": states["verifierKeySha256"]}


def source_now(root, host):
    """The table does not store this digest: each change of a host would make the table wrong."""
    known = runpy.run_path(str(root / "scripts/proofs/sdk_host_conformance.py"))
    return known["source_digest"](host, root)["sha256"]


def verdict(build, rebuilt, current_source):
    same_pair = (build["circuit"], build["key"]) == (build["referenceCircuit"], build["referenceKey"])
    if same_pair and build["bundle"] != build["referenceBundle"]:
        return "same circuit and key, older bundle"
    if (same_pair and build["bundle"] == build["referenceBundle"] and rebuilt
            and build["source"] is not None and build["source"] == current_source()):
        return "current"
    return "older build"


def check(root=ROOT, table=None):
    table = read(root, TABLE) if table is None else table
    states, manifest = read(root, STATES), read(root, MANIFEST)
    manifest_hash = digest((root / MANIFEST).read_bytes())
    rebuilt = read(root, REBUILD).get("status") == "complete"
    expected = {(h, p, d) for h, p in GROUPS for d in DEMANDS}
    seen, builds = set(), {}
    require(set(table) == {"schemaVersion", "rows"} and table["schemaVersion"] == 1, "table schema")
    for row in table["rows"]:
        require(set(row) == {"host", "record", "demand", "operation", "fields",
                             "build", "verdict", "reason", "replay"}, "row schema")
        h, p, d = row["host"], row["record"], row["demand"]
        ident = (h, p, d)
        require(ident in expected and ident not in seen, "unknown or repeated row")
        seen.add(ident)
        require(row["verdict"] in VERDICTS and row["operation"] == "TypedWitness.ScalarWitness.claim"
                and row["reason"].strip() and row["replay"].strip(), "row metadata")
        if (h, p) not in builds:
            record = read(root, p)
            builds[(h, p)] = (record, identity(root, h, p, record, states, manifest, manifest_hash))
        record, build = builds[(h, p)]
        require(row["build"] == build, "record/reference build changed")
        wanted = FIELDS[GROUPS[(h, p)]].get(d)
        if h == "node" and d == "package":
            wanted = "artifacts"
        require(isinstance(row["fields"], dict) and set(row["fields"]) == ({wanted} if wanted else set()),
                "field mapping")
        for name, pin in row["fields"].items():
            require(value_hash(field(record, name)) == pin, "changed field " + name)
        expected_verdict = verdict(build, rebuilt, lambda: source_now(root, h)) if row["fields"] else "no result"
        require(row["verdict"] == expected_verdict, "incorrect verdict")
    require(seen == expected, "missing host, demand or record")
    return len(seen)


if __name__ == "__main__":
    try:
        print(f"checked {check()} host evidence rows")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(exc, file=sys.stderr)
        sys.exit(1)
