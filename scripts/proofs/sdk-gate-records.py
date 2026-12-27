#!/usr/bin/env python3
"""Check pinned evidence records that each close one gate of one SDK operation."""
import hashlib
from pathlib import Path, PurePosixPath
import runpy

HERE = Path(__file__).resolve().parent
VERIFY = runpy.run_path(str(HERE / "verify-proof-profile.py"))
ART = runpy.run_path(str(HERE / "check-source-operation-artifacts.py"))

RECORDS = "docs/development/sdk-gate-records.json"
RECORDS_PIN = "ef6b73ed2f8492fdb00120234bc5d2d5543871d3da07d00a1f9686e4398bd01c"
OWNER = "awjreynolds"
HOSTS = {"chrome", "node"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# A bounded comparison, an agent review or a source review matches none of these.
BASES = {
    "policy-review": {"outside-review"},
    "processor": {"kernel-proof", "owner-trust-decision"},
    "host": {"host-runs"},
    "deployment": {"finalized-receipts"},
}
FIELDS = {"operation", "gate", "requirement", "basis", "scope", "claim", "excludes", "identity",
          "evidence"}
# Host runs qualify only the implementation they exercised.
HOST_SOURCES = ("sdk/typescript/src/**/*.ts", "sdk/node/build.sh", "sdk/web/package.sh",
                "runtime/web/src/**/*.rs", "runtime/web/Cargo.toml", "sdk/node/*.mjs", "sdk/node/*.cc", "sdk/web/*.mjs",
                "runtime/include/*.h", "runtime/src/**/*.rs", "runtime/Cargo.toml", "runtime/Cargo.lock")


def require(condition, message):
    if not condition:
        raise ValueError(f"SDK gate record: {message}")


def text(value):
    return isinstance(value, str) and bool(value.strip())


def host_source_digest(root):
    rows = []
    for pattern in HOST_SOURCES:
        paths = sorted(root.glob(pattern))
        require(bool(paths), f"no host source matches {pattern}")
        rows.extend(f"{path.relative_to(root).as_posix()} {hashlib.sha256(path.read_bytes()).hexdigest()}\n"
                    for path in paths)
    return hashlib.sha256("".join(rows).encode()).hexdigest()


def read_evidence(root, evidence, label):
    """Check every digest and return the parsed JSON files by path."""
    require(isinstance(evidence, dict) and bool(evidence), f"{label} names no evidence")
    documents = {}
    for name, pin in evidence.items():
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
                f"{label} evidence path {name} leaves the repository")
        raw = VERIFY["checked"](root / name, pin)
        if path.suffix == ".json":
            documents[name] = ART["strict_json"](raw, name)
    return documents


def check_proofs(statement, evidence, label):
    """The checker reads this list. The reviewer who pins the record replays the Lean source."""
    proofs = statement.get("proofs")
    require(isinstance(proofs, list) and bool(proofs), f"{label} lists no proof")
    for proof in proofs:
        require(isinstance(proof, dict) and set(proof) == {"declaration", "proposition", "axioms", "source"}
                and text(proof["declaration"]) and text(proof["proposition"]), f"{label} has a malformed proof")
        require(isinstance(proof["axioms"], list) and set(proof["axioms"]) <= AXIOMS,
                f"{label} proof uses an unreviewed axiom")
        require(proof["source"] in evidence and proof["source"].endswith(".lean"),
                f"{label} proof source is not in the evidence")


def check_statement(record, documents, label):
    """A review, trust decision or processor proof must itself name this gate and domain."""
    basis, scope = record["basis"], record["scope"]
    require(set(scope) == {"domain"} and text(scope["domain"]), f"{label} needs a stated domain")
    subject = {"operation": record["operation"], "gate": record["gate"], "basis": basis,
               "domain": scope["domain"], "proofProfileSha256": record["identity"]["proofProfileSha256"]}
    statements = [document for document in documents.values()
                  if all(document.get(key) == value for key, value in subject.items())]
    require(len(statements) == 1, f"{label} needs one {basis} statement for this operation, gate and domain")
    statement, = statements
    if basis == "kernel-proof":
        check_proofs(statement, record["evidence"], label)
        return
    role = {"outside-review": "independent-outside-reviewer", "owner-trust-decision": "owner"}[basis]
    require(statement.get("accepted") is True and statement.get("role") == role and text(statement.get("by"))
            and (statement["by"] == OWNER) is (role == "owner"), f"{label} is not accepted by the {role}")
    require(basis != "outside-review" or all(
        document.get("releaseApproved") is not False for document in documents.values()),
        f"{label} cites a review that disclaims release sign-off")


def check_hosts(record, documents, label):
    """Each host report must name the operation, host, ledger, key and host source it ran."""
    scope, identity = record["scope"], record["identity"]
    hosts = scope.get("hosts")
    require(set(scope) == {"network", "hosts"} and isinstance(hosts, dict) and set(hosts) == HOSTS,
            f"{label} needs a run report for each of {sorted(HOSTS)}")
    for host, path in hosts.items():
        require(path in documents, f"{label} {host} report is not in the evidence")
        ran = {"operation": record["operation"], "host": host,
               **{key: identity[key] for key in ("genesis", "verifierKeySha256", "hostSourceSha256", "targetProfile")}}
        require(all(documents[path].get(key) == value for key, value in ran.items()),
                f"{label} {host} report ran a different operation, host or build")
        results = documents[path].get("results")
        require(documents[path].get("status") == "passed" and isinstance(results, list) and results
                and all(isinstance(result, dict) and result.get("status") == "passed" for result in results),
                f"{label} {host} report needs successful results")


def check_scope(record, documents, receipts, label):
    scope = record["scope"]
    require(isinstance(scope, dict), f"{label} has no scope")
    if record["gate"] in ("policy-review", "processor"):
        check_statement(record, documents, label)
        return
    # Only disposable local networks have retained evidence. Reject any wider claim.
    require(scope.get("network") == "localnet", f"{label} must be scoped to localnet")
    if record["gate"] == "host":
        check_hosts(record, documents, label)
        return
    require(set(scope) == {"network"}, f"{label} has an unknown scope")
    require(not receipts.isdisjoint(record["evidence"].values()),
            f"{label} cites no settled receipt report already validated for this operation")


def check_identity(root, record, expected, label):
    current = dict(expected)
    if record["gate"] == "host":
        current["hostSourceSha256"] = host_source_digest(root)
    identity = record["identity"]
    require(isinstance(identity, dict) and identity.keys() == current.keys(), f"{label} has wrong identity fields")
    stale = [key for key, value in current.items() if identity[key] != value]
    require(not stale, f"{label} is stale, {', '.join(stale)} changed")


def check_record(root, record, subjects):
    require(isinstance(record, dict) and set(record) == FIELDS, "wrong record fields")
    operation, gate = record["operation"], record["gate"]
    require(text(operation) and operation in subjects, f"unknown operation {operation}")
    label, subject = f"{operation} {gate}", subjects[operation]
    require(text(gate) and gate in BASES and gate in subject["gates"], f"{label} is not an open gate")
    require(record["requirement"] == subject["gates"][gate], f"{label} answers a different requirement")
    require(record["basis"] in BASES[gate], f"{label} cannot be closed by {record['basis']}")
    require(text(record["claim"]) and isinstance(record["excludes"], list) and bool(record["excludes"])
            and all(map(text, record["excludes"])), f"{label} needs a claim and its exclusions")
    check_identity(root, record, subject["identity"], label)
    check_scope(record, read_evidence(root, record["evidence"], label), subject["receipts"], label)


def check(root, subjects):
    """Return the records that close gates. Any invalid record rejects the whole review."""
    data = ART["strict_json"](VERIFY["checked"](root / RECORDS, RECORDS_PIN), RECORDS)
    require(set(data) == {"schemaVersion", "releaseApproved", "records"} and type(data["schemaVersion"]) is int
            and data["schemaVersion"] == 1 and data["releaseApproved"] is False
            and isinstance(data["records"], list), "wrong record file header")
    closed = set()
    for record in data["records"]:
        check_record(root, record, subjects)
        key = record["operation"], record["gate"]
        require(key not in closed, f"duplicate record for {' '.join(key)}")
        closed.add(key)
    return data["records"]


def describe(record):
    """State the scope and limits wherever a closed gate is reported."""
    scope = record["scope"]
    if "domain" in scope:
        limit = f"domain {scope['domain']}"
    else:
        hosts = " on " + " and ".join(sorted(scope["hosts"])) if "hosts" in scope else ""
        limit = f"localnet only{hosts}"
    return (f"closed by {record['basis']}, {limit}. {record['claim']} "
            f"Excludes {' '.join(record['excludes'])} No release approval.")
