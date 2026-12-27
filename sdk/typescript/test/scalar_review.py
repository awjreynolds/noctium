"""Check the two parts of the ScalarWitness review.

The source part covers the program and its proofs. Every start of one of the three runs needs it.
The run part names each run that counts as evidence. It is signed after those runs.
The reviewer is a coding agent. Each signed part says what it read, what it did not, and what it found.
"""
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from paused_hosts import paused

OPERATION = "TypedWitness.ScalarWitness.claim"
FILES = {
    "source": "docs/development/sdk-scalar-policy-review.json",
    "run": "docs/development/sdk-scalar-run-review.json",
}
RUNS = {
    "hosts": "docs/development/sdk-scalar-hosts.json",
    "native": "docs/development/native-scalar-hosts.json",
    "native-loss": "docs/development/native-scalar-lost-reply.json",
}
PAUSED_RUNS = {run for run, name in RUNS.items() if paused(name)}
PINS = {
    "source": "db054a01f54477d25668948798db576f7b74173ffb441cd7d00cfbb13b160d97",
    "run": "f1b4494fdb216a4667a80732413af3cff9c2b9360b302bee7c5c43c2c226a240",
}
COMMON = {"schemaVersion", "part", "operation", "state", "releaseApproved"}
SIGNATURE = COMMON | {"reviewer", "scope", "limits", "findings"}
FIELDS = {
    "source": SIGNATURE | {"reviewedRevision", "sourceSha256", "proofProfileSha256", "operationProfileSha256",
                           "modelSha256", "policy", "entrypointIndex"},
    "run": SIGNATURE | {"sourceReviewSha256", "runSha256"},
}
RENDER = runpy.run_path(str(ROOT / "scripts/proofs/proof-profile-v1.py"))["render_json"]
OTHER_SUBJECT = "ScalarWitness development review does not cover this subject"


class NotSigned(ValueError):
    """The named part of the review has no signature yet."""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checkout(name):
    """Read one file of this checkout. A release reads the files of its commit instead."""
    return (ROOT / name).read_bytes()


def written(value):
    return type(value) is str and bool(value.strip())


def check_signature(part, review):
    """Require every field of a signed part, no other field, and the words of the reviewer."""
    if review.keys() != FIELDS[part]:
        name = min(review.keys() ^ FIELDS[part])
        raise ValueError(f"the {part} part of the ScalarWitness review lacks or adds the field {name}")
    reviewer, findings = review["reviewer"], review["findings"]
    if (type(reviewer) is not dict or reviewer.keys() != {"kind", "name", "model"} or reviewer["kind"] != "agent"
            or not all(map(written, reviewer.values()))):
        raise ValueError(f"the {part} part of the ScalarWitness review does not name the agent that signed it")
    if (not written(review["scope"]) or not written(review["limits"])
            or type(findings) is not list or not all(map(written, findings))):
        raise ValueError(f"the {part} part of the ScalarWitness review does not state its scope, limits and findings")


def signed(part, read=checkout):
    """Return one signed part of the review."""
    raw = read(FILES[part])
    if sha(raw) != PINS[part]:
        raise ValueError(f"the {part} part of the ScalarWitness review differs from its pin")
    review = json.loads(raw)
    if type(review) is not dict or not COMMON <= review.keys():
        raise ValueError(f"the {part} part of the ScalarWitness review lacks a common field")
    if review["schemaVersion"] != 2 or review["part"] != part or review["operation"] != OPERATION:
        raise ValueError(f"the {part} part of the ScalarWitness review signs something else")
    if review["state"] == "not signed" and review["releaseApproved"] is False:
        if review.keys() != COMMON | {"reason"} or not written(review["reason"]):
            raise ValueError(f"the {part} part of the ScalarWitness review is unsigned but not empty")
        raise NotSigned(f"the {part} part of the ScalarWitness review is not signed")
    if review["state"] != "signed" or review["releaseApproved"] is not False:
        raise ValueError(f"the {part} part of the ScalarWitness review has an unknown state")
    check_signature(part, review)
    return review


def reviewed_commit(revision):
    """Return whether this checkout has the commit that the reviewer read."""
    if type(revision) is not str or not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("the ScalarWitness review names no revision")
    found = subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"{revision}^{{commit}}"],
                           capture_output=True, check=False).returncode == 0
    if not found:
        print(f"This checkout has no commit {revision}. The reviewed source digests decide.",
              file=sys.stderr)
    return found


def reviewed_file(revision, name):
    """Return a file as the reviewer read it."""
    result = subprocess.run(["git", "-C", ROOT, "show", f"{revision}:{name}"],
                            capture_output=True, check=False)
    if result.returncode:
        raise ValueError(f"the reviewed revision {revision} has no {name}")
    return result.stdout


def proof_sources(roles):
    """Join the sources of every proof role."""
    sources = {}
    for role in roles:
        named = role["provenance"]["sourceSha256"]
        if not named:
            raise ValueError("the ScalarWitness proof profile names no source")
        for name, digest in named.items():
            if sources.setdefault(name, digest) != digest:
                raise ValueError(f"the proof profile covers two versions of {name}")
    return sources


def entrypoint_index(report, registry):
    """Read the index that the compiler gave the operation."""
    pins = {row["provenance"]["relatedEvidenceSha256"]["sdk-registry.json"] for row in report["roles"]}
    if pins != {sha(registry)}:
        raise ValueError("the proof profile covers another SDK registry")
    [index] = [row["index"] for source in json.loads(registry)["sources"]
               for row in source["operations"] if row["operation"] == report["operation"]]
    return index


def source_subject(report, report_pin, operation_pin, registry):
    """State what a signature of the source part must cover."""
    roles = report["roles"]
    models = {role["role"]: role["provenance"]["modelSha256"] for role in roles}
    policies = {role["policyDeclaration"] for role in roles if role["role"] in ("functional", "privacy")}
    if (report["operation"] != OPERATION or sha(RENDER(report).encode()) != report_pin
            or len(models) != len(roles) or len(policies) != 1):
        raise ValueError(OTHER_SUBJECT)
    return {"proofProfileSha256": report_pin, "operationProfileSha256": operation_pin,
            "modelSha256": models, "policy": policies.pop(),
            "entrypointIndex": entrypoint_index(report, registry), "sourceSha256": proof_sources(roles)}


def verify_sources(review, sources, read=checkout):
    """Require that the reviewer, the proofs and the read files have the same sources."""
    reviewed = review["sourceSha256"]
    if sources.keys() != reviewed.keys():
        name = min(sources.keys() ^ reviewed.keys())
        raise ValueError(f"only the review or only the proof profile covers {name}")
    commit = reviewed_commit(review["reviewedRevision"])
    for name, digest in reviewed.items():
        if sources[name] != digest:
            raise ValueError(f"the proof profile covers another {name}")
        if sha(read(name)) != digest:
            raise ValueError(f"{name} changed after the ScalarWitness review")
        if commit and sha(reviewed_file(review["reviewedRevision"], name)) != digest:
            raise ValueError(f"the reviewed revision has another {name}")


def verify_source_review(report, report_pin, operation_pin, registry):
    """Compare the source part with the program that is about to run, and return its digest."""
    review = signed("source")
    subject = source_subject(report, report_pin, operation_pin, registry)
    if any(review[name] != subject[name] for name in
           ("proofProfileSha256", "operationProfileSha256", "modelSha256", "policy")):
        raise ValueError(OTHER_SUBJECT)
    if type(review["entrypointIndex"]) is not int or review["entrypointIndex"] != subject["entrypointIndex"]:
        raise ValueError("the ScalarWitness review covers another entrypoint")
    verify_sources(review, subject["sourceSha256"])
    return PINS["source"]


def reviewed_sources(read=checkout):
    """Require the signed source files, and return the digest of the source part."""
    review = signed("source", read)
    verify_sources(review, review["sourceSha256"], read)
    return PINS["source"]


def signed_run(run, read=checkout):
    """Return the record of a run that both parts of the review allow as evidence."""
    name = RUNS[run]
    reviewed_sources(read)
    review = signed("run", read)
    if review["sourceReviewSha256"] != PINS["source"]:
        raise ValueError("the runs were signed for another source review")
    if name not in review["runSha256"]:
        raise NotSigned(f"the ScalarWitness review does not sign the run {name}")
    raw = read(name)
    if sha(raw) != review["runSha256"][name]:
        raise ValueError(f"the run {name} changed after it was signed")
    return raw


def part_state(part):
    """Name the state of one part. A damaged part raises."""
    try:
        signed(part)
    except NotSigned:
        return "not signed"
    return "signed"


def run_states():
    """Name the state of each run that can count as evidence. A changed run raises."""
    states = {}
    for run, name in RUNS.items():
        if run in PAUSED_RUNS:
            states[run] = "paused"
            continue
        try:
            signed_run(run)
            states[run] = "signed"
        except NotSigned:
            states[run] = "not signed" if (ROOT / name).is_file() else "no run yet"
    return states


def main(arguments):
    """Stop a proof replay early when the source part does not fit the requested pass."""
    first_pass = arguments == ["--first-pass"]
    if arguments and not first_pass:
        sys.exit("usage: scalar_review.py [--first-pass]")
    state = part_state("source")
    if first_pass and state == "signed":
        sys.exit("The source part is signed. Run without --first-pass, or withdraw the signature first.")
    if not first_pass and state != "signed":
        sys.exit("The source part is not signed. Run with --first-pass to make the report that is reviewed.")
    if not first_pass:
        try:
            reviewed_sources()
        except ValueError as error:
            sys.exit(f"The signed source part does not fit this checkout: {error}")


if __name__ == "__main__":
    main(sys.argv[1:])
