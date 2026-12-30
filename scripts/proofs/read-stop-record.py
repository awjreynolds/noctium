#!/usr/bin/env python3
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
TRACE = "docs/development/stop-trace.json"
HOSTILE = "docs/development/either-key-hostile.json"
CLAIM = "examples/EitherKey/CLAIM.md"
SOURCE = "examples/EitherKey/Contract.lean"
SECOND = "docs/development/either-key-second-kernel.json"
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
PROOF_FILES = (SOURCE, *("proofs/EitherKey" + part + ".lean" for part in
    ("Rules", "Source", "Bytes", "BytesFront", "BytesBack", "Kernel",
     "View", "Circuit", "Reader", "Proof")))
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(root, path):
    target = root / path
    need(target.is_file(), f"missing required file: {path}")
    return target.read_bytes()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, f"duplicate field: {key}")
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=unique_object)


def paths(value, path=()):
    yield path
    if isinstance(value, dict):
        for key, item in value.items():
            yield from paths(item, (*path, key))
    elif isinstance(value, list):
        for index, item in enumerate(value):
            yield from paths(item, (*path, index))


def display(path):
    return "/" + "/".join(str(p).replace("~", "~0").replace("/", "~1") for p in path)


def literal_bytes(root):
    parts = {}
    for suffix in ("Front", "Back"):
        text = read(root, f"proofs/EitherKeyBytes{suffix}.lean").decode()
        for name, body in re.findall(
                r"^def (part\d+) : ArtifactBytes\.Bytes := \[([\d,\s]*)\]$", text, re.M):
            need(name not in parts, f"duplicate circuit literal: {name}")
            parts[name] = bytes(int(v) for v in body.split(","))
    whole = read(root, "proofs/EitherKeyBytes.lean").decode()
    order = re.search(r"^def circuit : ArtifactBytes\.Bytes :=\n((?:  .*\n)+)", whole, re.M)
    need(order is not None, "missing circuit literal")
    names = re.split(r"\s*\+\+\s*", order[1].strip())
    need(names == list(parts), "circuit must join each literal exactly once in order")
    return b"".join(parts[name] for name in names)


def claimed(text):
    accepted = text.split(b"\n---\n", 1)[0]
    need(accepted != text, "missing accepted claim boundary")
    body = accepted.decode()
    pin = re.search(r"One exact file: \x60([^\x60]+)\x60, ([\d,]+) bytes, SHA-256 "
                    r"([0-9a-f]{64}), for Ledger ([\w.-]+)\. Noctium", body)
    need(pin is not None, "missing claim circuit identity")
    numbers = re.search(r"([\d,]+) changed values .*?\(([\d,]+) cases together", body)
    need(numbers is not None, "missing claim hostile counts")
    counts = tuple(int(item.replace(",", "")) for item in numbers.groups())
    assumptions = body.split("## What you trust\n", 1)[1].split("\n## What is not promised\n")
    trust = [sentence + "." for sentence in assumptions[0].strip().split(". ")[:-1]]
    last = assumptions[0].strip().split(". ")[-1]
    trust.append(last)
    limits = [line[2:] for line in assumptions[1].splitlines() if line.startswith("- ")]
    return accepted, pin, counts, trust + limits


def load_inputs(root=ROOT):
    trace = parse(read(root, TRACE))
    hostile_bytes = read(root, HOSTILE)
    hostile = parse(hostile_bytes)
    return trace, Inputs(root, hostile, hostile_bytes)


class Inputs:
    def __init__(self, root, hostile, hostile_bytes):
        self.root = root
        self.hostile = hostile
        self.hostile_sha = sha(hostile_bytes)
        self.claim, self.pin, self.counts, self.assumptions = claimed(read(root, CLAIM))
        self.circuit = literal_bytes(root)
        self.proofs = {file: sha(read(root, file)) for file in PROOF_FILES}
        hostile_files = ["tests/EitherKey/Hostile.lean", *(
            str(p.relative_to(root)) for p in sorted((root / "runtime/examples/hostile_wires").glob("*.rs")))]
        self.test_files = {file: sha(read(root, file)) for file in hostile_files}
        self.second = parse(read(root, SECOND))
        self.profile = parse(read(root, PROFILE))
        self.releases = parse(read(root, "midnight-releases.json"))["releases"]
        self.theorem = read(root, "proofs/EitherKeyProof.lean").decode()


class Reader:
    def __init__(self, record, inputs):
        self.record = record
        self.inputs = inputs
        self.checked = {}
        self.uncheckable = {}

    def at(self, path):
        value = self.record
        for key in path:
            need((isinstance(value, dict) and key in value) or
                 (isinstance(value, list) and type(key) is int and 0 <= key < len(value)),
                 f"missing field: {display(path)}")
            value = value[key]
        return value

    def mark(self, path, reason, unknown=False):
        need(path not in self.checked and path not in self.uncheckable,
             f"duplicate classification: {display(path)}")
        (self.uncheckable if unknown else self.checked)[path] = reason

    def object(self, path, keys):
        value = self.at(path)
        need(type(value) is dict, f"expected object: {display(path)}")
        need(set(value) == set(keys), f"unknown or missing field: {display(path)} "
             f"{sorted(set(value) ^ set(keys))}")
        self.mark(path, "Exact field inventory")
        return value

    def exact(self, path, expected, reason):
        value = self.at(path)
        need(type(value) is type(expected) and value == expected, f"{reason}: {display(path)}")
        self.mark(path, reason)
        if isinstance(expected, dict):
            for key, child in expected.items():
                self.exact((*path, key), child, reason)
        elif isinstance(expected, list):
            for i, child in enumerate(expected):
                self.exact((*path, i), child, reason)

    def hash_field(self, path, reason, length=64):
        value = self.at(path)
        need(type(value) is str and re.fullmatch(rf"[0-9a-f]{{{length}}}", value) is not None,
             f"invalid hexadecimal identity: {display(path)}")
        self.mark(path, reason, unknown=True)
        return value

    def integer_field(self, path, reason):
        value = self.at(path)
        need(type(value) is int and value > 0, f"invalid height: {display(path)}")
        self.mark(path, reason, unknown=True)
        return value

    def check(self):
        q = self.inputs
        self.object((), ("commit", "operation", "files", "circuit", "theorem", "hostile",
                         "target", "node", "assumptions", "live", "claim"))
        commit = self.hash_field(("commit",), "Historical run revision; no independent run or full history", 40)
        self.exact(("operation",), "EitherKey.stop", "Operation in accepted claim")
        self.exact(("files",), q.proofs, "Digest of repository file")
        file, size, digest, ledger = q.pin.groups()
        need(len(q.circuit) == int(size.replace(",", "")) and sha(q.circuit) == digest,
             "embedded circuit differs from accepted claim")
        self.exact(("circuit",), {"file": file, "bytes": len(q.circuit), "sha256": sha(q.circuit)},
                   "Claim and reconstructed Lean circuit")
        self.object(("theorem",), ("name", "statement", "axioms", "secondChecker"))
        need(re.search(r"^namespace EitherKeyProof$", q.theorem, re.M) and re.search(
            r"^theorem rules : Rules EitherKey EitherKeyBytes\.circuit :=", q.theorem, re.M),
            "theorem statement absent in source")
        self.exact(("theorem", "name"), "EitherKeyProof.rules", "Named source theorem")
        self.exact(("theorem", "statement"), "EitherKeyRules.Rules EitherKey EitherKeyBytes.circuit",
                   "Named source statement with qualified Rules")
        self.exact(("theorem", "axioms"), AXIOMS, "Allowed axiom list, not a fresh axiom scan")
        self.exact(("theorem", "secondChecker"), q.second, "Retained second-checker record")
        self.check_hostile()
        releases = {r["name"]: r for r in q.releases}
        need(q.profile["ledger"] == ledger == releases["ledger"]["version"] and
             q.profile["zkir"] == releases["zkir"]["version"], "target release mismatch")
        self.exact(("target",), {"ledger": ledger, "zkir": q.profile["zkir"]},
                   "Claim, target profile and published release pins")
        node = releases["node"]
        self.exact(("node",), {"version": node["version"], "ledger": node["ledger"]},
                   "Pinned node release (not the target ledger)")
        need(node["ledger"] != ledger, "node and target ledger must be distinguished")
        self.exact(("assumptions",), q.assumptions, "Accepted claim trust and limits")
        self.object(("live",), ("commit", "node", "profile", "contractSha256", "circuitSha256",
                                "circuitBytes", "planSha256", "manifestSha256", "expected", "stops"))
        self.exact(("live", "commit"), commit, "Live and record revision agree")
        image = "midnightntwrk/midnight-node"
        self.exact(("live", "node"), image + "@" + node["images"][image], "Pinned node image")
        self.exact(("live", "profile"), q.profile["name"], "Target profile name")
        self.exact(("live", "contractSha256"), q.proofs[SOURCE], "Actual source digest")
        self.exact(("live", "circuitSha256"), sha(q.circuit), "Actual reconstructed circuit digest")
        self.exact(("live", "circuitBytes"), len(q.circuit), "Actual reconstructed circuit size")
        self.hash_field(("live", "planSha256"), "Plan bytes are not in either supplied record")
        self.hash_field(("live", "manifestSha256"), "Bundle manifest bytes absent")
        self.object(("live", "expected"), ("verifierSha256", "stateSha256"))
        key = self.hash_field(("live", "expected", "verifierSha256"),
                              "No derivation or raw verifier in the two records")
        initial = self.hash_field(("live", "expected", "stateSha256"),
                                  "No initial state bytes or independent reconstruction in the record")
        self.check_stops(key, initial)
        self.exact(("claim",), {"file": CLAIM, "sha256": sha(q.claim)}, "Accepted claim bytes")
        all_paths = set(paths(self.record))
        need(set(self.checked) | set(self.uncheckable) == all_paths, "unclassified record field")
        return self

    def check_hostile(self):
        q = self.inputs
        h = q.hostile
        need(h["contract"] == "EitherKey" and h["circuitSha256"] == sha(q.circuit),
             "hostile record names another contract or circuit")
        need(h["testFiles"] == q.test_files, "hostile file digests differ from repository")
        need(h["changedCases"] == sum(row["cases"] for row in h["wires"].values()) + len(h["named"])
             and h["casesWithControlContract"] == h["changedCases"] + len(h["situations"]) + h["controlContract"]["cases"],
             "hostile record counts do not add up")
        need((h["changedCases"], h["casesWithControlContract"]) == q.counts and h["differences"] == 0,
             "hostile numbers differ from claim")
        situations = h["situations"]
        need(set(situations) == {"code A", "code B", "wrong code", "stopped, code B", "equal fingerprints"},
             "missing hostile scenario")
        digests = {}
        for name, situation in situations.items():
            code = bytes.fromhex(situation["publicTestCode"])
            need(len(code) == 32, "hostile test code is not 32 bytes")
            fingerprint = hashlib.sha256(code).digest()
            public = situation["publicInputs"]
            a, b = ((int(public[f"%input__noctium_bytes_{slot}_0"], 16),
                     int(public[f"%input__noctium_bytes_{slot}_1"], 16)) for slot in ("a", "b"))
            found = (fingerprint[-1], int.from_bytes(fingerprint[:-1], "little"))
            stopped = int(public["%input_already"], 16)
            need(stopped in (0, 1) and situation["accepted"] is (not stopped and found in (a, b)),
                 f"hostile code verdict differs from claim: {name}")
            digests[name] = (found, a, b, stopped)
        a, b = digests["code A"], digests["code B"]
        need(a[1:] == b[1:] and a[0] == a[1] and b[0] == b[2] and a[0] != b[0],
             "hostile test codes do not independently open the same state through different fingerprints")
        self.exact(("hostile",), {"record": HOSTILE, "sha256": q.hostile_sha, "commit": h["commit"],
            "testFiles": q.test_files, "changedCases": q.counts[0],
            "casesWithControlContract": q.counts[1], "differences": 0},
            "Separate hostile record, repository digests and accepted counts")

    def check_stops(self, key, initial):
        self.object(("live", "stops"), ("A", "B"))
        addresses, blocks, txs, heights, finals = [], [], [], [], []
        for label in ("A", "B"):
            p = ("live", "stops", label)
            self.object(p, ("address", "deploy", "stop", "secondStop"))
            addresses.append(self.hash_field((*p, "address"), "Address identity needs ledger data"))
            for event in ("deploy", "stop"):
                e = (*p, event)
                fields = ("height", "block", "transaction", "readAtHeight", "readAtBlock",
                          "stateSha256", "verifierSha256")
                self.object(e, (*fields, "refused") if event == "deploy" else fields)
                height = self.integer_field((*e, "height"), "Absolute ledger height needs receipt")
                block = self.hash_field((*e, "block"), "Block identity needs ledger data")
                tx = self.hash_field((*e, "transaction"), "Transaction identity needs receipt")
                heights.append(height)
                blocks.append(block)
                txs.append(tx)
                self.exact((*e, "readAtHeight"), height, "Readback at event height")
                self.exact((*e, "readAtBlock"), block, "Readback at event block")
                self.exact((*e, "verifierSha256"), key, "Installed key equals expected key")
                if event == "deploy":
                    self.exact((*e, "stateSha256"), initial, "First state equals expected state")
                    reason = "EitherKey: the first state differs from the offline expectation"
                    self.exact((*e, "refused"), {**dict.fromkeys(("fingerprintA", "fingerprintB", "stopped"), reason),
                        "verifierKey": "EitherKey: the installed verifier key differs from the offline expectation"},
                        "Reported negative expectation checks distinguish state and key")
                else:
                    finals.append(self.hash_field((*e, "stateSha256"),
                                    "Final state bytes absent; only pair equality can be checked"))
            self.exact((*p, "secondStop"), "StaleState/ReadMismatch/104",
                       "Reported stale prepared second stop refusal")
        need(len(set(addresses)) == 2, "two different contract addresses required")
        need(len(set(blocks)) == 4 and len(set(txs)) == 4, "event block or transaction repeated")
        need(all(left < right for left, right in zip(heights, heights[1:])), "event order is not increasing")
        need(all(self.at(("live", "stops", label, "deploy", "readAtHeight")) <
                 self.at(("live", "stops", label, "stop", "height")) for label in ("A", "B")),
             "readback not before first call")
        need(finals[0] == finals[1] and finals[0] != initial, "final states disagree or did not change")


def verify(record, inputs):
    return Reader(record, inputs).check()


def main():
    try:
        record, inputs = load_inputs()
        result = verify(record, inputs)
        for heading, items in (("checked", result.checked), ("not checkable, because", result.uncheckable)):
            print(f"{heading} ({len(items)}):")
            for path, reason in items.items():
                print(f"{display(path)}: {reason}")
        print("PASS recorded identities and relations; no new live evidence")
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(f"REFUSED: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
