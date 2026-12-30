#!/usr/bin/env python3
"""Independent, offline reader of the #1657 recovery evidence.

"shown" means the fields support a claim about this record, not that the
underlying event or execution was independently observed.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
RECORD = "docs/development/k7-host-recovery-receipt.json"
MANIFEST = "docs/development/sdk-scalar-bundle-manifest.json"
FIXTURES = "tests/fixtures/scalar-witness"
MISSING = object()
HEX = re.compile(r"[0-9a-f]{64}\Z")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        names = [name for name, _ in pairs]
        raise ValueError(f"{next(n for n in names if names.count(n) > 1)} stands twice")
    return fields


def state_nodes(blob):
    """Decode the singleton byte-cell state, not a generic ledger parser.

    Ledger e95ea686: ContractState/ChargedState fields in state.rs 995-1024;
    arena.rs 2022-2044: a vector of child-index vectors and byte vectors.
    StateValue::Array wraps the trie; index 0 has an empty path, so the
    singleton trie is a Leaf, whose child is Cell, whose child is AlignedValue.
    Reject any unsupported state shape instead of interpreting arbitrary bytes.
    """
    tag = b"midnight:contract-state[v9]:"
    if not blob.startswith(tag):
        raise ValueError("wrong state tag")
    pos = len(tag)

    def take(n):
        nonlocal pos
        if n < 0 or pos + n > len(blob):
            raise ValueError("truncated state")
        data = blob[pos:pos + n]
        pos += n
        return data

    def compact():
        first = take(1)[0]
        mode = first & 3
        if mode == 3:
            raw = take((first >> 2) + 4)
            value = int.from_bytes(raw, "little")
            if not raw[-1] or value < 1 << 30:
                raise ValueError("noncanonical compact")
        else:
            raw = bytes([first]) + take((1 << mode) - 1)
            value = int.from_bytes(raw, "little") >> 2
            if mode and value < (1 << (6 if mode == 1 else 14)):
                raise ValueError("noncanonical compact")
        return value

    nodes = []
    count = compact()
    if not 1 <= count <= len(blob) // 2:
        raise ValueError("bad node count")
    for i in range(count):
        n = compact()
        if n > len(blob) - pos:
            raise ValueError("bad child count")
        children = [compact() for _ in range(n)]
        if any(c >= i for c in children):
            raise ValueError("forward child reference")
        nodes.append((children, take(compact())))
    if pos != len(blob):
        raise ValueError("trailing state bytes")
    return nodes


def scalar_cell(blob):
    nodes = state_nodes(blob)
    refs, root = nodes[-1]
    if not refs or root[:1] != b"\x03":
        raise ValueError("expected singleton array state")
    refs, leaf = nodes[refs[0]]
    if len(refs) != 1 or leaf != b"\x01\x04":
        raise ValueError("expected one trie leaf, size one")
    refs, cell = nodes[refs[0]]
    if len(refs) != 1 or cell != b"\x01":
        raise ValueError("expected cell")
    refs, value = nodes[refs[0]]
    if refs or not value or value[-1] != 1:
        raise ValueError("expected one byte alignment")
    # FAB ValueAtom normal form: small nonzero value occupies the low bits,
    # zero is a zero-length flagged atom; longer one-byte values use 0x41.
    if value == b"\x40\x01":
        return 0
    if len(value) == 2 and 0 < value[0] < 32:
        return value[0]
    if len(value) == 3 and value[0] == 0x41 and value[1] >= 32:
        return value[1]
    raise ValueError("unsupported one-byte value atom")


def state_verifier_key(blob):
    """Recover tagged public verifier key from singleton claim operation."""
    nodes = state_nodes(blob)
    refs, root = nodes[-1]
    if len(refs) != 5 or root[:1] != b"\x03":
        raise ValueError("unsupported contract state layout")
    refs, data = nodes[refs[3]]  # operations, after ChargedState children
    if len(refs) != 1 or data[:2] != b"\x03\x04":
        raise ValueError("expected one operation under trie extension")
    refs, data = nodes[refs[0]]
    if len(refs) != 1 or data != b"\x01\x04":
        raise ValueError("expected operation leaf")
    refs, data = nodes[refs[0]]
    if len(refs) != 2 or data or nodes[refs[0]] != ([], b"\x14claim"):
        raise ValueError("expected claim operation")
    refs, data = nodes[refs[1]]
    if refs or data[:3] != b"\x00\x00\x01" or data[-1:] != b"\x00":
        raise ValueError("expected v4 verifier key and no IR")
    # Option tags: v2 None, v3 None, v4 Some, IR None.
    return b"midnight:verifier-key[v8]:" + data[3:-1]


def verifier_k(key):
    """Decode only the v8 KZG key header, not the curve commitments."""
    tag = b"midnight:verifier-key[v8]:"
    if not key.startswith(tag) or len(key) < len(tag) + 2:
        raise ValueError("unsupported verifier key encoding")
    body = key[len(tag):]
    # The raw bytes are a SCALE-length vector. This fixture uses mode 1.
    if body[0] & 3 != 1 or int.from_bytes(body[:2], "little") >> 2 != len(body) - 2:
        raise ValueError("unsupported verifier key vector length")
    raw = body[2:]
    # Four accumulator bytes, PCS identifier (KZG=0), architecture v4.
    if raw[4:9] != b"\x00\x04\x00\x00\x00":
        raise ValueError("unsupported key architecture")
    # Bincode v4 architecture: thirteen booleans, two u8s, Option<u8>.
    arch = raw[9:25]
    if len(arch) != 16 or any(x not in (0, 1) for x in arch[:13]) or arch[15] not in (0, 1):
        raise ValueError("unsupported architecture bytes")
    offset = 25 + arch[15]
    if len(raw) <= offset + 6 or raw[offset + 5] != 3:
        raise ValueError("unsupported inner key version")
    k = raw[offset]
    if raw[offset + 6] != k or not 1 <= k <= 32:
        raise ValueError("verifier key circuit size mismatch")
    return k


def read_reference(root, manifest_path, bundle_key=None):
    raw = manifest_path.read_bytes()
    manifest = json.loads(raw)
    entries = {}
    for entry in manifest["entries"]:
        if entry["role"] in entries:
            raise ValueError("duplicate manifest role")
        entries[entry["role"]] = entry["sha256"]
    fixtures = root / FIXTURES
    states = json.loads((fixtures / "states.json").read_text())
    expected = {}
    for name in ("deployment", "call"):
        blob = (fixtures / (name + ".bin")).read_bytes()
        sha = digest(blob)
        if sha != states[name + "Sha256"] or len(blob) != states["stateBytes"]:
            raise ValueError("fixture digest or bytes mismatch: " + name)
        expected[name] = (len(blob), sha, scalar_cell(blob))
    # The checked-in state contains the public key. Reuse that key as
    # bundle evidence only if its complete tagged digest matches the manifest.
    key = (bundle_key.read_bytes() if bundle_key else
           state_verifier_key((fixtures / "deployment.bin").read_bytes()))
    bundle_k = MISSING
    if digest(key) == entries["verifierKey"]:
        bundle_k = verifier_k(key)
    elif bundle_key:
        raise ValueError("supplied bundle verifier key digest differs")
    releases = json.loads((root / "midnight-releases.json").read_text())
    node = next(r for r in releases["releases"] if r["name"] == "node")
    image = "midnightntwrk/midnight-node@" + node["images"]["midnightntwrk/midnight-node"]
    chain = (root / "scripts/development_chain.py").read_text()
    genesis = re.search(r'^GENESIS = "([0-9a-f]{64})"$', chain, re.MULTILINE)
    if not genesis:
        raise ValueError("missing development genesis pin")
    return {
        "image": image, "genesis": genesis.group(1),
        "manifest": digest(raw), "circuit": entries["circuit"],
        "key": entries["verifierKey"], "impact": entries["plan"],
        "compiler": manifest["compiler"]["sourceDigest"],
        "profile": manifest["profile"], "bundleK": bundle_k,
        "states": expected, "fixtureManifest": states["manifestSha256"],
        "fixtureCircuit": states["circuitSha256"], "fixtureKey": states["verifierKeySha256"],
    }


def lookup(record, path):
    node = record
    for part in path.split("."):
        if not isinstance(node, dict) or part not in node:
            return MISSING
        node = node[part]
    return node


def number(x):
    if type(x) is int and x >= 0:
        return x
    if isinstance(x, str) and x.isascii() and x.isdecimal():
        return int(x)
    raise ValueError("expected nonnegative integer")


def hash_value(x):
    return isinstance(x, str) and HEX.fullmatch(x) is not None


def read(record, refs):
    results = {}

    def check(name, paths, condition):
        values = [lookup(record, path) for path in paths]
        missing = [path for path, value in zip(paths, values) if value is MISSING]
        if missing:
            results[name] = ("unconfirmed", "missing: " + ", ".join(missing))
            return
        try:
            ok = condition(*values)
        except (TypeError, ValueError, KeyError):
            ok = False
        results[name] = ("shown" if ok else "contradicted", ", ".join(paths))

    def absent(name, fields):
        results[name] = ("unconfirmed", "new record needs: " + ", ".join(fields))

    def same(name, paths):
        check(name, paths, lambda *xs: all(hash_value(x) for x in xs) and len(set(xs)) == 1)

    def equals(name, path, wanted):
        check(name, [path], lambda x: type(x) is type(wanted) and x == wanted)

    # Circuit size: manifest k must be independently present; agreeing host
    # reports alone cannot establish a bundle's proving-domain size.
    check("reported circuit sizes agree", ["k", "rust.k", "browserResult.k"],
          lambda *xs: all(type(x) is int and x > 0 for x in xs) and len(set(xs)) == 1)
    if refs["bundleK"] is MISSING:
        absent("circuit size from bundle", ["bundle verifier key bytes matching manifest.verifierKey"])
    else:
        check("circuit size from bundle", ["k", "rust.k", "browserResult.k"],
              lambda *xs: all(type(x) is int and x == refs["bundleK"] for x in xs))
    equals("target node image", "nodeImage", refs["image"])
    equals("Rust development genesis", "rust.genesis", refs["genesis"])
    equals("Chrome development genesis", "browserClientGenesis", refs["genesis"])
    equals("issue", "issue", 1657)
    equals("Rust operation", "rust.entrypoint", "TypedWitness.ScalarWitness.claim")
    equals("Chrome operation", "browserResult.entrypoint", "claim")
    for path, wanted in (("bundleManifestSha256", refs["manifest"]),
                         ("bundleCircuitSha256", refs["circuit"]),
                         ("bundleVerifierKeySha256", refs["key"]),
                         ("bundleImpactSha256", refs["impact"]),
                         ("compilerDigest", refs["compiler"])):
        equals("reference " + path, path, wanted)
    same("one named bundle", ["bundleManifestSha256", "rust.manifestSha256",
                              "browserResult.manifestSha256"])
    same("Rust circuit identity", ["bundleCircuitSha256", "rust.circuitSha256"])
    same("Rust plan identity", ["bundleImpactSha256", "rust.impactSha256"])
    same("Rust compiler identity", ["compilerDigest", "rust.compilerDigest"])
    same("one named parameters file", ["proofParametersSha256", "rust.parametersSha256",
                                       "browserResult.parametersSha256"])
    same("one named ledger", ["rust.genesis", "browserClientGenesis"])
    for host in ("rust", "browserResult"):
        equals(host + " profile", host + ".profile", refs["profile"])
    # The key and circuit are named by the manifest, but direct identities
    # from each host would strengthen the actual bytes-used claim.
    for host, field, expected in (
        ("rust", "verifierKeySha256", refs["key"]),
        ("browserResult", "verifierKeySha256", refs["key"]),
        ("browserResult", "circuitSha256", refs["circuit"]),
    ):
        equals(host + " directly reported " + field, host + "." + field, expected)

    host_paths = {"rust": "rust", "browser": "browserResult.localnet"}
    rows = []
    for host, prefix in host_paths.items():
        for phase, row_name, event in (("deployment", "deployment", "Deploy"),
                                       ("call", "receipt", "Call")):
            row = prefix + "." + row_name
            rows.append(row)
            size, sha, _ = refs["states"][phase]
            equals(row + " event", row + ".event", event)
            for field in ("contractAddress", "transactionId", "extrinsicHash", "intentId", "blockHash"):
                check(row + " " + field, [row + "." + field], hash_value)
            check(row + " extrinsic index", [row + ".extrinsicIndex"],
                  lambda x: type(x) is int and x >= 0)
            check(row + " finalized block", [row + ".blockHash", row + ".finalizedHash"],
                  lambda a, b: hash_value(a) and a == b)
            check(row + " finalized height", [row + ".height", row + ".finalizedHeight"],
                  lambda a, b: number(a) <= number(b))
            node = "nodeTransactions." + host + "." + phase
            equals(node + " event", node + ".event", "Contract" + event)
            equals(node + " outcome", node + ".outcome", "TxApplied")
            for field in ("transactionId", "contractAddress", "blockHash", "extrinsicHash"):
                same(node + " " + field + " matches receipt", [node + "." + field, row + "." + field])
            for field, other in (("height", "height"), ("extrinsicIndex", "extrinsicIndex"),
                                 ("stateBytes", "contractStateBytes")):
                check(node + " " + field + " matches receipt", [node + "." + field, row + "." + other],
                      lambda a, b: number(a) == number(b))
            same(node + " state digest matches receipt", [node + ".stateSha256", row + ".contractStateSha256"])
            for p in (row + ".contractStateBytes", "nodeStates." + host + "." + phase + ".bytes"):
                equals(p + " matches fixture", p, size)
            for p in (row + ".contractStateSha256", "nodeStates." + host + "." + phase + ".sha256"):
                equals(p + " matches fixture", p, sha)

        deploy, call = prefix + ".deployment", prefix + ".receipt"
        same(host + " one contract", [deploy + ".contractAddress", call + ".contractAddress"])
        check(host + " deployment precedes call", [deploy + ".finalizedHeight", call + ".height"],
              lambda a, b: number(a) < number(b))

    check("separate host contracts", ["rust.deployment.contractAddress",
                                     "browserResult.localnet.deployment.contractAddress"],
          lambda a, b: hash_value(a) and hash_value(b) and a != b)
    for field in ("transactionId", "extrinsicHash", "intentId"):
        check("distinct " + field + " across four rows", [p + "." + field for p in rows],
              lambda *xs: all(hash_value(x) for x in xs) and len(set(xs)) == 4)

    for phase in ("deployment", "call"):
        # Use both hosts, not just the Rust row twice.
        same("matching host " + phase + " states",
             ["nodeStates.rust." + phase + ".sha256", "nodeStates.browser." + phase + ".sha256"])
    end_size, end_sha, end_value = refs["states"]["call"]
    # Both historical fixture and supplied manifest must name the same
    # circuit/key, while their manifest digests may legitimately differ.
    equals("fixture circuit identity", "bundleCircuitSha256", refs["fixtureCircuit"])
    equals("fixture key identity", "bundleVerifierKeySha256", refs["fixtureKey"])
    equals("Rust exact state digest", "rust.exactState.sha256", end_sha)
    equals("Rust exact state length", "rust.exactState.bytes", end_size)
    check("Rust private value matches decoded cell", ["rust.privateValue"], lambda x: number(x) == end_value)
    check("Rust result matches decoded cell", ["rust.sourceResult"], lambda x: number(x) == end_value)
    check("Chrome result matches decoded cell", ["browserResult.result"], lambda x: number(x) == end_value)

    # Booleans are declarations only. Require observable refusal outcomes and
    # explicit counters and identities; future records can provide these.
    for host, prefix in host_paths.items():
        for suffix, wanted in (("approval.brokerDecision", "approve"),
                               ("approval.declinedDecision", "deny"),
                               ("approval.declinedBroadcasts", 0),
                               ("approval.privateCommitsBeforeFinality", 0)):
            equals(host + " " + suffix, prefix + "." + suffix, wanted)
    check("Rust approval request identifies attempt and contract",
          ["rust.approvalRequest.attemptId", "rust.approvalRequest.contractAddress", "rust.receipt.contractAddress"],
          lambda a, b, c: hash_value(a) and hash_value(b) and a != b and b == c)
    equals("Chrome altered state refusal reason", "browserResult.localnet.alteredStateRefusal.reason",
           "finalized-state-mismatch")
    equals("Chrome altered state refusal commits", "browserResult.localnet.alteredStateRefusal.privateCommits", 0)
    same("Rust recovered transaction", ["rust.recovery.submittedSha256", "rust.recovery.recoveredSha256",
                                        "rust.receipt.transactionId"])
    equals("Rust one broadcast", "rust.recovery.broadcasts", 1)
    equals("Rust one private update", "rust.privateCommits", 1)
    equals("Rust lost-ack boundary", "rust.recovery.boundary", "clientDroppedBeforeSubmitAck")
    equals("Rust restart journal reload count", "rust.recovery.journalReloadCount", 1)
    same("Chrome recovered transaction", ["browserResult.localnet.submittedSha256",
                                         "browserResult.localnet.recoveredSha256",
                                         "browserResult.localnet.receipt.transactionId"])
    equals("Chrome one broadcast (reported single worker)", "browserResult.localnet.broadcasts", 1)
    equals("Chrome one private update (reported single worker)", "browserResult.localnet.privateCommits", 1)
    check("Chrome restart worker identities", ["browserResult.workerBeforeRestart", "browserResult.workerAfterRestart"],
          lambda a, b: isinstance(a, str) and isinstance(b, str) and bool(a and b) and a != b)
    # Separate concurrent-worker evidence; do not let the earlier single
    # worker totals stand in for a two-worker race.
    # Additional claims are named explicitly as reports, not proof of refusal.
    # A false declaration contradicts the report; a true declaration cannot
    # replace the missing count, identities and observation fields above.
    for path in ("rust.approvalDenied", "rust.recovery.journalReloaded",
                 "rust.privateCommitAfterFinality", "browserResult.passed",
                 "browserResult.workerRestarted", "browserResult.localnet.approvalDenied",
                 "browserResult.localnet.alteredStateRefused", "browserResult.localnet.pendingBeforeRestart",
                 "browserResult.localnet.recoveredWithoutReproof", "browserResult.localnet.exactState"):
        value = lookup(record, path)
        results["declaration only: " + path] = (
            "unconfirmed" if value is MISSING or value is True else "contradicted",
            path + (" (absent)" if value is MISSING else " (boolean declaration only)"))
    p = "browserResult.twoWorkers"
    check("two distinct Chrome workers", [p + ".workerIds"],
          lambda x: isinstance(x, list) and len(x) == 2 and
          all(isinstance(y, str) and bool(y) for y in x) and len(set(x)) == 2)
    equals("two workers one broadcast", p + ".broadcasts", 1)
    equals("two workers one private update", p + ".privateCommits", 1)
    same("two workers unchanged sealed bytes", [p + ".sealedBeforeSha256", p + ".sealedAfterSha256"])
    check("stale writer refused", [p + ".staleWriter.status", p + ".staleWriter.reason",
                                  p + ".staleWriter.expectedRevision", p + ".staleWriter.actualRevision"],
          lambda s, r, a, b: s == "refused" and r == "stale-revision" and
          isinstance(a, str) and isinstance(b, str) and bool(a and b) and a != b)
    same("cached recovery is submitted call", [p + ".submittedSha256", p + ".cachedSha256",
                                              "browserResult.localnet.receipt.transactionId"])
    equals("cached recovery no second broadcast", p + ".cachedBroadcasts", 0)
    equals("cached recovery no second private update", p + ".cachedPrivateCommits", 0)
    return results


def status(results):
    """A declaration alone never confirms a demand, so it must not block a complete record."""
    demands = {value[0] for name, value in results.items() if not name.startswith("declaration only: ")}
    if "contradicted" in {value[0] for value in results.values()}:
        return 1
    return 2 if "unconfirmed" in demands else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path, nargs="?", default=ROOT / RECORD)
    parser.add_argument("--manifest", type=Path, default=ROOT / MANIFEST)
    parser.add_argument("--bundle-key", type=Path, help="optional public verifier matching new manifest")
    args = parser.parse_args()
    try:
        refs = read_reference(ROOT, args.manifest, args.bundle_key)
        record = json.loads(args.record.read_text(), object_pairs_hook=unique)
        results = read(record, refs)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print("cannot read evidence:", exc)
        return 1
    print("decoded deployment/call cells:", refs["states"]["deployment"][2], refs["states"]["call"][2])
    for name, (verdict, reason) in results.items():
        print(f"{verdict}: {name}: {reason}")
    totals = {v: sum(x[0] == v for x in results.values())
              for v in ("shown", "contradicted", "unconfirmed")}
    print(json.dumps(totals, sort_keys=True))
    return status(results)


if __name__ == "__main__":
    raise SystemExit(main())
