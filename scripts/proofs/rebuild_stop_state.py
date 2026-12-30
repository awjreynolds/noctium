"""Independent, limited serializer of the small charged-contract-state subset.

Source: midnight-ledger e95ea686c5c586be7607af360b24f8e296cf6114.
No dependency on Noctium's runtime, or on a ledger executable.
"""
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
STATE_TAG = b"midnight:contract-state[v9]:"
KEY_TAG = b"midnight:verifier-key[v8]:"
KEY_SHA = "248de60d9b22ddd4eca92640cf613fc586104962123068f7e6ceb3cff6d03d91"
A = bytes.fromhex("0fcc04ec5f1555c6affe25888d6e5b7aefd4e77f21cf1591e21556ebb08a1b65")
B = bytes.fromhex("62092b733c74546274a062ad3b6a511408cf3a2a413139098bba59d0ec66de30")
BEFORE = "3bcdb3e86b17b7266e219ead0e4a934c4e8ca31b788c4f50f8310602194c2791"
AFTER = "835d641f0208a6d0fa386208e3439a200cf274c484f072c1cf7138f09b630948"


def sha(data):
    return hashlib.sha256(data).digest()


def scale(n):
    """SCALE unsigned integer, serialize/src/util.rs."""
    if not 0 <= n < 2**128:
        raise ValueError("unsigned integer out of range")
    if n < 2**6:
        return bytes([n << 2])
    if n < 2**14:
        return ((n << 2) | 1).to_bytes(2, "little")
    if n < 2**30:
        return ((n << 2) | 2).to_bytes(4, "little")
    length = (n.bit_length() + 7) // 8
    return bytes([((length - 4) << 2) | 3]) + n.to_bytes(length, "little")


def vec(data):
    return scale(len(data)) + data


@dataclass(frozen=True)
class Node:
    data: bytes
    children: tuple = ()

    def digest(self):
        return sha(len(self.data).to_bytes(4, "little") + self.data +
                   b"".join(x.digest() for x in self.children))

    def direct(self):
        return 2 + len(self.data) + sum(len(c.arena_key()) for c in self.children) <= 1024

    def arena_key(self):
        if not self.direct():
            return b"\0" + self.digest()
        return b"\1" + vec(self.data) + scale(len(self.children)) + b"".join(
            c.arena_key() for c in self.children)


def wire(root):
    """Kahn LIFO traversal, index reversal; arena.rs:1882-1965."""
    objects = {}
    incoming = Counter()
    work = [root]
    while work:
        n = work.pop()
        h = n.digest()
        if h in objects:
            continue
        objects[h] = n
        for c in n.children:
            incoming[c.digest()] += 1
            work.append(c)
    frontier = [root.digest()]
    order = []
    while frontier:
        h = frontier.pop()
        order.append(h)
        for c in objects[h].children:
            ch = c.digest()
            incoming[ch] -= 1
            if incoming[ch] == 0:
                frontier.append(ch)
    order.reverse()
    indices = {h: i for i, h in enumerate(order)}
    return STATE_TAG + scale(len(order)) + b"".join(
        scale(len(objects[h].children)) +
        b"".join(scale(indices[c.digest()]) for c in objects[h].children) +
        vec(objects[h].data) for h in order)


def nibbles(raw):
    return tuple(x for b in raw for x in (b >> 4, b & 15))


def compress(path):
    return bytes((path[i] << 4) | (path[i+1] if i+1 < len(path) else 0)
                 for i in range(0, len(path), 2))


def extend(path, count, child):
    # Canonical extension chunks are at most 255 nibbles; the bottom can be short.
    for start in reversed(range(0, len(path), 255)):
        piece = path[start:start+255]
        child = Node(b"\3" + scale(count) + bytes([len(piece)]) + vec(compress(piece)), (child,))
    return child


def trie(entries):
    """Canonical Patricia trie from distinct (nibble-path, value) pairs."""
    if not entries:
        return Node(b"\0")
    if len({p for p, _ in entries}) != len(entries):
        raise ValueError("duplicate trie path")
    count = len(entries)
    if count == 1:
        path, value = entries[0]
        return extend(path, 1, Node(b"\1" + scale(1), (value,)))
    root_value = [v for p, v in entries if not p]
    if root_value:
        return Node(b"\4" + scale(count),
                    (root_value[0], trie([(p, v) for p, v in entries if p])))
    start = entries[0][0]
    prefix = 0
    while prefix < len(start) and all(len(p) > prefix and p[prefix] == start[prefix] for p, _ in entries):
        prefix += 1
    if prefix:
        return extend(start[:prefix], count, trie([(p[prefix:], v) for p, v in entries]))
    return Node(b"\2" + scale(count), tuple(
        trie([(p[1:], v) for p, v in entries if p[0] == i]) for i in range(16)))


def flag(n, flags=0):
    """FAB flagged integer, base-crypto/src/fab/serialize.rs:26-57."""
    if n < 32:
        return bytes([flags | n])
    if n < 4096:
        return bytes([flags | 32 | (n & 31), n >> 5])
    if n < 2**19:
        return bytes([flags | 32 | (n & 31), 128 | ((n >> 5) & 127), n >> 12])
    raise ValueError("FAB length out of range")


def cell(value, length):
    if len(value) > length:
        raise ValueError("value exceeds alignment")
    value = value.rstrip(b"\0")
    atom = flag(value[0]) if len(value) == 1 and value[0] < 32 else flag(len(value), 64) + value
    return Node(b"\1", (Node(atom + flag(length)),))


def array(values):
    pairs = []
    for i, value in enumerate(values):
        path = tuple(int(x, 16) for x in format(i, "x")) if i else ()
        pairs.append((path, value))
    return Node(b"\3", (trie(pairs),))


def charged(state):
    # Small direct state: one zero-reference root, no by-reference descendants.
    # rcmap.rs:148-209, delta_tracking/mod.rs:155-236.
    def all_direct(node):
        return node.direct() and all(all_direct(c) for c in node.children)
    if not all_direct(state):
        raise ValueError("unsupported charged state with by-reference descendants")
    rc0 = trie([(nibbles(state.arena_key()), Node(b"", (state,)))])
    return Node(b"\0"), rc0


def hashed_map(items):
    return trie([(nibbles(sha(key)), Node(b"", (Node(key), Node(value))))
                 for key, value in items])


def contract(values, verifier, operation=b"stop", threshold=1, owners=(),
             additional_operations=(), balances=()):
    if not verifier.startswith(KEY_TAG) or len(verifier) <= len(KEY_TAG):
        raise ValueError("invalid tagged verifier")
    state = array(values)
    rc1, rc0 = charged(state)
    # Operation has v2/v3 absent, v4 present, IR absent.
    payload = b"\0\0\1" + verifier[len(KEY_TAG):] + b"\0"
    ops = hashed_map([(vec(operation), payload)] +
                     [(vec(name), payload) for name in additional_operations])
    authority = scale(len(owners)) + b"".join(owners) + scale(threshold) + scale(0)
    balance = hashed_map([(token, scale(value)) for token, value in balances])
    # Composite storable in-lines StateValue's discriminant and authority.
    return wire(Node(state.data + authority, state.children + (rc1, rc0, ops, balance)))


def stop(verifier, a=A, b=B, stopped=False, **options):
    if len(a) != 32 or len(b) != 32 or not isinstance(stopped, bool):
        raise ValueError("expected Bytes32 fingerprints and boolean")
    return contract([cell(a, 32), cell(b, 32), cell(bytes([int(stopped)]), 1)],
                    verifier, **options)


class Reader:
    def __init__(self, data):
        self.data, self.offset = data, 0

    def take(self, n):
        out = self.data[self.offset:self.offset+n]
        if len(out) != n:
            raise ValueError("truncated state")
        self.offset += n
        return out

    def uint(self):
        first = self.take(1)
        mode = first[0] & 3
        if mode == 3:
            raw = first + self.take((first[0] >> 2) + 4)
            value = int.from_bytes(raw[1:], "little")
        else:
            raw = first + self.take((1, 2, 4)[mode] - 1)
            value = int.from_bytes(raw, "little") >> 2
        if scale(value) != raw:
            raise ValueError("noncanonical SCALE")
        return value

    def node_list(self):
        if self.take(len(STATE_TAG)) != STATE_TAG:
            raise ValueError("unexpected state tag")
        nodes = []
        for _ in range(self.uint()):
            children = []
            for _ in range(self.uint()):
                index = self.uint()
                if index >= len(nodes):
                    raise ValueError("forward or missing child")
                children.append(nodes[index])
            nodes.append(Node(self.take(self.uint()), tuple(children)))
        if self.offset != len(self.data) or not nodes:
            raise ValueError("trailing bytes or empty state")
        return nodes


def scalar_key(path, expected_sha):
    """Extract only the tagged verifier key from the real scalar fixture."""
    nodes = Reader(path.read_bytes()).node_list()
    candidates = [KEY_TAG + n.data[3:-1] for n in nodes if
                  n.data.startswith(b"\0\0\1") and n.data.endswith(b"\0")]
    verified = [v for v in candidates if sha(v).hex() == expected_sha]
    if len(verified) != 1:
        raise ValueError("scalar verifier key missing or ambiguous")
    return verified[0]


def require_digest(raw, expected):
    actual = sha(raw).hex()
    if actual != expected:
        raise ValueError(f"state digest differs: {actual} != {expected}")
    return actual


def results():
    fixture = ROOT / "tests/fixtures/scalar-witness"
    manifest = json.loads((fixture / "states.json").read_text())
    key = scalar_key(fixture / "deployment.bin", manifest["verifierKeySha256"])
    known = {}
    for filename, value, digest_field in (("deployment", 0, "deploymentSha256"),
                                            ("call", 14, "callSha256"),
                                            ("second-call", 18, "secondCallSha256")):
        raw = (fixture / (filename + ".bin")).read_bytes()
        actual = contract([cell(bytes([value]), 1)], key, operation=b"claim")
        known[filename] = {"value": value, "matches": raw == actual,
                           "actualSha256": sha(actual).hex(),
                           "expectedSha256": manifest[digest_field]}
    verifier = (ROOT / "tests/fixtures/stop-state/verifier-key.bin").read_bytes()
    if sha(verifier).hex() != KEY_SHA:
        raise ValueError("wrong stop verifier digest")
    runs = {}
    for name, stopped, expected in (("before", False, BEFORE), ("after", True, AFTER)):
        raw = stop(verifier, stopped=stopped)
        runs[name] = {"stopped": stopped, "bytes": len(raw),
                      "actualSha256": sha(raw).hex(), "expectedSha256": expected,
                      "matches": sha(raw).hex() == expected}
    return {"known": known, "stop": runs}


def main():
    record = results()
    print(json.dumps(record, indent=2))
    return 0 if all(r["matches"] and r["actualSha256"] == r["expectedSha256"]
                    for group in record.values() for r in group.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
