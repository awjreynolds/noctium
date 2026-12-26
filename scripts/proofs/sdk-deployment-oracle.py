"""Encode the public ConstructorPreflight deployment from its UInt16 seed.

The layout is read from the pinned ledger source and shares no code with the runtime or the SDK.
A storage node is a pair of its own data and its child nodes.
"""

from collections import Counter
from hashlib import sha256

DEPLOY_TAG = b"midnight:contract-deploy[v7]:"
VERIFIER_TAG = b"midnight:verifier-key[v8]:"
ENTRYPOINT = b"inspect"
NONCE = b"\x01" * 32
EMPTY_MAP = (b"\x00", ())
PROBE = b"\xff" * 1024


def compact(value):
    """Encode a length, size or index below 16384 in SCALE compact mode."""
    if value < 64:
        return bytes([value << 2])
    return (value << 2 | 1).to_bytes(2, "little")


def vector(data):
    return compact(len(data)) + data


def cell(value, width):
    """Hold one integer aligned to `width` bytes, with a single byte below 32 in the header."""
    atom = value.to_bytes(width, "little").rstrip(b"\0")
    if len(atom) != 1 or atom[0] >= 32:
        atom = bytes([0x40 | len(atom)]) + atom
    return b"\x01", ((atom + bytes([width]), ()),)


def leaf(value):
    return b"\x01" + compact(1), (value,)


def extension(path, child):
    """Put one leaf below a path of at most 255 nibbles, written as hexadecimal digits."""
    packed = bytes.fromhex(path + "0" * (len(path) % 2))
    return b"\x03" + compact(1) + bytes([len(path)]) + vector(packed), (child,)


def array(first, second):
    """Hold two state values: index 0 has the empty path and index 1 the path 1."""
    root = b"\x04" + compact(2), (first, extension("1", leaf(second)))
    return b"\x03", (root,)


def direct_key(node):
    """Name a node below the small object limit by its whole content."""
    data, children = node
    return b"\x01" + vector(data) + compact(len(children)) + b"".join(map(direct_key, children))


def sorted_nodes(root):
    """List every distinct node once, children before parents, in the order of the ledger."""
    incoming, seen, frontier = Counter(), set(), [root]
    while frontier:
        node = frontier.pop()
        if node not in seen:
            seen.add(node)
            incoming.update(node[1])
            frontier.extend(node[1])
    order, ready = [], [root]
    while ready:
        node = ready.pop()
        order.append(node)
        for child in node[1]:
            incoming[child] -= 1
            if not incoming[child]:
                ready.append(child)
    return order[::-1]


def expected_deploy(seed: int, verifier: bytes) -> bytes:
    """Encode one tagged deploy action with the raw verifier key of its only entrypoint."""
    if not 0 <= seed <= 65535:
        raise ValueError("Deployment seed is outside UInt16")
    state = array(cell(seed, 2), cell(0, 1))
    charged_keys = extension(direct_key(state).hex(), leaf((b"", (state,))))

    name = vector(ENTRYPOINT)
    operation = b"\x00\x00\x01" + vector(verifier) + b"\x00"
    entry = b"", ((name, ()), (operation, ()))
    operations = extension(sha256(name).hexdigest(), leaf(entry))

    state_data, state_children = state
    authority = compact(0) + compact(1) + compact(0)
    root = (state_data + authority + NONCE,
            (*state_children, EMPTY_MAP, charged_keys, operations, EMPTY_MAP))

    nodes = sorted_nodes(root)
    index = {node: position for position, node in enumerate(nodes)}
    return DEPLOY_TAG + compact(len(nodes)) + b"".join(
        compact(len(children)) + b"".join(compact(index[child]) for child in children) + vector(data)
        for data, children in nodes
    )


def fixture_verifier(zero: bytes, digest: str) -> bytes:
    """Read the raw verifier key from the zero-seed deployment and compare its tagged digest."""
    probe = expected_deploy(0, PROBE)
    start = probe.index(PROBE)
    verifier = zero[start:start + len(PROBE) + len(zero) - len(probe)]
    if sha256(VERIFIER_TAG + vector(verifier)).hexdigest() != digest:
        raise ValueError("Zero-seed deployment has another verifier key or another layout before it")
    return verifier
