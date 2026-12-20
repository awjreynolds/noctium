"""Reconstruct the public ConstructorPreflight deployment from its UInt16 seed."""

from functools import lru_cache
from hashlib import sha256

TAG = b"midnight:contract-deploy[v6]:"
ZERO_FIELD = b"\x40\x41"
CELL = b"\x01"
ARRAY = b"\x03"
ARRAY_ROOT = b"\x04\x08"
SIZE_ONE_LEAF = b"\x01\x04"
SECOND_INDEX_EXTENSION = bytes.fromhex("0304010410")


def compact(value):
    """Encode a fixture length or child index in SCALE compact mode."""
    if value < 64:
        return bytes([value << 2])
    return ((value << 2) | 1).to_bytes(2, "little")


def vector(data):
    return compact(len(data)) + data


def direct(data, *children):
    # ArenaKey::Direct holds a vector of data bytes and a vector of child keys.
    return b"\x01" + vector(data) + compact(len(children)) + b"".join(children)


def field(seed):
    # In base-crypto/src/fab/serialize.rs, ValueAtom embeds 1..31 in the header. Other values
    # carry a byte count and normalized little-endian bytes. 0x41 is Field alignment.
    if 0 < seed < 32:
        return bytes([seed, 0x41])
    value = seed.to_bytes(2, "little").rstrip(b"\0")
    return bytes([0x40 | len(value)]) + value + b"\x41"


@lru_cache(maxsize=1)
def fixture_operation(zero):
    # Pin the two opaque operation-map nodes from the zero-seed deployment.
    # Their payloads depend only on the verifier key and the entrypoint name.
    if len(zero) != 1553 or not zero.startswith(TAG):
        raise ValueError("Invalid zero-seed deployment fixture")
    operation = zero[129:1459]
    extension = zero[1471:1507]
    if (sha256(operation).hexdigest()
            != "949078aee690842e208706e5f1a23a6c83af93ab31f5bba3f0c4de133fb2d94e"
            or sha256(extension).hexdigest()
            != "64a1afa289a5b8fa2da0963ba767d5b7d82b25b2c7eaeb624dfa5f1a46d9ffe7"):
        raise ValueError("Invalid operation map in zero-seed deployment fixture")
    return operation, extension


def expected_deploy(seed: int, zero: bytes) -> bytes:
    """Encode one tagged action using only the pinned operation-map payloads."""
    if not 0 <= seed <= 65535:
        raise ValueError("Deployment seed is outside UInt16")
    operation, operation_extension = fixture_operation(zero)
    seed_field = field(seed)

    # ChargedState records the initial array as an inline key in the RcMap.
    # An extension serializes its annotation, nibble count and packed key bytes.
    zero_cell = direct(CELL, direct(ZERO_FIELD))
    second_index = direct(SECOND_INDEX_EXTENSION, direct(SIZE_ONE_LEAF, zero_cell))
    state = direct(ARRAY, direct(ARRAY_ROOT, direct(CELL, direct(seed_field)), second_index))
    charged_extension = b"\x03\x04" + bytes([2 * len(state)]) + vector(state)

    # ContractDeploy uses TopoSortedNodes from storage-core/src/arena.rs. With a
    # zero seed both cells share the zero field and cell nodes. A nonzero seed
    # adds its field and cell at the front, shifting the remaining indices.
    nodes = []

    def add(data, *children):
        nodes.append((children, data))
        return len(nodes) - 1

    first_cell = add(CELL, add(seed_field)) if seed else None
    second_cell = add(CELL, add(ZERO_FIELD))
    second_leaf = add(SIZE_ONE_LEAF, second_cell)
    second_extension = add(SECOND_INDEX_EXTENSION, second_leaf)
    array_root = add(ARRAY_ROOT, second_cell if first_cell is None else first_cell,
                     second_extension)
    array = add(ARRAY, array_root)
    charged_key = add(b"", array)
    charged_leaf = add(b"\x01\x04", charged_key)
    charged = add(charged_extension, charged_leaf)
    entrypoint = add(b"\x1cinspect")
    verifier_operation = add(operation)
    operation_entry = add(b"", entrypoint, verifier_operation)
    operation_leaf = add(b"\x01\x04", operation_entry)
    operations = add(operation_extension, operation_leaf)
    empty = add(b"\x00")
    # Unchanged contract-state fields followed by the fixture's fixed nonce.
    add(bytes.fromhex("03000400") + b"\x01" * 32, array_root, empty, charged, operations, empty)

    return TAG + compact(len(nodes)) + b"".join(
        compact(len(children)) + b"".join(map(compact, children)) + vector(data)
        for children, data in nodes
    )
