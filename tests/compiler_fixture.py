"""Supply a small module inventory to offline receipt tests which run without Lake."""
from unittest.mock import patch


def inputs(root, files, contracts, staged=()):
    if not contracts or not contracts.union(staged) <= files.keys():
        raise ValueError(f"missing fixture contracts {contracts}")
    return {"NoctiumMain.lean", "Noctium.lean", "lakefile.lean", "lake-manifest.json", "lean-toolchain"}, []


def inventory(identity):
    return patch.dict(identity["compiler_digest"].__globals__, emission_inputs=inputs)


def digest(identity, root):
    with inventory(identity):
        return identity["compiler_digest"](root, "HEAD", "contracts/WitnessSource.lean")
