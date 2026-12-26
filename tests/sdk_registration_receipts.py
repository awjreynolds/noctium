"""Give the SDK registration checks a current receipt that names its run, for the tests."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
NAMED = runpy.run_path(str(ROOT / "scripts/proofs/sdk_named_readback.py"))
RUN = {"commit": "1" * 40, "compilerDigest": "2" * 64, "targetProfile": NAMED["target_profile"](ROOT)}
LATER = {**RUN, "commit": "3" * 40}
MALFORMED = {
    "commit": (None, 1, "", "uncommitted", "1" * 39, "1" * 41, "G" * 40, "1" * 40 + "\n"),
    "compilerDigest": (None, 1, "", "uncommitted", "2" * 63, "2" * 65, "G" * 64),
    "targetProfile": (None, {}, {**RUN["targetProfile"], "sha256": "0" * 64}),
}


def name_as_current(test, checker, raw):
    """Make these bytes the current receipt under their own digest."""
    path = Path(test.enterContext(tempfile.TemporaryDirectory())).resolve() / "current.json"
    path.write_bytes(raw)
    test.enterContext(patch.dict(checker["replay"].__globals__, REPLAY_RECEIPT=str(path),
                                 REPLAY_RECEIPT_SHA256=hashlib.sha256(raw).hexdigest()))
    return path


def leaves(value, path=()):
    if isinstance(value, dict):
        for key, item in value.items():
            yield from leaves(item, (*path, key))
    else:
        yield path, value


def faults(receipt):
    """Yield each path of a receipt with one changed value there."""
    for path, value in leaves(receipt):
        changes = ["0" * 64 if isinstance(value, str) else value + 1]
        changes += [bool(value)] if type(value) is int else []
        for change in changes:
            result = copy.deepcopy(receipt)
            parent = result
            for key in path[:-1]:
                parent = parent[key]
            parent[path[-1]] = change
            yield path, NAMED["render"](result)


def bad_runs(receipt):
    """Yield each run field with the receipt that misses it or holds a malformed value."""
    for key, values in MALFORMED.items():
        yield key, NAMED["render"]({name: item for name, item in receipt.items() if name != key})
        for value in values:
            yield key, NAMED["render"]({**receipt, key: value})


def later(raw, **fields):
    """Return the receipt of a later run."""
    return NAMED["render"]({**json.loads(raw), **LATER, **fields})
