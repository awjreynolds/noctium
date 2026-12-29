import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
SCALAR = runpy.run_path(str(ROOT / "sdk/typescript/test/prepare-qualification.py"))["SCALAR"]


def scalar_source(root, bundle):
    data = (root / SCALAR.source).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    path = "source/" + SCALAR.source
    expected = dict(role="source", name=SCALAR.source, path=path, size=len(data), sha256=digest)
    entries = json.loads((bundle / "manifest.json").read_bytes())["entries"]
    if [entry for entry in entries if entry.get("role") == "source"] != [expected] or (bundle / path).read_bytes() != data:
        raise ValueError("scalar bundle source differs from " + SCALAR.source)
    return digest
