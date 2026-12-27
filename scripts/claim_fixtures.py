import hashlib
import json
from pathlib import Path

from record_pins import ROOT, claim_pins, digests, unique, save


def entry(path, data):
    return dict(name=path, path="schema/" + path, role="abi", size=len(data),
                sha256=hashlib.sha256(data).hexdigest())


def write(root=ROOT):
    directory = root / "tests/fixtures/claim-manifests"
    raw = (directory / "deployment.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != claim_pins(root)["nativeManifest"]:
        raise ValueError("unverified deployment manifest")
    manifest = json.loads(raw, object_pairs_hook=unique)
    schema = (json.dumps(dict(abiVersion=1, profile=manifest["profile"]), indent=2) + "\n").encode()
    abi, = [row for row in manifest["entries"] if row["role"] == "abi"]
    if abi != entry("abi.schema.json", schema):
        raise ValueError("deployment ABI schema mismatch")
    abi.update(entry("noctium_native.h", (root / "runtime/include/noctium_native.h").read_bytes()))
    fixture = (json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n").encode()
    (directory / "abi.schema.json").write_bytes(schema)
    (directory / "fixture.json").write_bytes(fixture)
    save("claim-fixtures", digests("claim-fixtures", root), root)


if __name__ == "__main__":
    write()
