"""Run refusal tests with the original bytes of an explicitly pending record."""

import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASE = "b71952b888f4c54958cf90e662497869383a73ec"


def test_input(owner, name, pin):
    data = (ROOT / name).read_bytes()
    if hashlib.sha256(data).hexdigest() == pin:
        return data
    inventory = json.loads((ROOT / "docs/compatibility/pending-evidence.json").read_bytes())
    item, = [entry for entry in inventory["pending"] if entry["record"] == owner]
    if hashlib.sha256((ROOT / owner).read_bytes()).hexdigest() != item["digest"]:
        raise ValueError(f"changed pending record: {owner}")
    previous = subprocess.check_output(["git", "show", f"{BASE}:{name}"], cwd=ROOT)
    if hashlib.sha256(previous).hexdigest() != pin:
        raise ValueError(f"{name}: published input differs from the retained pin")
    print(f"{owner}: {name} needs evidence from {item['step']}. Testing historical rejection only.")
    return previous
