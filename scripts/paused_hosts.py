"""Ownership of paused host checks and retained evidence."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "docs/compatibility/runtime-suites.json"
GROUP = json.loads(REGISTRY.read_bytes())["groups"]["paused-hosts"]


def paused_host(name):
    return name.partition("-")[0] in GROUP["hosts"]


def paused(name):
    if name.startswith("runtime/tests/") and name.endswith((".c", ".cpp")):
        return True
    return name in GROUP["checks"] or any(
        name.startswith(path) if path.endswith("/") else name == path for path in GROUP["paths"])


def active(entries):
    return {name: value for name, value in entries.items() if not paused(name)}


def claim_tests():
    return sorted(str(path.relative_to(ROOT)) for path in (ROOT / "tests").glob("test_private_claim_*.py")
                  if path.stem not in GROUP["python"])
