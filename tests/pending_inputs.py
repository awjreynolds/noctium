"""Run refusal tests with the original bytes of an explicitly pending record."""

import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASE = "b71952b888f4c54958cf90e662497869383a73ec"
BEFORE_SHARED_CONTRACTS = "3354c8b7ed3e087283f17368cc45eeb39e232bb0"


def test_input(owner, name, pin):
    data = (ROOT / name).read_bytes()
    if hashlib.sha256(data).hexdigest() == pin:
        return data
    inventory = json.loads((ROOT / "docs/compatibility/pending-evidence.json").read_bytes())
    item, = [entry for entry in inventory["pending"] if entry["record"] == owner]
    if hashlib.sha256((ROOT / owner).read_bytes()).hexdigest() != item["digest"]:
        raise ValueError(f"changed pending record: {owner}")
    previous = published(name, pin)
    print(f"{owner}: {name} needs evidence from {item['step']}. Testing historical rejection only.")
    return previous


def published(name, pin):
    places = [(BASE, name)]
    if name.startswith("contracts/"):
        places = [(commit, name.replace("contracts/", "tests/", 1)) for commit in (BASE, BEFORE_SHARED_CONTRACTS)]
    for commit, path in places:
        data = subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=ROOT)
        if hashlib.sha256(data).hexdigest() == pin:
            return data
    raise ValueError(f"{name}: published input differs from the retained pin")


def historical_receipt(name):
    return historical_input("docs/development/" + name + ".json")


def historical_input(path):
    inventory = json.loads((ROOT / "docs/compatibility/pending-evidence.json").read_bytes())
    pending = {row["record"]: row for row in inventory["pending"]}
    if path not in pending:
        return None
    raw = (ROOT / path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != pending[path]["digest"]:
        raise ValueError(f"changed pending record: {path}")
    if raw != subprocess.check_output(["git", "show", f"{BASE}:{path}"], cwd=ROOT):
        return None
    print(f"{path}: testing historical refusals only, pending {pending[path]['step']}")
    return json.loads(raw)


def pair_inputs(check):
    saved = historical_receipt("sdk-pair-witness-call")
    if saved and saved["registrySha256"] != check["SDK"]["registry_pin"]:
        check["SDK"]["registry_pin"] = saved["registrySha256"]
        if "expected_report" in check:
            check["expected_report"].__globals__["MANIFEST"] = saved["manifestSha256"]


def initializer_inputs(test, check, name, report):
    from tempfile import TemporaryDirectory
    from unittest.mock import patch
    saved = historical_receipt(name)
    if saved and saved["deploymentEvidenceSha256"] != check["DEPLOYMENT_PIN"]:
        with test.assertRaisesRegex(ValueError, "identity deploymentEvidenceSha256"):
            check["validate"](report, inspect="inspection" in name, generated="generated" in name)
        prior = saved["deploymentEvidenceSha256"]
        path = Path(test.enterContext(TemporaryDirectory())) / "deployment.json"
        path.write_bytes(test_input("docs/development/" + name + ".json",
                                    "docs/development/sdk-initializer-deployment.json", prior))
        test.enterContext(patch.dict(check["validate"].__globals__, DEPLOYMENTS=path,
                                     DEPLOYMENT_PIN=prior, GENERATED_PINS=saved.get("generatedClientSha256", {})))
