import re

FIELDS = frozenset("""
compiler runtimeBinary runtimeInputs sourceClosure test recipe driver parameters
profile nodeImage genesis network buildOptions tools initialState receiptPath
""".split())
PAYLOAD = frozenset("""
operation circuit plan proverKey verifierKey profile abi source metadata toolchain
manifestPayload witness
""".split())
DIGEST = re.compile("[0-9a-f]{64}")


def reusable_run(recorded, current, expected_labels):
    if type(expected_labels) is not set or not expected_labels or any(
            type(label) is not str or not label.strip() for label in expected_labels):
        return False
    for subject in (recorded, current):
        if type(subject) is not dict or subject.keys() != FIELDS | {"bundles"}:
            return False
        bundles = subject["bundles"]
        if type(bundles) is not dict or bundles.keys() != expected_labels:
            return False
        if any(type(bundle) is not dict or bundle.keys() != PAYLOAD for bundle in bundles.values()):
            return False
        for group, keys in [(subject, FIELDS), *((bundle, PAYLOAD) for bundle in bundles.values())]:
            if any(type(group[k]) is not str or not DIGEST.fullmatch(group[k]) for k in keys):
                return False
    return all(recorded[k] == current[k] for k in FIELDS - {"compiler"}) and (
        recorded["bundles"] == current["bundles"])
