from pathlib import Path
import json


MANIFEST = "scripts/code_rules/paused-workflow-gaps.json"


def load(root):
    value = json.loads((root / MANIFEST).read_bytes())
    if set(value) != {"version", "ownerDecision", "files", "rustTests"}:
        raise ValueError(f"{MANIFEST} has unexpected fields")
    if value["version"] != 1 or value["ownerDecision"] != (
            "Paused by the owner on 26 December 2026. Swift, Kotlin and C/C++ hosts are paused until after 1.0."):
        raise ValueError(f"{MANIFEST} has no current owner decision")
    files = value["files"]
    tests = value["rustTests"]
    if (not isinstance(files, list) or len(files) != 44 or files != sorted(set(files))
            or not all(isinstance(name, str) and name for name in files)):
        raise ValueError(f"{MANIFEST} must name exactly 44 sorted test files")
    if (not isinstance(tests, list) or len(tests) != 6
            or len({(row.get("path"), row.get("suite"), row.get("name")) for row in tests}) != 6
            or any(set(row) != {"path", "suite", "name"} or not all(
                isinstance(row[key], str) and row[key] for key in row) for row in tests)):
        raise ValueError(f"{MANIFEST} must name exactly six Rust tests")
    if tests != sorted(tests, key=lambda row: (row["path"], row["suite"], row["name"])):
        raise ValueError(f"{MANIFEST} Rust tests must be sorted")
    for name in [*files, *(row["path"] for row in tests)]:
        if not (root / name).is_file():
            raise ValueError(f"{MANIFEST} names missing file {name}")
    return value


def differences(label, expected, actual):
    expected, actual = set(expected), set(actual)
    return [f"paused {label} is listed but a workflow runs it: {name}"
            for name in sorted(expected - actual)] + [
            f"paused {label} is not listed: {name}" for name in sorted(actual - expected)]


def paused_file(name, python_stems):
    path = Path(name)
    return (name.startswith(("sdk/swift/", "sdk/android/", "sdk/bridge/", "tests/device/ios/"))
            or path.parent == Path("tests") and path.stem in python_stems)
