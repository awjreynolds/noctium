#!/usr/bin/env python3
"""Exercise the offline SDK coverage CLI against an actual replay directory."""
import copy
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/proofs/sdk-operation-coverage.py"
COVERAGE = runpy.run_path(str(CLI))
if not __debug__:
    raise RuntimeError("Run coverage checks with Python assertions enabled")
DIRECTORY = Path(sys.argv[1])
SCALAR = COVERAGE["OP"]
SDK_TEST = ROOT / "sdk/typescript/test"
sys.path.insert(0, str(SDK_TEST))
try:
    REPLAY = runpy.run_path(str(SDK_TEST / "check-scalar-profile.py"))
finally:
    sys.path.pop(0)


def run(directory, code, policy="sdk-development-v1", output="json"):
    result = subprocess.run([sys.executable, "-B", str(CLI), str(directory), "--policy", policy,
                             "--format", output], capture_output=True, text=True)
    if result.returncode != code:
        raise AssertionError((policy, output, result.returncode, result.stderr))
    return result


def check_reports():
    development = run(DIRECTORY, 0)
    strict = run(DIRECTORY, 1, "sdk-strict-v1")
    human = run(DIRECTORY, 1, "sdk-strict-v1", "markdown")
    assert not development.stderr and development.stdout == strict.stdout
    assert strict.stderr == human.stderr
    assert run(DIRECTORY, 0, output="markdown").stdout == human.stdout
    data = json.loads(development.stdout)
    assert data["releaseApproved"] is False
    rows = data["operations"]
    registry = json.loads((DIRECTORY / "sdk-registry.json").read_bytes())
    expected = [(src, op) for src in registry["sources"] for op in src["operations"]]
    assert len(rows) == len(expected) == 6
    diagnostics = []
    for row, (source, op) in zip(rows, expected, strict=True):
        assert all(row[key] == value for key, value in op.items())
        name = row["operation"]
        assert human.stdout.count(f"## {name}\n") == 1
        section = human.stdout.split(f"## {name}\n")[1].split("\n#")[0]
        assert row["source"] == f"tests/{source['source']}.lean"
        assert row["sourceSha256"] == source["sourceSha256"]
        assert f"`{row['source']}` SHA-256 `{row['sourceSha256']}`." in section
        if op["kind"] == "constructor":
            embeddings = [item for item in source["operations"]
                          if item["kind"] == "entrypoint" and item["declaration"] == op["declaration"]]
            assert embeddings and op["schemaSha256"] in section
            paths = {item[key] for item in embeddings for key in ("plan", "binding")}
        else:
            paths = {op["zkir"], op["binding"], op["plan"]}
            paths.update(path for path in source["files"] if path.startswith(name + ".witness."))
        artifacts = {path: source["files"][path] for path in paths}
        artifacts["noctium.json"] = source["manifestSha256"]
        assert row["artifactSha256"] == artifacts, name
        assert all(f"- `{path}` SHA-256 `{digest}`" in section for path, digest in artifacts.items())
        assert [role["role"] for role in row["roles"]] == COVERAGE["FOUNDATION"]["ASSURANCE_ROLE_NAMES"]
        for role in row["roles"]:
            key = role["role"]
            if key == "artifact-bytes" and op["kind"] == "entrypoint":
                assert role["status"] == "fixture-identity"
            elif name == SCALAR and key in ("source-policy", "privacy", "native-soundness", "native-completeness"):
                assert role["status"] == "development-proof"
                proof = next(item for item in data["evidence"]["roles"]
                             if item["role"] == ("functional" if key == "source-policy" else key))
                assert role["proofDeclaration"] == proof["proofDeclaration"]
                assert proof["proposition"] in human.stdout
            else:
                assert role["status"] == "missing" and role["repairAction"] in section
                diagnostics.append((name, key, role["repairAction"]))
    for gate in data["evidence"]["gates"]:
        if gate["status"] == "missing":
            diagnostics.append((SCALAR, "gate/" + gate["name"], gate["repairAction"]))
    assert len(diagnostics) == 43
    assert strict.stderr.splitlines() == [
        f"sdk-strict-v1 {data['target']['name']} {name} {key}: {repair}"
        for name, key, repair in diagnostics]
    return data


def check_pin(directory, filename, mutate):
    path = directory / filename
    original = path.read_bytes()
    try:
        value = json.loads(original)
        mutate(value)
        render = COVERAGE["SDK"]["encoded"] if filename == "sdk-registry.json" else (
            lambda record: COVERAGE["VERIFY"]["RENDER"]["render_json"](record).encode())
        assert render(json.loads(original)) == original
        path.write_bytes(render(value))
        result = run(directory, 2)
        assert not result.stdout and filename in result.stderr and "differs from reviewed evidence" in result.stderr
    finally:
        path.write_bytes(original)


def check_join(data):
    # Exercise the actual join separately from the outer file pins.
    scalar = data["operations"][0]
    mutations = [
        lambda r, op: op.update(operation="TypedWitness.PairWitness.claim"),
        lambda r, op: op.update(kind="constructor"),
        lambda r, op: r["roles"].pop(),
        lambda r, op: r["roles"].reverse(),
        lambda r, op: r["roles"][1]["provenance"].update(artifactSha256={}),
        lambda r, op: r["roles"][2]["provenance"].update(operation="TypedWitness.PairCaller.forward"),
        lambda r, op: r["roles"][3]["provenance"].update(sourceSha256={}),
        lambda r, op: r["roles"][3]["provenance"]["relatedEvidenceSha256"].update({"sdk-registry.json": "0" * 64}),
    ]
    for mutate in mutations:
        record, op = copy.deepcopy((data["evidence"], scalar))
        mutate(record, op)
        try:
            COVERAGE["join_scalar"](record, op)
        except ValueError:
            continue
        raise AssertionError("accepted crossed SDK evidence")


def check_replay_binding(data):
    # Check the actual approved subject even when a caller keeps the old pin
    # after substituting one role's proof, operation or artifact in memory.
    review = REPLAY["reviewed_policy"]
    report = data["evidence"]
    approved = REPLAY["REVIEW"].read_bytes()
    assert review(report) == REPLAY["sha"](approved)
    stale = 0
    paths = ("noctium.json", SCALAR + ".zkir", SCALAR + ".witness.json", SCALAR + ".witness.control.json")
    for index in range(len(report["roles"])):
        for key in ("proofExportSha256", "operation", *paths):
            changed = copy.deepcopy(report)
            provenance = changed["roles"][index]["provenance"]
            if key == "operation":
                provenance[key] = "TypedWitness.PairWitness.claim"
            elif key == "proofExportSha256":
                provenance[key] = "0" * 64
            else:
                assert key in provenance["artifactSha256"]
                provenance["artifactSha256"][key] = "0" * 64
            try:
                review(changed)
            except ValueError as error:
                assert "does not cover" in str(error), error
                stale += 1
            else:
                raise AssertionError(f"accepted stale {key} on {report['roles'][index]['role']}")

    # Join the approved host projections to the freshly generated inventory.
    # A shared circuit or matching manifest alone cannot select an entrypoint.
    claim = next(row for row in data["operations"] if row["operation"] == SCALAR)
    index = json.loads(approved)["entrypointIndex"]
    assert type(index) is int and index == claim["index"]
    files = claim["artifactSha256"]
    expected = {
        "operation": SCALAR, "declaration": claim["declaration"], "entrypointIndex": claim["index"],
        "registrySha256": data["registrySha256"], "targetSha256": data["target"]["sha256"],
        "sourceSha256": claim["sourceSha256"], "metadataSha256": files["noctium.json"],
        "bindingSha256": files[claim["binding"]], "planSha256": files[claim["plan"]],
        "excludedOperations": [row["operation"] for row in data["operations"]
                               if row["source"] == claim["source"] and row["operation"] != SCALAR],
    }
    for name in ("RECORD", "RECOVERY"):
        pin = REPLAY["REPLAY_PIN" if name == "RECORD" else "RECOVERY_PIN"]
        rows = json.loads(COVERAGE["VERIFY"]["checked"](REPLAY[name], pin))
        assert len(rows) == 2
        for row in rows:
            operation = row["operationProfile"]
            assert REPLAY["sha"](json.dumps(operation, separators=(",", ":")).encode()) == REPLAY["OPERATION_SHA256"]
            for key, value in expected.items():
                assert type(operation[key]) is type(value) and operation[key] == value, (name, key)
    return stale


data = check_reports()
check_join(data)
stale = check_replay_binding(data)
with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as work:
    directory = Path(work)
    for path in ("sdk-registry.json", "proof-profile.json", "proof-profile.md"):
        shutil.copyfile(DIRECTORY / path, directory / path)
    for change in (
        lambda r: r["sources"][0]["operations"].pop(),
        lambda r: r["sources"][0]["operations"].append(r["sources"][0]["operations"][1]),
        lambda r: r["sources"][0]["operations"][2].update(operation="TypedWitness.PairWitness.alias"),
        lambda r: r["sources"][0]["operations"][2].update(binding=r["sources"][0]["operations"][1]["binding"]),
        lambda r: r["sources"][1]["operations"].pop(0),
        lambda r: r["sources"][1]["operations"][0].update(kind="entrypoint"),
    ):
        check_pin(directory, "sdk-registry.json", change)
    check_pin(directory, "proof-profile.json", lambda r: r["roles"][1].update(proposition="True"))
    (directory / "proof-profile.md").unlink()
    assert "proof-profile.md" in run(directory, 2).stderr
print(f"SDK coverage checked six operations, four scoped proofs and 43 strict findings. "
      f"Rejected 16 changes and {stale} stale replay bindings.")
