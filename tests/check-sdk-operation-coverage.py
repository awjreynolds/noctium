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
PAIR = "TypedWitness.PairWitness.claim"
OTHER_PAIR = "TypedWitness.PairCallArguments.claim"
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
    assert data["schemaVersion"] == 2
    assert set(data["reports"]) == {SCALAR, PAIR}
    reports = {}
    for operation, prefix in ((SCALAR, ""), (PAIR, "pair-witness")):
        assert set(data["reports"][operation]) == {"evidence", "sha256"}
        pin = data["reports"][operation]["sha256"]
        report = reports[operation] = data["reports"][operation]["evidence"]
        assert report["operation"] == operation
        assert report == json.loads((DIRECTORY / prefix / "proof-profile.json").read_bytes())
        assert pin == COVERAGE["VERIFY"]["PINS"][operation][0] and pin in human.stdout
        assert (DIRECTORY / prefix / "proof-profile.md").read_text() in human.stdout
    rows = data["operations"]
    registry = json.loads((DIRECTORY / "sdk-registry.json").read_bytes())
    expected = [(src, op) for src in registry["sources"] for op in src["operations"]]
    assert len(rows) == len(expected) == 6
    diagnostics = []
    proofs = []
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
            elif name in reports and key in ("source-policy", "privacy", "native-soundness", "native-completeness"):
                assert role["status"] == "development-proof"
                proof = next(item for item in reports[name]["roles"]
                             if item["role"] == ("functional" if key == "source-policy" else key))
                assert role["proofDeclaration"] == proof["proofDeclaration"]
                assert proof["proposition"] in human.stdout
                proofs.append(proof["proofDeclaration"])
            else:
                assert role["status"] == "missing" and role["repairAction"] in section
                diagnostics.append((name, key, role["repairAction"]))
    assert len(proofs) == len(set(proofs)) == 8
    assert len(diagnostics) == 35
    for operation, report in reports.items():
        checked = {"source-functional", "source-privacy", "fixture-identity", "decoded-operation"}
        assert {g["name"] for g in report["gates"] if g["status"] == "checked"} == checked
        missing = [gate for gate in report["gates"] if gate["status"] == "missing"]
        assert [g["name"] for g in missing] == ["policy-review", "processor", "host", "deployment"]
        for gate in missing:
            diagnostics.append((operation, "gate/" + gate["name"], gate["repairAction"]))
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
    rows = {row["operation"]: row for row in data["operations"]}
    assert rows[PAIR]["circuit"] == rows[OTHER_PAIR]["circuit"]
    mutations = [
        lambda r, op: op.update(operation=OTHER_PAIR),
        lambda r, op: op.update(declaration=rows[OTHER_PAIR]["declaration"]),
        lambda r, op: op.update(index=1),
        lambda r, op: op.update(index=False),
        lambda r, op: op.update(index=0.0),
        lambda r, op: r.update(schemaVersion=True),
        lambda r, op: r["roles"][2].update(schemaVersion=True),
        lambda r, op: r["roles"][3].update(schemaVersion=1.0),
        lambda r, op: r["roles"][2].update(proposition="True"),
        lambda r, op: r["roles"][3].update(proofDeclaration=r["roles"][2]["proofDeclaration"]),
        lambda r, op: r["roles"][2].update(provenance=r["roles"][3]["provenance"]),
        lambda r, op: r["roles"][2].update(provenance=r["roles"][0]["provenance"]),
        lambda r, op: op.update(kind="constructor"),
        lambda r, op: op.update(source="proofs/SDKPairWitnessOperation.lean",
                                sourceSha256=COVERAGE["PAIR"]["source_snapshot"]()["proofs/SDKPairWitnessOperation.lean"]),
        lambda r, op: r["roles"].pop(),
        lambda r, op: r["roles"].reverse(),
        lambda r, op: r["roles"][1]["provenance"].update(artifactSha256={}),
        lambda r, op: r["roles"][-2]["provenance"].update(operation="TypedWitness.PairCaller.forward"),
        lambda r, op: r["roles"][-1]["provenance"].update(sourceSha256={}),
        lambda r, op: r["roles"][-1]["provenance"]["relatedEvidenceSha256"].update({"sdk-registry.json": "0" * 64}),
        lambda r, op: r["roles"][0]["provenance"].update(artifactSha256=rows[OTHER_PAIR]["artifactSha256"]),
        lambda r, op: r["roles"][1].update(proofDeclaration="Wrong.privacy"),
    ]

    def reject(record, row):
        try:
            COVERAGE["join_proofs"](record, row)
        except ValueError:
            return
        raise AssertionError("accepted crossed SDK evidence")

    for report, other in ((data["reports"][SCALAR]["evidence"], PAIR), (data["reports"][PAIR]["evidence"], SCALAR)):
        row = rows[report["operation"]]
        reject(report, rows[other])
        swapped = copy.deepcopy(report)
        swapped["roles"][2:] = swapped["roles"][2:][::-1]
        reject(swapped, row)
        # Cross both directions and both exports, keeping role identities intact.
        other_report = data["reports"][SCALAR]["evidence"] if other == SCALAR else data["reports"][PAIR]["evidence"]
        for index, role in enumerate(report["roles"]):
            for donor in (other_report["roles"][index], report["roles"][(index + 2) % 4]):
                for key in ("modelSha256", "proofExportSha256"):
                    changed = copy.deepcopy(report)
                    pin = donor["provenance"][key]
                    assert pin != role["provenance"][key]
                    changed["roles"][index]["provenance"][key] = pin
                    reject(changed, row)
        for mutate in mutations:
            record, op = copy.deepcopy((report, rows[report["operation"]]))
            mutate(record, op)
            reject(record, op)
    reject(data["reports"][PAIR]["evidence"], rows[OTHER_PAIR])


def check_replay_binding(data):
    # Check the actual approved subject even when a caller keeps the old pin
    # after substituting one role's proof, operation or artifact in memory.
    review = REPLAY["reviewed_policy"]
    report = data["reports"][SCALAR]["evidence"]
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
    (directory / "pair-witness").mkdir()
    paths = ("proof-profile.json", "proof-profile.md")
    for path in ("sdk-registry.json", *paths, *("pair-witness/" + name for name in paths)):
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
    check_pin(directory, "pair-witness/proof-profile.json", lambda r: r.update(operation=OTHER_PAIR))
    check_pin(directory, "pair-witness/proof-profile.json", lambda r: r["gates"].pop())
    check_pin(directory, "pair-witness/proof-profile.json", lambda r: r["roles"][3].update(schemaVersion=True))
    for name in paths:
        for prefix, other in (("", "pair-witness"), ("pair-witness", "")):
            path = directory / prefix / name
            path.unlink()
            for policy in ("sdk-development-v1", "sdk-strict-v1"):
                missing = run(directory, 2, policy)
                assert not missing.stdout and str(path) in missing.stderr
            shutil.copyfile(DIRECTORY / other / name, path)
            crossed = run(directory, 2)
            assert not crossed.stdout and str(path) in crossed.stderr and "differs from reviewed evidence" in crossed.stderr
            shutil.copyfile(DIRECTORY / prefix / name, path)
print(f"SDK coverage checked six operations, eight scoped proofs and 43 strict findings. "
      f"Rejected crossed or missing reports and {stale} stale replay bindings.")
