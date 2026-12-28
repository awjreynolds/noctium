"""Synthetic mutation checks for the Foundation opcode join, not pilot evidence."""

import hashlib
import json
from copy import deepcopy
import runpy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from types import SimpleNamespace


ROOT = Path(__file__).resolve().parents[1]
JOIN = runpy.run_path(str(ROOT / "scripts/proofs/check-foundation-opcode-matrix.py"))


def write_json(path: Path, value: object) -> bytes:
    contents = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    path.write_bytes(contents)
    return contents


def operation_report(operation: str, zkir_bytes: bytes) -> dict:
    contract, entrypoint = operation.split(".")
    profile = json.loads(JOIN["SOURCE_PROFILE"].read_bytes())
    circuit = next(row["circuit"] for row in profile["operations"] if row["operation"] == operation)
    return {
        "schemaVersion": 1, "status": "operation-artifacts-associated",
        "operation": {"contract": contract, "entrypoint": entrypoint, "circuit": circuit,
                      "circuitFile": operation + ".zkir", "planFile": operation + ".impact.json"},
        "targetProfile": {"name": JOIN["CURRENT"].name, "sha256": JOIN["PROFILE_SHA256"],
                          "bytes": JOIN["PROFILE_PATH"].stat().st_size},
        "manifest": {"file": "noctium.json", "bytes": 10, "sha256": "1" * 64},
        "artifacts": [
            {"role": "zkir", "file": JOIN["OPERATION_FILES"][operation],
             "bytes": len(zkir_bytes), "sha256": hashlib.sha256(zkir_bytes).hexdigest()},
            {"role": "impact", "file": operation + ".impact.json", "bytes": 10,
             "sha256": "2" * 64},
        ],
    }


class FoundationOpcodeMatrixTests(unittest.TestCase):
    """Only synthetic inputs are used here. No generated result is retained."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        profile = json.loads(JOIN["PROFILE_PATH"].read_bytes())
        target = JOIN["target_identity"](profile)
        self.artifacts = {}
        source = json.loads(JOIN["SOURCE_PROFILE"].read_bytes())
        rows = []
        for operation, opcodes in [
            ("PrivateClaim.claim", ["assert", "impact", "assert"]),
            ("BoundedScalars.apply", ["add", "less_than"]),
        ]:
            directory = self.root / operation.replace(".", "-")
            directory.mkdir()
            zkir = {
                "version": {"major": 4, "minor": 0},
                "inputs": [],
                "outputs": [],
                "instructions": [{"op": opcode} for opcode in opcodes],
            }
            contents = write_json(directory / JOIN["OPERATION_FILES"][operation], zkir)
            self.artifacts[operation] = directory
            roles = []
            for spec in source["assuranceRoles"]:
                role = spec["name"]
                item = {"schemaVersion": 1, "role": role, "operation": operation, "profile": JOIN["PROFILE_NAME"],
                        "profileSha256": JOIN["SOURCE_SHA256"], "criterion": spec["criterion"]}
                if role in ("source-policy", "privacy", "artifact-bytes"):
                    item.update(status="checked-within-admitted-fragment" if role == "privacy" else "checked",
                                dischargeEvidence={"kind": "unit-test"})
                else:
                    item.update(status="open", repairAction=spec["repairAction"], dischargeEvidence=None)
                roles.append(item)
            rows.append({"operation": operation, "operationArtifacts": operation_report(operation, contents),
                         "compiledContractVerified": False, "specificationReviewVerified": False, "assuranceRoles": roles})
        self.foundation = {
            "schemaVersion": 1,
            "profile": JOIN["PROFILE_NAME"], "profileSha256": JOIN["SOURCE_SHA256"],
            "status": "source-evidence-checked",
            "targetProfile": target,
            "scope": {"operations": list(JOIN["OPERATIONS"]), "constructors": "not covered"},
            "openRequirements": [
                {"operation": operation, **spec, "status": "open",
                 "origin": f"profiles/foundation-source-v1.json#/openRequirements/{index}"}
                for operation in JOIN["OPERATIONS"]
                for index, spec in enumerate(source["openRequirements"])
            ],
            "operations": rows,
        }
        self.foundation_bytes = json.dumps(self.foundation, sort_keys=True, separators=(",", ":")).encode()

    def tearDown(self):
        self.temp.cleanup()

    def join(self):
        return JOIN["build_evidence"](self.foundation_bytes, self.artifacts)

    def test_histogram_is_deterministic_and_labels_prior_stages(self):
        result = self.join()
        self.assertEqual(result["status"], "joined")
        self.assertEqual(result["scope"]["constructors"], "not covered")
        self.assertEqual([operation["operation"] for operation in result["operations"]],
                         ["PrivateClaim.claim", "BoundedScalars.apply"])
        claim = result["operations"][0]
        self.assertEqual(claim["rawZkir"]["instructionCount"], 3)
        self.assertEqual([(row["opcode"], row["count"]) for row in claim["opcodeHistogram"]],
                         [("assert", 2), ("impact", 1)])
        matrix_row = claim["opcodeHistogram"][0]
        self.assertEqual(matrix_row["matrixRowId"], "ZKIR-OP-ASSERT")
        self.assertEqual(matrix_row["stageEvidenceScope"], "matrix workload observations only")
        self.assertEqual(result["evidenceSources"]["matrixContentSha256"], JOIN["MATRIX_SHA256"])
        self.assertIn("do not claim keygen, checker, proof, or ledger execution", result["interpretation"])
        self.assertEqual(json.dumps(result, sort_keys=True), json.dumps(self.join(), sort_keys=True))

    def test_changed_matrix_bytes_are_rejected_before_parsing(self):
        changed = self.root / "matrix.json"
        changed.write_bytes(b"{")
        with patch.dict(JOIN["pinned_matrix"].__globals__, MATRIX_PATH=changed):
            with self.assertRaisesRegex(ValueError, "^native_feature_matrix_pin_mismatch$"):
                self.join()

    def test_crossed_artifact_directories_are_rejected(self):
        crossed = {
            "PrivateClaim.claim": self.artifacts["BoundedScalars.apply"],
            "BoundedScalars.apply": self.artifacts["PrivateClaim.claim"],
        }
        with self.assertRaisesRegex(ValueError, "foundation_zkir_missing: PrivateClaim.claim"):
            JOIN["build_evidence"](self.foundation_bytes, crossed)

    def test_changed_raw_zkir_bytes_are_rejected(self):
        path = self.artifacts["PrivateClaim.claim"] / JOIN["OPERATION_FILES"]["PrivateClaim.claim"]
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "foundation_zkir_digest_mismatch: PrivateClaim.claim"):
            self.join()

    def test_report_target_must_match_the_pinned_profile(self):
        report = deepcopy(self.foundation)
        report["targetProfile"]["zkir"] = "3.2.2"
        contents = json.dumps(report, sort_keys=True, separators=(",", ":")).encode()
        with self.assertRaisesRegex(ValueError, "foundation_target_profile_pin_mismatch"):
            JOIN["build_evidence"](contents, self.artifacts)

    def test_profile_with_another_name_or_version_is_rejected(self):
        profile = json.loads(JOIN["PROFILE_PATH"].read_bytes())
        earlier = SimpleNamespace(name="other", ledger="0.0.0", zkir="0.0.0", zkir_commit="0" * 40)
        for changed in ({"name": earlier.name}, {"ledger": earlier.ledger}, {"zkir": earlier.zkir},
                        {"nativeSource": {**profile["nativeSource"],
                                          "revision": earlier.zkir_commit}}):
            with self.subTest(changed=changed):
                with self.assertRaisesRegex(ValueError, "target_profile_identity_mismatch"):
                    JOIN["target_identity"]({**profile, **changed})

    def test_matrix_must_describe_the_current_target(self):
        matrix = json.loads(JOIN["MATRIX_PATH"].read_bytes())
        earlier = SimpleNamespace(name="other", ledger="0.0.0", zkir="0.0.0", zkir_commit="0" * 40)
        JOIN["validate_matrix_target"](matrix)
        for field, value in (("zkirRelease", earlier.zkir), ("zkirRevision", earlier.zkir_commit),
                             ("ledgerRelease", earlier.ledger)):
            with self.subTest(field=field):
                changed = {**matrix, "target": {**matrix["target"], field: value}}
                with self.assertRaisesRegex(ValueError, "matrix_target_profile_mismatch"):
                    JOIN["validate_matrix_target"](changed)

    def test_circuit_of_another_zkir_version_is_rejected(self):
        operation = "PrivateClaim.claim"
        zkir_path = self.artifacts[operation] / JOIN["OPERATION_FILES"][operation]
        zkir = json.loads(zkir_path.read_bytes())
        zkir["version"] = {"major": 3, "minor": 2}
        report = deepcopy(self.foundation)
        report["operations"][0]["operationArtifacts"] = operation_report(
            operation, write_json(zkir_path, zkir))
        with self.assertRaisesRegex(ValueError, "foundation_zkir_version_mismatch"):
            JOIN["build_evidence"](json.dumps(report).encode(), self.artifacts)

    def test_unknown_zkir_opcode_is_rejected(self):
        operation = "PrivateClaim.claim"
        directory = self.artifacts[operation]
        zkir_path = directory / JOIN["OPERATION_FILES"][operation]
        zkir = json.loads(zkir_path.read_bytes())
        zkir["instructions"][0]["op"] = "unmapped_opcode"
        contents = write_json(zkir_path, zkir)
        report = deepcopy(self.foundation)
        row = next(item for item in report["operations"] if item["operation"] == operation)
        row["operationArtifacts"] = operation_report(operation, contents)
        self.foundation_bytes = json.dumps(report, sort_keys=True, separators=(",", ":")).encode()
        with self.assertRaisesRegex(ValueError, "unknown_matrix_opcode: unmapped_opcode"):
            self.join()

    def test_duplicate_opcode_mapping_is_rejected(self):
        matrix = json.loads(JOIN["MATRIX_PATH"].read_bytes())
        impact = next(row for row in matrix["entries"] if row.get("id") == "ZKIR-OP-IMPACT")
        impact["jsonOpcode"] = "add"
        with self.assertRaisesRegex(ValueError, "duplicate_matrix_json_opcode: add"):
            JOIN["matrix_opcode_rows"](matrix)

    def test_no_obligation_is_discharged(self):
        gaps = self.join()["openRequirements"]
        self.assertEqual(len(gaps), 16)
        for name in JOIN["OPERATIONS"]:
            selected = [item for item in gaps if item["operation"] == name]
            self.assertEqual([item["requirement"] for item in selected], [
                "source-elaboration", "native-soundness", "native-completeness", "native-observation-correspondence",
                "abi-witness-conformance", "artifact-certificate", "deployed-identity", "independent-specification-review",
            ])
            self.assertEqual([item["relatedRole"] for item in selected], [
                "elaboration", "native-soundness", "native-completeness", "privacy", "abi-witness", "artifact-bytes",
                "deployed-identity", None])
            self.assertEqual([item["name"] for item in selected], [
                "source-elaboration", "native-semantics", "native-semantics", "native-semantics", "native-semantics",
                "deployment-identity", "deployment-identity", "independent-review"])
            self.assertTrue(all(item["status"] == "open" for item in selected))

    def test_crossed_or_extended_source_is_rejected(self):
        for path, value in [
            (("profileSha256",), "0" * 64), (("openRequirements", 0, "origin"), "crossed"),
            (("operations", 0, "compiledContractVerified"), True),
            (("operations", 0, "assuranceRoles", 1, "status"), "checked"),
            (("operations", 0, "assuranceRoles", 1, "dischargeEvidence"), {"claim": True}),
            (("operations", 0, "assuranceRoles", 2, "criterion"), "different"),
            (("operations", 0, "assuranceRoles", 4, "status"), "checked"),
            (("operations", 0, "assuranceRoles", 5, "role"), "elaboration"),
            (("operations", 0, "operationArtifacts", "operation", "contract"), "BoundedScalars"),
            (("operations", 0, "operationArtifacts", "artifacts", 0, "file"), "../PrivateClaim.claim.zkir"),
        ]:
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "^foundation_"):
                report = deepcopy(self.foundation)
                parent = report
                for key in path[:-1]:
                    parent = parent[key]
                parent[path[-1]] = value
                JOIN["build_evidence"](json.dumps(report).encode(), self.artifacts)

    def test_required_open_gap_cannot_be_dropped(self):
        report = deepcopy(self.foundation)
        report["openRequirements"] = [
            item for item in report["openRequirements"]
            if not (item["operation"] == "PrivateClaim.claim" and item["name"] == "native-semantics")
        ]
        contents = json.dumps(report, sort_keys=True, separators=(",", ":")).encode()
        with self.assertRaisesRegex(ValueError, "foundation_open_requirements_incomplete"):
            JOIN["build_evidence"](contents, self.artifacts)


if __name__ == "__main__":
    unittest.main()
