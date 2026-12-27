from copy import deepcopy
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from live_execution import BASE, authorization, decision, digest, payload, recipe_digest
from execution_identity import FIELDS, PAYLOAD, reusable_run


class IdentityTests(unittest.TestCase):
    def test_provenance_only(self):
        labels = {"mint", "burn"}
        original = dict.fromkeys(FIELDS, "a" * 64)
        original["bundles"] = {label: dict.fromkeys(PAYLOAD, "b" * 64) for label in labels}
        current = deepcopy(original)
        current["compiler"] = "c" * 64
        self.assertTrue(reusable_run(original, current, labels))
        for incorrect in ({"mint"}, labels | {"extra"}, set()):
            self.assertFalse(reusable_run(original, current, incorrect))
        for side in (original, current):
            for path in [(), ("bundles", "mint"), ("bundles", "burn")]:
                group = side if not path else side["bundles"][path[1]]
                for key in list(group):
                    with self.subTest(path=path, key=key):
                        held = group.pop(key)
                        self.assertFalse(reusable_run(original, current, labels))
                        group[key] = None
                        self.assertFalse(reusable_run(original, current, labels))
                        if key not in ("compiler", "bundles"):
                            group[key] = "d" * 64
                            self.assertFalse(reusable_run(original, current, labels))
                        group[key] = held
                group["unknown"] = "e" * 64
                self.assertFalse(reusable_run(original, current, labels))
                del group["unknown"]
            del side["bundles"]["burn"]
            self.assertFalse(reusable_run(original, current, labels))
            side["bundles"]["burn"] = dict.fromkeys(PAYLOAD, "b" * 64)
        for group in (original, current):
            group["unknown"] = "e" * 64
        self.assertFalse(reusable_run(original, current, labels))
        self.assertFalse(reusable_run({}, {}, set()))


    def test_manifest_requires_exact_payload(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            entries = []
            for role in sorted(BASE):
                data = role.encode()
                (folder / role).write_bytes(data)
                entries.append(dict(name=role, path=role, role=role, size=len(data),
                                    sha256=hashlib.sha256(data).hexdigest()))
            document = dict(schemaVersion=2, kind="noctium-public-entrypoint-bundle",
                            profile="target", ledgerRevision="ledger", zkirRevision="zkir",
                            compiler=dict(implementation="Lean4", toolchain="lean", sourceDigest="a" * 64),
                            entries=entries, stages=["assemble"])

            def measure():
                raw = json.dumps(document).encode()
                (folder / "manifest.json").write_bytes(raw)
                artifact = dict(manifestSha256=hashlib.sha256(raw).hexdigest(), source="x",
                                entrypoint="y", compilerDigest="a" * 64)
                return payload(folder, artifact, "a" * 64, "target")

            self.assertEqual(set(measure()), PAYLOAD)
            for role in BASE:
                (folder / role).write_bytes(b"x" * len(role))
                with self.assertRaisesRegex(ValueError, "changed bundle"):
                    measure()
                (folder / role).write_bytes(role.encode())
            document["extra"] = True
            with self.assertRaisesRegex(ValueError, "unbound"):
                measure()
            del document["extra"]
            (folder / "unknown").write_bytes(b"unknown")
            with self.assertRaisesRegex(ValueError, "inventory"):
                measure()

    def test_manifest_pin_is_an_input_when_consumed(self):
        for recipe in ({"client": {}}, {"env": {"test": "{pin.op}"}}, {"env": {"test": "{pins}"}}):
            self.assertNotEqual(recipe_digest(recipe, {"op": "a"}), recipe_digest(recipe, {"op": "b"}))
        self.assertEqual(recipe_digest({}, {"op": "a"}), recipe_digest({}, {"op": "b"}))

    def test_receipt_is_immutable_and_binary_is_required(self):
        inputs = dict.fromkeys(FIELDS, "a" * 64)
        inputs["bundles"] = {"op": dict.fromkeys(PAYLOAD, "b" * 64)}
        recipe = dict(test="test", rows={}, entries={"op": "file#op"})
        artifact = dict.fromkeys(("circuitSha256", "impactPlanSha256", "profileSha256",
                                  "proverKeySha256", "verifierKeySha256"), "b" * 64)
        artifact.update(source="file", entrypoint="op", compilerDigest="a" * 64)
        record = dict(test="test", rows={}, program={"sha256": "a" * 64}, artifacts={"op": artifact})
        raw = json.dumps(record).encode()
        saved = dict(inputs=inputs, receipt=hashlib.sha256(raw).hexdigest())
        new = inputs | {"compiler": "c" * 64}
        self.assertEqual(decision(saved, new, recipe, raw),
                         f"run reused, made on compiler {'a' * 64}; the present compiler emits the same bytes")
        self.assertIsNone(decision(saved, new, recipe, raw + b" "))
        self.assertIsNone(decision(saved, new | {"runtimeBinary": "e" * 64}, recipe, raw))
        self.assertIsNone(decision({}, new, recipe, raw))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            program = root / "test"
            program.write_bytes(b"verified")
            binary = hashlib.sha256(program.read_bytes()).hexdigest()
            record["program"] = {"path": "test", "sha256": binary}
            artifact["manifestSha256"] = "f" * 64
            path = root / "record.json"
            path.write_text(json.dumps(record))
            inputs.update(runtimeBinary=binary, receiptPath=digest(path.name),
                          recipe=recipe_digest(recipe, {"op": "f" * 64}))
            saved["receipt"] = hashlib.sha256(path.read_bytes()).hexdigest()
            proof = dict(recorded=saved, current=inputs | {"compiler": "c" * 64})
            args = root, path.name, recipe, "c" * 64
            self.assertEqual(authorization(*args, proof, root), proof)
            self.assertIsNone(authorization(*args, None, root))
            self.assertIsNone(authorization(root, path.name, recipe, "e" * 64, proof, root))
            program.write_bytes(b"changed")
            self.assertIsNone(authorization(*args, proof, root))
            program.unlink()
            self.assertIsNone(authorization(*args, proof, root))


if __name__ == "__main__":
    unittest.main()
