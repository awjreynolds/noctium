"""Verify the ScalarWitness deployment join and reject crossed retained evidence."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-deployed-identity.py"))
CHECK = CHECKER["check"]
OPERATION = CHECKER["OPERATION"]
EDITION = json.loads((ROOT / CHECKER["EDITION"]).read_bytes())
TARGET = EDITION["target"]
REGISTRY = EDITION["registrySha256"]
ROW = {
    "operation": OPERATION, "index": 0, "kind": "entrypoint", "declaration": "TypedWitness.ScalarWitness",
    "circuit": "TypedWitness.scalarRelation", "source": "tests/WitnessSource.lean",
    "sourceSha256": EDITION["sourceSha256"]["tests/WitnessSource.lean"],
    "binding": f"bindings/typescript/{OPERATION}.ts", "plan": f"{OPERATION}.impact.json",
    "zkir": f"{OPERATION}.zkir", "artifactSha256": EDITION["artifacts"]["sha256"],
}
INDEX = {OPERATION: ROW}


class ScalarDeployedIdentityTest(unittest.TestCase):
    def test_retained_audits_join_exact_compiler_and_states(self):
        joined = CHECK(INDEX, TARGET, REGISTRY)
        self.assertEqual(joined["scope"], "retained-scalar-k7-development-finality")
        self.assertIs(joined["releaseCredit"], False)
        self.assertEqual(joined["targetProfile"], {key: TARGET[key] for key in ("name", "sha256")})
        self.assertEqual(joined["artifactSha256"], ROW["artifactSha256"])
        self.assertEqual(joined["compilerManifestSha256"], ROW["artifactSha256"]["noctium.json"])
        self.assertEqual(joined["bundleManifestSha256"], CHECKER["BUNDLE_MANIFEST"])
        self.assertNotEqual(joined["bundleManifestSha256"], joined["compilerManifestSha256"])
        self.assertEqual(joined["verifierKeySha256"], CHECKER["VERIFIER"])
        self.assertEqual(joined["stateSha256"], {
            key: hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
            for key, path in CHECKER["STATES"].items()
        })
        audit = json.loads((ROOT / CHECKER["AUDIT"]).read_bytes())
        rust = json.loads((ROOT / CHECKER["RUST"]).read_bytes())
        self.assertEqual(joined["receipts"], audit["receipts"])
        self.assertNotIn(rust["receipt"]["transactionId"],
                         {pair["call"]["transactionId"] for pair in joined["receipts"].values()})

    def test_wrong_target_registry_or_scalar_index_rejects(self):
        for target, pin in (({**TARGET, "zkir": "3.2.0"}, REGISTRY), (TARGET, "0" * 64)):
            with self.subTest(target=target, pin=pin), self.assertRaisesRegex(ValueError, "target or registry"):
                CHECK(INDEX, target, pin)
        for changes in ({"index": False}, {"index": 1}, {"operation": "TypedWitness.PairWitness.claim"}):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, "scalar subject"):
                CHECK({OPERATION: {**ROW, **changes}}, TARGET, REGISTRY)

    def test_bundle_manifest_cannot_replace_compiler_metadata(self):
        artifacts = {**ROW["artifactSha256"], "noctium.json": CHECKER["BUNDLE_MANIFEST"]}
        with self.assertRaisesRegex(ValueError, "scalar artifacts"):
            CHECK({OPERATION: {**ROW, "artifactSha256": artifacts}}, TARGET, REGISTRY)

    def test_checks_pins_and_state_files(self):
        inputs = CHECKER["read_inputs"](ROOT)
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name, raw in inputs.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
            state = root / CHECKER["STATES"]["call"]
            state.write_bytes((root / CHECKER["STATES"]["deploy"]).read_bytes())
            with self.assertRaisesRegex(ValueError, "changed .*321-call.bin"):
                CHECK(INDEX, TARGET, REGISTRY, root=root)
            state.unlink()
            state.symlink_to(ROOT / CHECKER["STATES"]["call"])
            with self.assertRaisesRegex(ValueError, "missing regular file .*321-call.bin"):
                CHECK(INDEX, TARGET, REGISTRY, root=root)

    def reject_repin(self, file, update, reason):
        inputs = CHECKER["read_inputs"](ROOT)
        changed = json.loads(inputs[file])
        update(changed)
        inputs[file] = json.dumps(changed).encode()
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in inputs:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                if name == file:
                    path.write_bytes(inputs[name])
                else:
                    shutil.copyfile(ROOT / name, path)
            pins = {**CHECKER["PINS"], file: hashlib.sha256(inputs[file]).hexdigest()}
            with patch.dict(CHECK.__globals__, {"PINS": pins}), self.assertRaisesRegex(ValueError, reason):
                CHECK(INDEX, TARGET, REGISTRY, root=root)

    def test_repinning_a_report_preserves_semantic_joins(self):
        reports = [
            ("REBUILD", lambda d: d.update(editionSha256=CHECKER["PINS"][CHECKER["EDITION"]]),
             "cold rebuild edition"),
            ("REBUILD", lambda d: d["keyRegeneration"].update(verifierKeySha256="0" * 64), "K7 verifier"),
            ("REBUILD", lambda d: d["emissionSha256"].update(
                {f"WitnessSource/{ROW['plan']}": "0" * 64}), "scalar artifacts"),
            ("AUDIT", lambda d: d.update(impactSha256="0" * 64), "K7 audit"),
            ("AUDIT", lambda d: d.update(preflightOnly=True), "K7 audit"),
            ("AUDIT", lambda d: d["starts"]["rust"].update(height="8"), "finality evidence"),
            ("AUDIT", lambda d: d["receipts"]["rust"].update(call=d["receipts"]["cpp"]["call"]), "finality evidence"),
            ("AUDIT", lambda d: d["receipts"].update(rust=d["receipts"]["cpp"]), "reused native receipt"),
            ("HOSTS", lambda d: d[0]["operationProfile"].update(metadataSha256=CHECKER["BUNDLE_MANIFEST"]),
             "bundle manifest and compiler metadata"),
            ("RUST", lambda d: d.update(parametersSha256="0" * 64), "Rust receipt"),
        ]
        for file, update, reason in reports:
            with self.subTest(file=file, reason=reason):
                self.reject_repin(CHECKER[file], update, reason)


if __name__ == "__main__":
    unittest.main()
