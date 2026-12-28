"""Join ScalarWitness deployment evidence to its bundle, and refuse crossed evidence.

`Evidence` names a circuit that no edition names, and its runs and signatures are synthetic.
It exercises the join and is no deployment evidence itself.
"""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-deployed-identity.py"))
REGISTRY = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-operation-registry.py"))["registry_pin"]
CHECK, IDENTITY = CHECKER["check"], CHECKER["identity"]
with patch.object(sys, "path", [str(ROOT / "sdk/typescript/test"), *sys.path]):
    import scalar_review
    import synthetic_run
OPERATION, PINS = CHECKER["OPERATION"], CHECKER["PINS"]
PROFILE = json.loads((ROOT / CHECKER["TARGET"]).read_bytes())
TARGET = {**{key: PROFILE[key] for key in ("name", "ledger", "zkir")}, "sha256": PINS[CHECKER["TARGET"]]}
FILES = {"binding": f"bindings/typescript/{OPERATION}.ts", "plan": f"{OPERATION}.impact.json",
         "zkir": f"{OPERATION}.zkir"}
WITNESS, CONTROL = f"{OPERATION}.witness.json", f"{OPERATION}.witness.control.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def scalar_row(artifacts):
    return {"operation": OPERATION, "index": 0, "kind": "entrypoint", "declaration": "TypedWitness.ScalarWitness",
            "circuit": "TypedWitness.scalarRelation", "source": CHECKER["SOURCE"],
            "sourceSha256": PINS[CHECKER["SOURCE"]], **FILES, "artifactSha256": artifacts}


class Evidence:
    def __init__(self):
        names = ("noctium.json", *FILES.values(), WITNESS, CONTROL)
        self.row = scalar_row({name: digest(b"first " + name.encode()) for name in names})
        self.target, self.registry = dict(TARGET), REGISTRY
        self.key = digest(b"first verifier key")
        self.rebuild = json.loads((ROOT / "docs/development/sdk-module-rebuild-2026-12-18.json").read_bytes())
        self.hosts = {"operationProfile": {}}
        self.bundle = {"profile": TARGET["name"], "entries": [
            {"role": role, "name": name, "sha256": pin} for role, name, pin in (
                ("source", CHECKER["SOURCE"], PINS[CHECKER["SOURCE"]]),
                ("profile", "target.json", TARGET["sha256"]),
                ("circuit", FILES["zkir"], self.pin(FILES["zkir"])),
                ("plan", FILES["plan"], self.pin(FILES["plan"])),
                ("witnessBinding", WITNESS, self.pin(WITNESS)),
                ("witnessControl", CONTROL, self.pin(CONTROL)),
                ("verifierKey", "entrypoint.verifier", self.key))]}
        self.follow_bundle()

    def pin(self, name):
        return self.row["artifactSha256"][name]

    def entry(self, role):
        return next(entry for entry in self.bundle["entries"] if entry["role"] == role)

    def follow_bundle(self):
        """Let every record name this bundle, as records of one deployment do."""
        manifest = digest(json.dumps(self.bundle).encode())
        self.native = synthetic_run.RUNS["native_audit"](
            {"profile": TARGET["name"], "entrypoint": OPERATION, "k": 9, "genesis": CHECKER["FINALITY"]["GENESIS"],
             "manifestSha256": manifest, "parametersSha256": CHECKER["FINALITY"]["SRS"],
             "circuitSha256": self.pin(FILES["zkir"]), "impactSha256": self.pin(FILES["plan"]),
             "witnessControlSha256": self.pin(CONTROL), "sourceReviewSha256": synthetic_run.SOURCE_REVIEW},
            "native", CHECKER["NATIVE"]["MOBILE"])
        self.hosts["operationProfile"].update(
            operation=OPERATION, declaration="TypedWitness.ScalarWitness", entrypointIndex=0,
            sourceSha256=PINS[CHECKER["SOURCE"]], metadataSha256=self.pin("noctium.json"),
            manifestSha256=manifest, registrySha256=REGISTRY, targetSha256=TARGET["sha256"],
            planSha256=self.pin(FILES["plan"]), bindingSha256=self.pin(FILES["binding"]))
        rebuild = self.rebuild
        rebuild["registrySha256"] = REGISTRY
        rebuild["emissionSha256"] = {f"WitnessSource/{name}": pin for name, pin in self.row["artifactSha256"].items()}
        rebuild["keyRegeneration"].update(
            verifierKeySha256=self.key, parametersSha256=CHECKER["FINALITY"]["SRS"],
            stateSha256={role: digest((ROOT / name).read_bytes()) for role, name in CHECKER["STATES"].items()},
            testSourceSha256=digest((ROOT / CHECKER["KEY_TEST"]).read_bytes()),
            cargoLockSha256=digest((ROOT / CHECKER["LOCK"]).read_bytes()))

    def check(self, root, *, function=CHECK):
        files = {name: (ROOT / name).read_bytes() for name in PINS if name != CHECKER["BUNDLE"]}
        files[CHECKER["BUNDLE"]] = json.dumps(self.bundle).encode()
        files[CHECKER["REBUILD"]] = json.dumps(self.rebuild).encode()
        for name, data in files.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
        pins = {name: digest(data) for name, data in files.items()}
        with patch.dict(CHECK.__globals__, {"PINS": pins}):
            return function({OPERATION: self.row}, self.target, self.registry, root=root)

    def raws(self):
        return {"hosts": json.dumps(self.hosts).encode(), "native": json.dumps(self.native).encode()}


class DeployedIdentityTest(unittest.TestCase):
    def setUp(self):
        self.evidence = Evidence()
        self.native, self.rebuild = self.evidence.native, self.evidence.rebuild

    def check(self):
        with TemporaryDirectory() as temporary, synthetic_run.signed_runs(self.evidence.raws()):
            return self.evidence.check(Path(temporary))

    def identity(self):
        with TemporaryDirectory() as temporary:
            return self.evidence.check(Path(temporary), function=IDENTITY)

    def refuse(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            self.check()

    def test_a_circuit_without_an_earlier_edition_is_joined(self):
        self.assertFalse([name for name in PINS if "sdk-scalar-edition" in name])
        joined = self.check()
        row = self.evidence.row
        self.assertEqual((joined["scope"], joined["releaseCredit"], joined["k"]),
                         ("retained-scalar-development-finality", False, 9))
        self.assertEqual(joined["artifactSha256"], row["artifactSha256"])
        self.assertEqual(joined["verifierKeySha256"], self.evidence.key)
        self.assertEqual(joined["bundleManifestSha256"], self.native["manifestSha256"])
        self.assertEqual(joined["compilerManifestSha256"], row["artifactSha256"]["noctium.json"])
        self.assertEqual(joined["targetProfile"], {key: TARGET[key] for key in ("name", "sha256")})
        self.assertEqual(joined["registrySha256"], REGISTRY)
        self.assertEqual(joined["receipts"], self.native["receipts"])
        self.assertEqual(joined["reportSha256"], digest(self.evidence.raws()["native"]))
        self.assertEqual(joined["stateSha256"], {
            role: digest((ROOT / path).read_bytes()) for role, path in CHECKER["STATES"].items()})

    def test_a_wrong_key_is_refused(self):
        self.evidence.entry("verifierKey")["sha256"] = "0" * 64
        self.evidence.follow_bundle()
        self.refuse("verifier key")

    def test_a_key_regenerated_from_another_build_is_refused(self):
        for field in ("verifierKeySha256", "parametersSha256", "testSourceSha256", "cargoLockSha256"):
            with self.subTest(field=field), \
                    patch.dict(self.rebuild["keyRegeneration"], {field: "0" * 64}):
                self.refuse("verifier key")

    def test_a_wrong_circuit_or_other_compiled_file_is_refused(self):
        artifacts = self.evidence.row["artifactSha256"]
        for name in artifacts:
            with self.subTest(name=name), patch.dict(artifacts, {name: "0" * 64}):
                self.refuse("scalar artifacts")
        for name in artifacts:
            with self.subTest(missing=name):
                self.evidence.row["artifactSha256"] = {key: pin for key, pin in artifacts.items() if key != name}
                self.refuse("scalar artifacts")

    def test_a_bundle_of_another_circuit_is_refused(self):
        original = copy.deepcopy(self.evidence.bundle)
        for role in ("source", "profile", "circuit", "plan", "witnessBinding", "witnessControl"):
            for field in ("sha256", "name"):
                with self.subTest(role=role, field=field):
                    self.evidence.bundle = copy.deepcopy(original)
                    self.evidence.entry(role)[field] = "0" * 64
                    self.evidence.follow_bundle()
                    self.refuse("bundle and compiled operation")

    def test_a_bundle_with_missing_repeated_or_old_content_is_refused(self):
        original = copy.deepcopy(self.evidence.bundle)
        key = self.evidence.entry("verifierKey")
        circuit = self.evidence.entry("circuit")

        def without(role):
            return [entry for entry in original["entries"] if entry["role"] != role]

        variants = {
            "no key": {**original, "entries": without("verifierKey")},
            "no circuit": {**original, "entries": without("circuit")},
            "two keys": {**original, "entries": [*original["entries"], key]},
            "two circuits": {**original, "entries": [{**circuit, "sha256": "0" * 64}, *original["entries"]]},
            "old target": {**original, "profile": "midnight-ledger-9-zkir-3.2.1"},
        }
        for name, bundle in variants.items():
            with self.subTest(name=name):
                self.evidence.bundle = bundle
                self.evidence.follow_bundle()
                self.refuse("bundle and compiled operation")

    def test_the_build_needs_no_run_and_names_none(self):
        joined = self.identity()
        self.assertEqual(joined["verifierKeySha256"], self.evidence.key)
        self.assertEqual(set(joined["evidenceSha256"]), set(PINS))
        self.assertTrue(joined.keys().isdisjoint({"receipts", "genesis", "k", "reportSha256", "releaseCredit"}))

    def test_an_unsigned_missing_or_changed_run_is_no_deployment(self):
        raws = self.evidence.raws()
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            with synthetic_run.signed_parts(synthetic_run.UNSIGNED), self.assertRaisesRegex(
                scalar_review.NotSigned, "the source part of the ScalarWitness review is not signed"
            ):
                self.evidence.check(root)
            for run in raws:
                others = {name: raw for name, raw in raws.items() if name != run}
                with self.subTest(unsigned=run), synthetic_run.signed_runs(others), \
                        self.assertRaisesRegex(
                            scalar_review.NotSigned, "review does not sign the run"
                        ):
                    self.evidence.check(root)
                with self.subTest(changed=run), synthetic_run.signed_runs(raws):
                    Path(scalar_review.RUNS[run]).write_bytes(raws[run] + b" ")
                    with self.assertRaisesRegex(ValueError, "changed after it was signed"):
                        self.evidence.check(root)
            with synthetic_run.signed_runs(raws, synthetic_run.OLDER_SOURCE_PART), \
                    self.assertRaisesRegex(ValueError, "SDKScalarPolicy.lean changed after"):
                self.evidence.check(root)

    def test_a_native_run_of_another_deployment_is_refused(self):
        fields = ("profile", "genesis", "entrypoint", "manifestSha256", "parametersSha256",
                  "circuitSha256", "impactSha256", "witnessControlSha256")
        for field in fields:
            with self.subTest(field=field), patch.dict(self.native, {field: "0" * 64}):
                self.refuse("native ScalarWitness audit")
        for size in (0, 9.0, "9", True):
            with self.subTest(k=size), patch.dict(self.native, {"k": size}):
                self.refuse("circuit size")
        with patch.dict(self.native, preflightOnly=True):
            self.refuse("native ScalarWitness audit")

    def test_hosts_of_another_deployment_are_refused(self):
        operation = self.evidence.hosts["operationProfile"]
        for field in tuple(operation):
            with self.subTest(field=field), patch.dict(operation, {field: "0" * 64}):
                self.refuse("bundle manifest and compiler metadata")

    def test_receipts_of_another_contract_or_run_are_refused(self):
        receipts = self.native["receipts"]
        with patch.dict(receipts["rust"], call=receipts["cpp"]["call"]):
            self.refuse("finality evidence")
        for role in ("deployment", "call"):
            with self.subTest(role=role), patch.dict(receipts["rust"][role], contractStateSha256="0" * 64):
                self.refuse("finality evidence")
        with patch.dict(self.native["starts"]["rust"], height="8"):
            self.refuse("finality evidence")
        with patch.dict(receipts, rust=receipts["cpp"]):
            self.refuse("reused contract")

    def test_another_target_registry_or_entrypoint_is_refused(self):
        for field in ("name", "ledger", "zkir", "sha256"):
            with self.subTest(field=field), patch.dict(self.evidence.target, {field: "other"}):
                self.refuse("target or registry")
        self.evidence.registry = "0" * 64
        self.refuse("target or registry")
        self.evidence.registry = REGISTRY
        for field, value in (("index", False), ("index", 1), ("operation", "TypedWitness.PairWitness.claim"),
                             ("circuit", "TypedWitness.pairRelation"), ("sourceSha256", "0" * 64)):
            with self.subTest(field=field, value=value), patch.dict(self.evidence.row, {field: value}):
                self.refuse("scalar subject")

    def test_a_changed_or_linked_file_is_refused(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            self.evidence.check(root, function=IDENTITY)
            pins = {name: digest((root / name).read_bytes()) for name in PINS}
            with patch.dict(CHECK.__globals__, {"PINS": pins}):
                for name in PINS:
                    path = root / name
                    original = path.read_bytes()
                    path.write_bytes(original + b" ")
                    with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed " + name):
                        CHECKER["read_inputs"](root)
                    path.unlink()
                    path.symlink_to(ROOT / name)
                    with self.subTest(link=name), self.assertRaisesRegex(ValueError, "missing regular file " + name):
                        CHECKER["read_inputs"](root)
                    path.unlink()
                    path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
