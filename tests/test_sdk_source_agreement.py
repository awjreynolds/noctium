"""Check source agreement replay and pins without starting Lean."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-source-agreement.py"))
GLOBALS = CHECK["replay"].__globals__
PROFILES = CHECK["PROFILES"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
EXPECTED = {
    "constructor-agreement": (
        "SDKConstructorElaborationAgreement", "ConstructorPreflight", "SDKConstructorSource",
        ("initializer_agreement", "inspect_agreement"),
    ),
    "pair-source": (
        "SDKPairSource", "WitnessSource", "SDKPairSource",
        ("exact_circuit", "exact_declaration", "execution", "refusal_iff"),
    ),
    "caller-source": (
        "SDKCallerSource", "WitnessSource", "SDKCallerSource",
        ("exact_declaration", "inspection", "route_preserved", "dispatch_rejected", "crossed_arguments"),
    ),
}

SUPPORT = {
    "constructor-agreement": {
        "proofs/SDKConstructorSource.lean",
        "proofs/SDKInitializerElaboration.lean",
        "proofs/SDKConstructorInspectVerification.lean",
    },
    "pair-source": {
        "proofs/SDKPairArgumentsElaboration.lean",
        "proofs/SDKPairProvider.lean",
    },
    "caller-source": {"proofs/SDKPairCallerVerification.lean"},
}


def roots_for(scope):
    module, _, _, names = EXPECTED[scope]
    return [f"Noctium.{module}.{name}" for name in names]


def pinned_paths(profile):
    return [profile["SOURCE"], profile["FRAME"], profile["RETAINED"], *profile["SUPPORT"]]


class SDKSourceAgreement(unittest.TestCase):
    def check_profile_paths(self):
        for scope, (_, fixture, _, _) in EXPECTED.items():
            with self.subTest(scope=scope):
                self.assertEqual(PROFILES[scope]["FRAME"], f"contracts/{fixture}.lean")

    def test_retained_profile_paths(self):
        self.check_profile_paths()

    def test_retained_profiles(self):
        self.check_profile_paths()
        self.assertEqual(set(PROFILES), set(EXPECTED))
        for scope, (module, _, driver, _) in EXPECTED.items():
            with self.subTest(scope=scope):
                profile = PROFILES[scope]
                self.assertEqual(profile["SOURCE"], f"proofs/{module}.lean")
                self.assertEqual(profile["DRIVER"], f"scripts/proofs/{driver}.lean")
                self.assertEqual(set(profile["SUPPORT"]), SUPPORT[scope] | {profile["DRIVER"]})
                self.assertEqual(profile["MODEL"], CHECK["VERIFY"]["MODEL"])
                self.assertRegex(profile["PROOFS"], r"^[a-f0-9]{64}$")
                self.assertEqual(profile["RETAINED"], f"docs/development/sdk-{scope}.json")
                CHECK["check_inputs"](profile)
                report = json.loads((ROOT / profile["RETAINED"]).read_bytes())
                self.assertEqual([row["declaration"] for row in report["evidence"]], roots_for(scope))
        for pin in ("REPORT", "PROOFS"):
            self.assertEqual(len({profile[pin] for profile in PROFILES.values()}), len(PROFILES))

    def copy_inputs(self, base, profile):
        for name in pinned_paths(profile):
            path = base / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((ROOT / name).read_bytes())

    def test_each_input_missing_or_changed(self):
        for scope, profile in PROFILES.items():
            with tempfile.TemporaryDirectory() as tmp:
                base = Path(tmp)
                self.copy_inputs(base, profile)
                with patch.dict(GLOBALS, ROOT=base):
                    CHECK["check_inputs"](profile)
                    for name in pinned_paths(profile):
                        path = base / name
                        original = path.read_bytes()
                        with self.subTest(scope=scope, name=name):
                            path.unlink()
                            with self.assertRaisesRegex(FileNotFoundError, path.name):
                                CHECK["check_inputs"](profile)
                            path.write_bytes(original + b"\n")
                            with self.assertRaisesRegex(ValueError, path.name.replace(".", r"\.")):
                                CHECK["check_inputs"](profile)
                            path.write_bytes(original)
                    CHECK["check_inputs"](profile)

    def test_replay_rejects_changed_fixture_before_invoking_lean(self):
        scope = "caller-source"
        profile = PROFILES[scope]
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            self.copy_inputs(base, profile)
            fixture = base / profile["FRAME"]
            fixture.write_bytes(fixture.read_bytes() + b"\n")
            with patch.dict(GLOBALS, ROOT=base), patch("subprocess.run") as run:
                with self.assertRaisesRegex(ValueError, r"Changed observer input WitnessSource\.lean"):
                    CHECK["replay"](base, "leanexport", scope)
                run.assert_not_called()

    def run_replay(self, scope, *, report_scope=None, change=None):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            scratch = base / "scratch"
            scratch.mkdir()
            module, _, _, _ = EXPECTED[scope]
            directory = scratch / scope
            model = directory / f"{scope}-model.ndjson"
            proofs = directory / f"{scope}-proofs.ndjson"
            report = directory / "report.json"
            model_bytes = b'{"model":"fixture"}\n'
            proof_bytes = json.dumps({"scope": scope}).encode() + b"\n"
            retained = (ROOT / PROFILES[report_scope or scope]["RETAINED"]).read_bytes()
            profile = {**PROFILES[scope], "MODEL": sha256(model_bytes).hexdigest(),
                       "PROOFS": sha256(proof_bytes).hexdigest()}
            self.copy_inputs(base, profile)
            lean = ["lean", "-DElab.async=false", "-DwarningAsError=true"]
            calls = []

            def run(command, *, stdout=None, cwd=None, check):
                calls.append(command)
                self.assertIs(check, True)
                step = len(calls)
                if step == 1:
                    target = scratch / "imports" / "proofs" / f"{module}.olean"
                    self.assertEqual(command, [*lean, "-o", target, profile["SOURCE"]])
                    self.assertEqual(cwd, base)
                    self.assertEqual(stdout is None, scope == "pair-source")
                if step == 2:
                    self.assertEqual(command, [*lean, profile["DRIVER"]])
                    self.assertEqual(cwd, base)
                    self.assertEqual(stdout is not None, scope == "pair-source")
                if step <= 2 and stdout is not None:
                    self.assertEqual(stdout.name, str(report))
                    stdout.write(retained)
                if step in (3, 4):
                    names = AXIOMS if step == 3 else [*roots_for(scope), *AXIOMS]
                    output = model if step == 3 else proofs
                    self.assertEqual(command, ["leanexport", f"proofs.{module}", "--", *names])
                    self.assertEqual(stdout.name, str(output))
                    raw = model_bytes if step == 3 else proof_bytes
                    stdout.write(raw + b" " if change == output.name else raw)
                if step == 5:
                    self.assertEqual(command, [
                        "lean", "--run", "scripts/proofs/AuditObserverExport.lean",
                        report, model, proofs,
                    ])
                    if change == "source":
                        (base / profile["SOURCE"]).write_bytes(b"changed during replay")
                    if change == "driver":
                        (base / profile["DRIVER"]).write_bytes(b"changed during replay")
                    if change == "report":
                        report.write_bytes(retained + b" ")

            with patch.dict(GLOBALS, ROOT=base, PROFILES={scope: profile}), patch("subprocess.run", side_effect=run):
                if report_scope:
                    with self.assertRaisesRegex(ValueError, r"Changed observer input report\.json"):
                        CHECK["replay"](scratch, "leanexport", scope)
                    self.assertEqual(len(calls), 2)
                elif change:
                    name, expected_steps = {
                        model.name: (model.name, 3),
                        proofs.name: (proofs.name, 4),
                        "source": (Path(profile["SOURCE"]).name, 5),
                        "driver": (Path(profile["DRIVER"]).name, 5),
                        "report": (report.name, 5),
                    }[change]
                    with self.assertRaisesRegex(ValueError, name.replace(".", r"\.")):
                        CHECK["replay"](scratch, "leanexport", scope)
                    self.assertEqual(len(calls), expected_steps)
                else:
                    CHECK["replay"](scratch, "leanexport", scope)
                    self.assertEqual(len(calls), 5)

    def test_replay_invokes_each_driver_and_exports_exact_roots(self):
        for scope in EXPECTED:
            with self.subTest(scope=scope):
                self.run_replay(scope)

    def test_swapped_report_rejected_before_export(self):
        for scope, swapped in (("pair-source", "caller-source"), ("caller-source", "pair-source")):
            with self.subTest(scope=scope, swapped=swapped):
                self.run_replay(scope, report_scope=swapped)

    def test_wrong_model_or_proof_export_rejected_before_audit(self):
        for kind in ("model", "proofs"):
            with self.subTest(kind=kind):
                self.run_replay("pair-source", change=f"pair-source-{kind}.ndjson")

    def test_replay_rechecks_inputs_and_report_after_audit(self):
        for change in ("source", "driver", "report"):
            with self.subTest(change=change):
                self.run_replay("caller-source", change=change)


if __name__ == "__main__":
    unittest.main()
