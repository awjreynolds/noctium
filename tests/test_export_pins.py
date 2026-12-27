"""Check that a pin of a proof export cannot be added, moved or copied unnoticed. No Lean."""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-export-pins.py"))
PIN, REPORT, NEW = "a1" * 32, "b2" * 32, "c3" * 32
CHECKER = "scripts/proofs/check-vault-evidence.py"
SCHEDULE = "on:\n  schedule:\n    - cron: '43 4 * * 2'\n  workflow_dispatch:\n"
FILES = {
    CHECKER: f'REPORT = "{REPORT}"\nPROOFS = "{PIN}"\nINPUTS = {{\n    "proofs/A.lean":\n'
             f'        "{REPORT}",\n}}\n',
    "scripts/proofs/replay-vault.sh": "python3 scripts/proofs/check-$stem-evidence.py\n",
    "scripts/proofs/keys.py": f'VERIFIER = "{REPORT}"\n',
    "scripts/noctium-dev-env.sh": "",
    "docs/vault.md": f"The export is `{PIN}`.\n",
    ".github/workflows/proofs.yml": SCHEDULE + "run: bash scripts/proofs/replay-vault.sh\n",
    ".github/workflows/other.yml": SCHEDULE + "run: true\n",
}


class ExportPins(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for name, text in FILES.items():
            self.write(name, text)
        self.replay = {"command": "bash scripts/proofs/replay-vault.sh", "workflow": "proofs.yml",
                       "pins": {CHECKER: ["PROOFS"]}}
        self.record = {"replays": {"vault": self.replay},
                       "copies": {CHECKER + ":PROOFS": ["docs/vault.md"]},
                       "otherLabels": ["REPORT"], "records": [],
                       "filesWithoutExportPin": ["scripts/proofs/keys.py"]}

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def refuse(self, *expected):
        faults = [fault for check in ("unlisted", "changed", "unreached")
                  for fault in CHECK[check](self.root, self.record)]
        self.assertEqual(faults, [*expected])

    def test_complete_list(self):
        self.refuse()

    def test_new_pin_in_a_listed_file(self):
        self.write(CHECKER, FILES[CHECKER] + f'RETRY_PROOFS = "{NEW}"\n')
        self.refuse(f"{CHECKER}: RETRY_PROOFS is not in the list")

    def test_new_pin_with_a_used_name(self):
        self.write(CHECKER, FILES[CHECKER] + f'CASE = dict(\n    PROOFS="{NEW}")\n')
        self.refuse(f"{CHECKER}: PROOFS#2 is not in the list")

    def test_new_file_with_a_digest(self):
        self.write("scripts/proofs/check-new.py", f'ANY = "{NEW}"\n')
        self.refuse("scripts/proofs/check-new.py: the file has digests and is not in the list")

    def test_new_pin_in_a_file_without_export_pin(self):
        self.write("scripts/proofs/keys.py", FILES["scripts/proofs/keys.py"] + f'MODEL = "{NEW}"\n')
        self.refuse("scripts/proofs/keys.py: MODEL can be a proof export and is not in the list")

    def test_new_pin_outside_the_proof_scripts(self):
        for name, text in (("tests/check.sh", f"echo '{NEW}  model.ndjson'\n"),
                           ("tests/new.json", f'{{"proofExportSha256": "{NEW}"}}'),
                           ("sdk/check.mjs", f'const PROOFS =\n  "{NEW}"\n')):
            with self.subTest(name=name):
                self.write(name, text)
                fault, = CHECK["unlisted"](self.root, self.record)
                self.assertIn(f"{name}: ", fault)
                (self.root / name).unlink()

    def test_new_digest_file(self):
        self.write("proofs/Vault.model.sha256", NEW + "\n")
        self.refuse("proofs/Vault.model.sha256: the file is not in the list")

    def test_json_record_needs_one_label(self):
        self.write("tests/corpus.json",
                   f'[{{"modelSha256": "{PIN}"}},\n{{"modelSha256": "{NEW}"}}]')
        self.write("scripts/proofs/replay-vault.sh",
                   FILES["scripts/proofs/replay-vault.sh"] + "cat tests/corpus.json\n")
        self.replay["pins"]["tests/corpus.json"] = ["modelSha256"]
        self.refuse()

    def test_removed_pin(self):
        self.write(CHECKER, FILES[CHECKER].replace("PROOFS =", "SOURCE ="))
        self.record["copies"] = {}
        self.refuse(f"{CHECKER}: SOURCE is not in the list",
                    f"{CHECKER}: the listed pin PROOFS is gone")

    def test_old_copy(self):
        self.write(CHECKER, FILES[CHECKER].replace(PIN, NEW))
        self.refuse(f"docs/vault.md: the copy of {CHECKER}:PROOFS has another value")

    def test_old_copy_in_the_file_of_the_pin(self):
        self.write(CHECKER, f'"""\n{PIN}, exported"""\n' + FILES[CHECKER])
        self.record["otherLabels"].append("")
        self.record["copies"] = {CHECKER + ":PROOFS": [CHECKER]}
        self.refuse()
        self.write(CHECKER, f'"""\n{PIN}, exported"""\n' + FILES[CHECKER].replace(PIN, NEW))
        self.refuse(f"{CHECKER}: the copy of {CHECKER}:PROOFS has another value")

    def test_file_that_no_longer_has_a_digest(self):
        self.write("scripts/proofs/keys.py", "")
        self.refuse("scripts/proofs/keys.py: the file has no digest, remove it from the list")

    def test_command_that_does_not_reach_the_pin(self):
        self.write("scripts/proofs/replay-vault.sh", "true\n")
        self.refuse(f"vault: the command does not reach {CHECKER}")

    def test_workflow_that_does_not_run_the_replay(self):
        self.replay["workflow"] = "other.yml"
        self.refuse("vault: other.yml does not run bash scripts/proofs/replay-vault.sh")

    def test_replay_without_workflow(self):
        del self.replay["workflow"]
        self.refuse("vault: name its workflow in either workflow or rebuildIn")

    def test_replay_that_a_workflow_must_name(self):
        self.replay["rebuildIn"] = self.replay.pop("workflow")
        self.refuse("vault: proofs.yml does not name it after --rebuild")
        self.write(".github/workflows/proofs.yml",
                   SCHEDULE + "run: scripts/proofs/check-export-pins.py --rebuild other vault\n")
        self.refuse()

    def test_foundation_requires_manual_dispatch_and_replay(self):
        name = "foundation-source-evidence.yml"
        path = ".github/workflows/" + name
        self.replay["workflow"] = name
        run = "run: bash scripts/proofs/replay-vault.sh\n"
        self.write(path, "on:\n  workflow_dispatch:\n" + run)
        self.refuse()
        for start in ("on:\n  # workflow_dispatch:\n", "on:\n  push:\n", SCHEDULE,
                      "on:\n  workflow_dispatch:\n  schedule:\n    - cron: '43 4 * * 2'\n"):
            with self.subTest(start=start):
                self.write(path, start + run)
                self.refuse(f"vault: {name} requires manual dispatch")
        self.write(path, "on:\n  workflow_dispatch:\n# " + run)
        self.refuse(f"vault: {name} does not run bash scripts/proofs/replay-vault.sh")

    def test_deployment_model_is_bound_to_reviewed_record(self):
        name = "tests/deployment57-public/deployment.json"
        data = f'{{"modelSha256": "{PIN}"}}'
        self.write(name, data)
        self.record["records"].append(name)
        pins = json.loads((ROOT / "scripts/record-pins/private-claim.json").read_bytes())
        pins["deployment"] = hashlib.sha256(data.encode()).hexdigest()
        self.write("scripts/record-pins/private-claim.json", json.dumps(pins))
        self.refuse()
        self.write(name, data.replace(PIN, NEW))
        self.refuse(f"{name}: the deployment differs from its reviewed digest")

    def test_manifest_record_matches_both_its_owner_and_its_fixture(self):
        name = "scripts/record-pins/private-claim-manifest.sha256"
        owner = "scripts/record-pins/private-claim.json"
        fixture = "tests/fixtures/claim-manifests/deployment.json"
        pins = json.loads((ROOT / owner).read_bytes())
        pins["nativeManifest"] = hashlib.sha256(b"manifest").hexdigest()
        self.record["records"].append(name)
        self.write(name, pins["nativeManifest"])
        self.write(owner, json.dumps(pins))
        self.write(fixture, "manifest")
        self.refuse()
        for path in (name, fixture, owner):
            previous = (self.root / path).read_text()
            self.write(path, NEW if path != owner else json.dumps(pins | {"nativeManifest": NEW}))
            self.refuse(f"{name}: the manifest differs from its reviewed digest")
            self.write(path, previous)

    def test_workflow_without_schedule(self):
        run = "run: bash scripts/proofs/replay-vault.sh\n"
        for start in ("on:\n  workflow_dispatch:\n", SCHEDULE.replace("  ", "  # ")):
            with self.subTest(start=start):
                self.write(".github/workflows/proofs.yml", start + run)
                self.refuse("vault: proofs.yml has no schedule")

    def test_workflow_that_runs_the_script_for_another_replay(self):
        self.replay["command"] += " mint"
        self.write(".github/workflows/proofs.yml",
                   SCHEDULE + "run: bash scripts/proofs/replay-vault.sh claim\n")
        self.refuse("vault: proofs.yml does not run bash scripts/proofs/replay-vault.sh mint")

    def test_step_in_a_comment(self):
        self.write(".github/workflows/proofs.yml",
                   SCHEDULE + "  # run: bash scripts/proofs/replay-vault.sh\n")
        self.refuse("vault: proofs.yml does not run bash scripts/proofs/replay-vault.sh")

    def test_rebuild_reports_each_failure_and_continues(self):
        output = hashlib.sha256(b"export\n").hexdigest()
        self.write("docs/output.md", output)
        replays = {"stale": {"command": "echo changed pin; false"},
                   "good": {"command": "echo export > {new}", "outputPinnedIn": "docs/output.md"},
                   "output": {"command": "echo other > {new}", "outputPinnedIn": "docs/output.md"}}
        shown = io.StringIO()
        with contextlib.redirect_stdout(shown):
            failed = CHECK["rebuild"](self.root, {"replays": replays}, replays)
        self.assertEqual(failed, ["stale", "output"])
        self.assertRegex(shown.getvalue(), r"FAILED stale \d+ s\nchanged pin\nok good \d+ s\n")
        self.assertIn("docs/output.md does not have the digest", shown.getvalue())


if __name__ == "__main__":
    unittest.main()
