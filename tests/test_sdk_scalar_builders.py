"""Check the two-builder ScalarWitness comparison with synthetic records and small files."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/compare-sdk-scalar-builders.py"
TOOL = runpy.run_path(str(SCRIPT))
GLOBALS = TOOL["compare"].__globals__
PINS = TOOL["reviewed_pins"]()
REVIEWED = json.loads((ROOT / TOOL["ZKIR"]).read_bytes())


def synthetic(provider):
    """Shape a record for the validator. These values are not build evidence."""
    hosted = provider == "github-actions"
    run = {"provider": provider, "runId": "1"}
    if hosted:
        run.update(repository="owner/repository", workflow="qualification", job="sdk",
                   attempt="1", runnerImage="ubuntu24-1")
    return {
        "schemaVersion": 1, "scope": TOOL["SCOPE"], "operation": TOOL["OP"], "releaseApproved": False,
        "source": {"commit": "a" * 40, "tree": "b" * 40},
        "builder": {
            "run": run,
            "platform": {"system": "Linux" if hosted else "Darwin", "release": "1",
                         "machine": "x86_64" if hosted else "arm64"},
            "toolchain": {"lean": "Lean " + TOOL["COLD"]["LEAN"], "leanRevision": TOOL["COLD"]["LEAN"],
                          "python": "3", "zkirBinarySha256": ("c" if hosted else "d") * 64,
                          "zkirCargoLockSha256": REVIEWED["cargoLockSha256"],
                          "zkirHost": "linux-x64" if hosted else "darwin-arm64",
                          "zkirRevision": REVIEWED["revision"], "zkirRust": REVIEWED["rust"]}},
        "inputs": dict(PINS["inputs"]),
        "outputs": {name: {"bytes": 10, "sha256": pin} for name, pin in PINS["outputs"].items()},
    }


def changed(pin):
    return ("0" if pin[0] != "0" else "1") + pin[1:]


def objects(value, path=()):
    if isinstance(value, dict):
        yield path
        for key, child in value.items():
            yield from objects(child, (*path, key))


def at(value, path):
    for key in path:
        value = value[key]
    return value


class BuilderComparison(unittest.TestCase):
    def setUp(self):
        self.mac, self.linux = synthetic("local"), synthetic("github-actions")

    def refuses(self, reason, first=None, second=None):
        with self.assertRaisesRegex(ValueError, reason):
            TOOL["compare"](first or self.mac, second or self.linux, PINS)

    def test_equal_records_match_in_either_order(self):
        result = TOOL["compare"](self.mac, self.linux, PINS)
        self.assertEqual(result, TOOL["compare"](self.linux, self.mac, PINS))
        self.assertEqual((result["matchedInputs"], result["matchedOutputs"]), (4, 11))
        self.assertIs(result["releaseApproved"], False)
        self.assertIs(result["independence"]["sameOwner"], True)
        self.assertEqual([item["run"]["provider"] for item in result["builders"]], ["github-actions", "local"])

    def test_each_differing_value_is_named(self):
        for name in self.linux["outputs"]:
            for key, value in (("sha256", changed(PINS["outputs"][name])), ("bytes", 11)):
                with self.subTest(output=name, key=key):
                    other = copy.deepcopy(self.linux)
                    other["outputs"][name][key] = value
                    self.refuses(f"disagree on outputs: {name}$", second=other)
        for name, pin in PINS["inputs"].items():
            with self.subTest(input=name):
                other = copy.deepcopy(self.linux)
                other["inputs"][name] = changed(pin)
                self.refuses(f"disagree on inputs: {name}$", second=other)

    def test_matching_records_still_need_the_reviewed_pins(self):
        for group, values in PINS.items():
            for name, pin in values.items():
                with self.subTest(group=group, name=name):
                    records = copy.deepcopy((self.mac, self.linux))
                    for value in records:
                        if group == "inputs":
                            value[group][name] = changed(pin)
                        else:
                            value[group][name]["sha256"] = changed(pin)
                    self.refuses(f"matching {group} differ from reviewed pins: {name}$", *records)

    def test_missing_and_extra_fields_are_refused_even_when_shared(self):
        # The run provider selects the expected run fields, so its own absence has a separate reason.
        for path in objects(self.linux):
            for key in (*at(self.linux, path), "unexpected"):
                with self.subTest(path=path, key=key):
                    records = copy.deepcopy((self.mac, self.linux))
                    for value in records:
                        target = at(value, path)
                        if key == "unexpected":
                            target[key] = "value"
                        else:
                            target.pop(key, None)
                    self.refuses("missing|unknown run provider", *records)
                    self.refuses("missing|unknown run provider", second=records[1])

    def test_two_records_from_one_builder_are_refused(self):
        for provider in ("local", "github-actions"):
            first, second = synthetic(provider), synthetic(provider)
            second["builder"]["run"]["runId"] = "2"
            second["builder"]["toolchain"]["zkirBinarySha256"] = "e" * 64
            self.refuses("same builder", first, second)
        self.linux["builder"]["toolchain"]["zkirBinarySha256"] = "d" * 64
        self.refuses("same native binary")

    def test_relabelled_platform_is_refused(self):
        self.mac["builder"]["run"] = dict(self.linux["builder"]["run"], runId="2")
        self.refuses("unsupported builder platform")
        self.linux["builder"]["toolchain"]["zkirHost"] = "darwin-arm64"
        self.refuses("unsupported builder platform", synthetic("local"))

    def test_source_revision_must_match(self):
        for name in ("commit", "tree"):
            other = copy.deepcopy(self.linux)
            other["source"][name] = "f" * 40
            self.refuses("different source revisions", second=other)
            other["source"][name] = "main"
            self.refuses("invalid digest", second=other)

    def test_changed_toolchain_and_claims_are_refused(self):
        for path, value, reason in (
                (("builder", "toolchain", "leanRevision"), "0" * 40, "different Lean"),
                (("builder", "toolchain", "lean"), "Lean", "different Lean"),
                (("builder", "toolchain", "zkirRevision"), "0" * 40, "different ZKIR"),
                (("builder", "toolchain", "zkirRust"), "1.99.0", "different ZKIR"),
                (("builder", "toolchain", "zkirCargoLockSha256"), "0" * 64, "different ZKIR"),
                (("builder", "run", "runId"), "", "empty builder identity"),
                (("releaseApproved",), True, "unexpected record"),
                (("schemaVersion",), True, "unexpected record"),
                (("operation",), "TypedWitness.PairWitness.claim", "unexpected record"),
                (("outputs", "verifierKey", "bytes"), True, "invalid size"),
                (("outputs", "verifierKey", "sha256"), "A" * 64, "invalid digest")):
            with self.subTest(path=path):
                records = copy.deepcopy((self.mac, self.linux))
                for record in records:
                    at(record, path[:-1])[path[-1]] = value
                self.refuses(reason, *records)

    def test_command_line_rejects_duplicates_and_unknown_revisions(self):
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()

        source = {"commit": git("rev-parse", "HEAD"), "tree": git("rev-parse", "HEAD^{tree}")}
        with tempfile.TemporaryDirectory() as directory:
            paths = [Path(directory) / name for name in ("mac.json", "linux.json")]

            def run(tree=source["tree"], prefix=""):
                for path, value in zip(paths, (self.mac, self.linux), strict=True):
                    text = json.dumps({**value, "source": {**source, "tree": tree}})
                    path.write_text(text.replace("{", "{" + prefix, 1))
                return subprocess.run([sys.executable, "-B", SCRIPT, "compare", *paths],
                                      capture_output=True, text=True)

            result = run()
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout)["recordSha256"],
                             sorted(hashlib.sha256(path.read_bytes()).hexdigest() for path in paths))
            for arguments, reason in (({"tree": "0" * 40}, "tree does not belong"),
                                      ({"prefix": '"schemaVersion": 1, '}, "duplicate_json_key")):
                result = run(**arguments)
                self.assertEqual((result.returncode, result.stdout), (1, ""))
                self.assertIn(reason, result.stderr)


class BuilderRecord(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        root = Path(scratch.name)
        self.args = argparse.Namespace(**{name: root / name for name in
                                          ("compiled", "fixture", "report", "zkir", "srs")})
        self.files = {}
        for directory, paths in ((self.args.compiled, TOOL["COMPILED"]), (self.args.fixture, TOOL["KEYS"]),
                                 (self.args.report, TOOL["REPORTS"])):
            for name, path in paths.items():
                self.files[name] = directory / path
                self.write(self.files[name], name)
        self.write(self.args.srs, "parameters")
        self.write(self.args.fixture / "circuit/entrypoint.zkir", "circuit")
        self.write(self.args.zkir / "bin/zkir", "compiler")
        self.manifest = {"binarySha256": hashlib.sha256(b"compiler").hexdigest(),
                         "cargoLockSha256": "lock", "host": "host", "revision": "revision", "rust": "rust"}
        self.write(self.args.zkir / "build-manifest.json", json.dumps(self.manifest))

    @staticmethod
    def write(path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def record(self):
        with patch.dict("os.environ", {"GITHUB_ACTIONS": ""}):
            return TOOL["record"](self.args, {"commit": "a" * 40, "tree": "b" * 40})

    def test_every_output_is_hashed_from_its_own_file(self):
        value = self.record()
        for name in self.files:
            self.assertEqual(value["outputs"][name],
                             {"bytes": len(name), "sha256": hashlib.sha256(name.encode()).hexdigest()})
        self.assertEqual(value["inputs"]["parameters"], hashlib.sha256(b"parameters").hexdigest())
        self.assertEqual({**value["inputs"], "parameters": PINS["inputs"]["parameters"]}, PINS["inputs"])
        # Fixture bytes must reach the comparison and fail there. Recording never consults a pin.
        self.assertNotEqual(value["outputs"]["verifierKey"]["sha256"], PINS["outputs"]["verifierKey"])

    def test_key_paths_match_the_reviewed_roles(self):
        bundle = json.loads((ROOT / TOOL["KEYS_MANIFEST"]).read_bytes())
        names = {row["role"]: row["name"] for row in bundle["entries"]}
        self.assertEqual({role: Path(path).name for role, path in TOOL["KEYS"].items()},
                         {role: names[role] for role in ("proverKey", "verifierKey")})
        self.assertEqual({role: PINS["outputs"][role] for role in TOOL["KEYS"]},
                         {row["role"]: row["sha256"] for row in bundle["entries"] if row["role"] in TOOL["KEYS"]})

    def test_unusable_outputs_are_refused(self):
        for name, path in self.files.items():
            with self.subTest(name=name):
                original = path.read_text()
                path.unlink()
                with self.assertRaisesRegex(ValueError, "regular file"):
                    self.record()
                path.symlink_to(self.args.srs)
                with self.assertRaisesRegex(ValueError, "regular file"):
                    self.record()
                path.unlink()
                for data in ("", "x" * (TOOL["LIMIT"] + 1)):
                    path.write_text(data)
                    with self.assertRaisesRegex(ValueError, "empty or oversized"):
                        self.record()
                path.write_text(original)

    def test_keys_and_compiler_must_match_their_provenance(self):
        circuit = self.args.fixture / "circuit/entrypoint.zkir"
        circuit.write_text("another")
        with self.assertRaisesRegex(ValueError, "another circuit"):
            self.record()
        circuit.write_text("circuit")
        (self.args.zkir / "bin/zkir").write_text("replaced")
        with self.assertRaisesRegex(ValueError, "build manifest"):
            self.record()

    def test_run_identity_comes_from_the_runner(self):
        env = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted", "GITHUB_SHA": "a" * 40,
               "GITHUB_REPOSITORY": "owner/repository", "GITHUB_WORKFLOW": "qualification", "GITHUB_JOB": "sdk",
               "GITHUB_RUN_ID": "7", "GITHUB_RUN_ATTEMPT": "2", "ImageOS": "ubuntu24", "ImageVersion": "1"}
        run = TOOL["run_identity"](env, "a" * 40)
        self.assertEqual(run.keys(), TOOL["RUN_FIELDS"]["github-actions"])
        self.assertEqual((run["runId"], run["attempt"], run["runnerImage"]), ("7", "2", "ubuntu24-1"))
        with self.assertRaisesRegex(ValueError, "dispatched revision"):
            TOOL["run_identity"](env, "b" * 40)
        with self.assertRaisesRegex(ValueError, "GitHub-hosted"):
            TOOL["run_identity"]({**env, "RUNNER_ENVIRONMENT": "self-hosted"}, "a" * 40)
        self.assertEqual(TOOL["run_identity"]({}, "a" * 40).keys(), TOOL["RUN_FIELDS"]["local"])

    def test_modified_checkout_is_refused(self):
        with patch.dict(GLOBALS, git=lambda *args: " M file" if args[0] == "status" else "a" * 40):
            with self.assertRaisesRegex(ValueError, "clean checkout"):
                TOOL["checkout"]()

    def test_hosted_job_uploads_only_the_public_records(self):
        workflow = (ROOT / ".github/workflows/sdk-linux-qualification.yml").read_text()
        steps = workflow.split("\n      - ")
        recording, = [i for i, step in enumerate(steps) if "compare-sdk-scalar-builders.py record" in step]
        replay, = [i for i, step in enumerate(steps) if "test/localnet.py" in step]
        uploads = [i for i, step in enumerate(steps) if "actions/upload-artifact@" in step]
        self.assertEqual(workflow.count("actions/upload-artifact@"), 4)
        self.assertEqual(len(uploads), 4)
        self.assertLess(replay, recording)
        self.assertEqual(uploads[0], recording + 1)
        expected = (
            ("Upload the ScalarWitness builder record", "scalar-builder-linux", ["scalar-builder-linux.json"]),
            ("Upload the Chrome report", "host-conformance-browser", ["browser.json"]),
            ("Upload the Chrome and indexer record", "indexer-sdk-state", [
                "indexer-sdk-state/indexer-sdk-state-fixture.json",
                "indexer-sdk-state/indexer-sdk-state-receipt.json",
            ]),
            ("Upload the Rust and Chrome recovery record", "k7-host-recovery", ["k7-host-recovery-receipt.json"]),
        )
        for index in (recording, *uploads, uploads[2] - 1, uploads[3] - 1):
            self.assertNotRegex(steps[index], r"(?m)^\s*(?:if|continue-on-error):")
        for index, (title, name, files) in zip(uploads, expected, strict=True):
            step = steps[index]
            self.assertEqual(step.splitlines()[0], "name: " + title)
            paths = ["${{ runner.temp }}/" + file for file in files]
            value = paths[0] if len(paths) == 1 else "|\n            " + "\n            ".join(paths)
            self.assertEqual(step.split("        with:\n", 1)[1].rstrip(),
                             f"          name: {name}\n          path: {value}\n          if-no-files-found: error")
        for index, script in zip(uploads[2:], ("record-browser-indexer-state.py", "record-host-recovery.py"), strict=True):
            step = steps[index - 1]
            self.assertIn("scripts/localnet/" + script, step)
            self.assertNotRegex(step, r"\btee\b")


if __name__ == "__main__":
    unittest.main()
