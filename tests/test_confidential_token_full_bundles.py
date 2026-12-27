"""Local checks for disposable token bundles and exact Rust test selection."""

from contextlib import redirect_stderr
import hashlib
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/replay-confidential-token-full-bundles.py"
MAIN = runpy.run_path(str(SCRIPT))["main"]
MODULE = MAIN.__globals__


class BundleReplayTests(unittest.TestCase):
    def test_owned_work_removed_on_success_failure_and_interrupt(self):
        root = ROOT / "build/experiments"
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as work:
            default = Path(work) / "retained"
            default.mkdir()
            marker = default / "manifest-pins.json"
            marker.write_text("existing")
            for failure in (None, RuntimeError, KeyboardInterrupt):
                with self.subTest(failure=failure):
                    created = []

                    def simulate(args, output):
                        self.assertTrue(args.check_mint_failure)
                        self.assertEqual(output.parent.parent, Path(work))
                        created.append(output.parent)
                        output.mkdir()
                        (output / "key").write_text("one run")
                        if failure:
                            raise failure("qualification interrupted")

                    with patch.dict(MODULE, DEFAULT_OUT=default, qualify=simulate), \
                            patch.object(sys, "argv", [str(SCRIPT), "--check-mint-failure"]):
                        if failure:
                            with self.assertRaisesRegex(failure, "^qualification interrupted$"):
                                MAIN()
                        else:
                            MAIN()
                    self.assertEqual(len(created), 1)
                    self.assertFalse(created[0].exists())
                    self.assertEqual(marker.read_text(), "existing")

    def test_no_ambiguous_retention_or_skipped_keygen(self):
        for extra in (["--output", "build/explicit"], ["--preflight-only"]):
            with self.subTest(extra=extra), self.assertRaises(SystemExit) as error, \
                    patch.object(sys, "argv", [str(SCRIPT), "--check-mint-failure", *extra]), \
                    redirect_stderr(io.StringIO()):
                MAIN()
            self.assertEqual(error.exception.code, 2)

    def test_a_missing_or_changed_parameter_names_the_fetch_command(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "bls_midnight_2p9"
            pins = {9: hashlib.sha256(b"srs").hexdigest()}
            with patch.dict(MODULE, PARAMS=Path(work), SRS=pins):
                for data in (None, b"other"):
                    if data is not None:
                        path.write_bytes(data)
                    with self.subTest(data=data), \
                            self.assertRaisesRegex(RuntimeError, "proving_parameters.py --fetch"):
                        MODULE["parameter"](9)
                path.write_bytes(b"srs")
                self.assertEqual(MODULE["parameter"](9), path)

    def test_key_digests_come_from_the_files_in_the_bundle(self):
        def digest(data):
            return hashlib.sha256(data).hexdigest()

        def bundle(files, listed):
            root = Path(work) / "mint"
            (root / "keys").mkdir(parents=True, exist_ok=True)
            for role, data in files.items():
                (root / f"keys/{role}").write_bytes(data)
            entries = [{"role": role, "path": f"keys/{role}", "sha256": digest(data)}
                       for role, data in listed]
            manifest = json.dumps({"entries": entries}).encode()
            (root / "manifest.json").write_bytes(manifest)
            return root, digest(manifest)

        def refused(root, pin, reason):
            with self.assertRaisesRegex(RuntimeError, reason):
                MODULE["bundle_keys"](root, pin, program)

        keys = {"proverKey": b"prover", "verifierKey": b"verifier"}
        with tempfile.TemporaryDirectory() as work:
            program = Path(work) / "program"
            program.mkdir()
            (program / "mint.prover").write_bytes(b"prover")
            (program / "mint.verifier").write_bytes(b"verifier")
            root, pin = bundle(keys, keys.items())
            self.assertEqual(MODULE["bundle_keys"](root, pin, program),
                             {"proverKeySha256": digest(b"prover"),
                              "verifierKeySha256": digest(b"verifier")})
            for role in keys:
                other = {**keys, role: b"other"}
                reason = f"{role} of bundle mint differs from its manifest"
                for label, files, listed in (("file", other, keys), ("manifest", keys, other)):
                    with self.subTest(role=role, changed=label):
                        refused(*bundle(files, listed.items()), reason)
                with self.subTest(role=role, changed="both"):
                    changed, new_pin = bundle(other, other.items())
                    refused(changed, pin, "changed pinned input")
                    refused(changed, new_pin,
                            f"^{role} of bundle mint has the digest {digest(b'other')}, but the "
                            f"ZKIR program made {digest(keys[role])}$")
                rest = [item for item in keys.items() if item[0] != role]
                for count, listed in ((0, rest), (2, [*keys.items(), (role, keys[role])])):
                    with self.subTest(role=role, count=count):
                        refused(*bundle(keys, listed), f"one {role} .* got {count}")

    def test_the_program_must_make_both_keys_of_every_circuit(self):
        def program(made):
            keys = Path(work) / f"keys{len(made)}"

            def fake(*args, env, timeout):
                self.assertEqual(args, ("reviewed", "compile-many", str(ir), str(keys)))
                self.assertEqual(env, {"MIDNIGHT_PP": "parameters"})
                keys.mkdir()
                for name in made:
                    (keys / name).write_text("key")

            with patch.dict(MODULE, run=fake):
                self.assertEqual(MODULE["program_keys"](Path("reviewed"), ir, keys,
                                                        {"MIDNIGHT_PP": "parameters"}), keys)

        names = {"mint.prover", "mint.verifier", "burn.prover", "burn.verifier"}
        with tempfile.TemporaryDirectory() as work:
            ir = Path(work) / "ir"
            ir.mkdir()
            for name in ("mint", "burn"):
                (ir / f"{name}.zkir").write_text("circuit")
            program(names)
            with self.assertRaisesRegex(RuntimeError, "other key files: .'burn.verifier'"):
                program(names - {"burn.verifier"})
            with self.assertRaisesRegex(RuntimeError, "other key files: .'other.prover'"):
                program(names | {"other.prover"})

    def test_host_state_tests_get_the_pinned_bundles_in_source_order(self):
        with tempfile.TemporaryDirectory() as work:
            bundles, authority = Path(work) / "bundles", Path(work) / "pins.json"
            authority.write_text(json.dumps({"operations": {
                "mint": {"manifestSha256": "a1"}, "burn": {"manifestSha256": "b2"}}}))
            ran = []

            def fake(env, target, name):
                index = Path(env["NOCTIUM_STAGED_BUNDLE_INDEX"]).read_bytes()
                self.assertEqual(env["NOCTIUM_STAGED_BUNDLE_INDEX_SHA256"],
                                 hashlib.sha256(index).hexdigest())
                self.assertEqual(json.loads(index), [
                    {"name": "mint", "directory": f"{bundles}/mint", "manifestSha256": "a1"},
                    {"name": "burn", "directory": f"{bundles}/burn", "manifestSha256": "b2"}])
                self.assertEqual(env["NOCTIUM_MINT_FAILURE_BUNDLES"], str(bundles))
                self.assertEqual(env["NOCTIUM_MINT_FAILURE_PINS"], str(authority))
                self.assertEqual((env["KEPT"], target), ("yes", ["--lib"]))
                ran.append(name)

            with patch.dict(MODULE, exact_test=fake):
                MODULE["host_state_tests"]({"KEPT": "yes"}, bundles, ["mint", "burn"], authority)
            self.assertEqual(ran, [
                "witness_execution::tests::mint_failure_release_keeps_the_admitted_host_state",
                "proof::tests::staged_installation_and_authority_rotation_bind_current_state"])

    def test_require_named_rust_test_and_exact_count(self):
        def check(stdout):
            def fake(*args, **kwargs):
                self.assertEqual(args[-4:], ("check_me", "--", "--ignored", "--exact"))
                return subprocess.CompletedProcess(args, 0, stdout, "")

            with patch.dict(MODULE, run=fake):
                MODULE["exact_test"]({}, ["--lib"], "check_me")

        good = "test check_me ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n"
        check(good)
        for stdout in ("", good * 2, "test extra ... ok\n" + good,
                       good.replace("check_me", "other"), good.replace("1 passed", "0 passed"),
                       good.replace("1 passed", "2 passed")):
            with self.subTest(stdout=stdout), self.assertRaisesRegex(RuntimeError, "^expected one successful test: check_me$"):
                check(stdout)


if __name__ == "__main__":
    unittest.main()
