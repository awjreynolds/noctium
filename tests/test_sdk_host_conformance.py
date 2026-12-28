"""Host report comparison tests. Synthetic reports only. No host, proof or ledger runs here."""
import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import types
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/compiler_fixture.py"))
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/sdk_host_conformance.py"))
from paused_hosts import GROUP
with mock.patch.object(sys, "path", [str(ROOT / "sdk/typescript/test"), *sys.path]):
    import synthetic_run
SOURCES = runpy.run_path(str(ROOT / "tests/followed_sources.py"))
HOSTS = CHECK["HOSTS"]
COMPILER = FIXTURE["digest"](CHECK["IDENTITY"], ROOT)


def load_tests(loader, tests, pattern):
    return unittest.TestSuite(test for suite in tests for test in suite
                              if test.id().split(".")[-1] not in GROUP["sdkReplayTests"])


def write_bundle(folder, compiler=COMPILER):
    """Write the manifest of a bundle that this compiler made."""
    folder.mkdir(exist_ok=True)
    (folder / "manifest.json").write_text(json.dumps({
        "entries": [{"role": "source", "name": "tests/WitnessSource.lean"}],
        "compiler": {"sourceDigest": compiler}}))
    return folder


def digest(*parts):
    return hashlib.sha256(" ".join(parts).encode()).hexdigest()


def receipt(host, role, event, height):
    row = {name: digest(host, role, name)
           for name in ("transactionId", "blockHash", "finalizedHash", "extrinsicHash")}
    return dict(row, contractAddress=digest(host, "contract"), event=event, extrinsicIndex=4,
                contractStateSha256=CHECK["STATES"][role], height=height, finalizedHeight=height)


def sample(host, source):
    call = receipt(host, "call", "Call", "8")
    return copy.deepcopy({
        "format": CHECK["FORMAT"], "schemaVersion": 1, "host": host, "evidence": HOSTS[host],
        "platform": "test", "source": source, "compilerDigest": COMPILER,
        "artifacts": {name: digest(host, name) for name in CHECK["ARTIFACTS"][host]},
        "operation": CHECK["OPERATION"],
        "statement": {
            "proofVerified": True, "fieldCount": 22, "alteredFieldsRejected": 22,
            "sharedFields": [digest("field", str(slot)) for slot in range(20)],
            "callbacks": CHECK["CALLBACKS"]},
        "encoding": {"canonical": True, "bytes": 4126, "publicIntentSha256": digest(host, "i")},
        "callData": {"entrypoint": "claim", "guaranteedTranscriptSha256": digest("transcript"),
                     "fallibleTranscript": False},
        "finalizedState": {"stateBytes": CHECK["STATE_BYTES"], "receiptAudit": "rust", "call": call,
                           "deployment": receipt(host, "deployment", "Deploy", "5")},
        "refusals": {name: {"refused": True, "check": "test"} for name in CHECK["REFUSALS"]},
        "submission": {"outcome": "uncertain", "broadcasts": 1, "check": "test",
                       "recoveredTransactionId": call["transactionId"]},
    })


def leaves(value, path=()):
    if isinstance(value, (dict, list)):
        for key, child in value.items() if isinstance(value, dict) else enumerate(value):
            yield from leaves(child, (*path, key))
    else:
        yield path, value


def parent(row, path):
    for key in path[:-1]:
        row = row[key]
    return row


class HostConformanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        """Copy the listed sources into a private repository that a test can change."""
        temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        cls.root = Path(temporary.name)
        subprocess.run(["git", "init", "-q", cls.root], check=True)
        for paths in (CHECK["COMMON_SOURCE"], *CHECK["HOST_SOURCE"].values()):
            for name in paths:
                target = cls.root / name
                if (ROOT / name).is_dir():
                    target.mkdir(parents=True, exist_ok=True)
                    (target / "source").write_text(name)
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / name, target)
        cls.sources = {host: CHECK["source_digest"](host, cls.root) for host in HOSTS}

    def setUp(self):
        self.reports = {host: sample(host, self.sources[host]) for host in HOSTS}
        self.compare()

    def compare(self, *pending):
        rows = [row for host, row in self.reports.items() if host not in pending]
        return CHECK["compare"](rows, pending, root=self.root)

    def refuses(self, message, *pending):
        with self.assertRaisesRegex(CHECK["ConformanceError"], message):
            self.compare(*pending)

    def test_the_required_hosts_and_refusals_are_fixed(self):
        self.assertEqual(HOSTS, {
            "rust": "desktop", "cpp": "desktop", "node": "desktop", "browser": "browser",
            "swift-macos": "desktop", "swift-ios-simulator": "simulator",
            "android-emulator": "emulator"})
        self.assertEqual(set(CHECK["REFUSALS"]),
                         {"wrongArtifact", "staleRequest", "crossedRequest", "cancellation"})

    def test_equal_reports_are_complete_and_approve_nothing(self):
        result = self.compare()
        self.assertIs(result["complete"], True)
        self.assertEqual(result["compared"], HOSTS)
        self.assertEqual(result["physicalDevices"], [])
        self.assertIs(result["releaseApproved"], False)

    def test_missing_host_fails_and_pending_host_is_never_complete(self):
        del self.reports["browser"]
        self.refuses("missing host reports: browser")
        result = self.compare("browser")
        self.assertEqual((result["complete"], result["pending"]), (False, ["browser"]))
        self.assertNotIn("browser", result["compared"])
        table = CHECK["table"](result, list(self.reports.values()))
        [row] = [line for line in table.splitlines() if line.startswith("| browser |")]
        self.assertEqual(row.count("Pending"), 4)

    def test_reported_host_cannot_be_pending_or_duplicated(self):
        rows = list(self.reports.values())
        with self.assertRaisesRegex(CHECK["ConformanceError"], "cannot also be pending"):
            CHECK["compare"](rows, ("node",), root=self.root)
        with self.assertRaisesRegex(CHECK["ConformanceError"], "more than one report"):
            CHECK["compare"]([*rows, rows[0]], root=self.root)

    def test_every_missing_or_extra_field_is_refused(self):
        original = self.reports["node"]
        paths = {path[:end] for path, _ in leaves(original) for end in range(1, len(path) + 1)}
        for path in sorted(paths, key=str):
            if path[0] == "artifacts" and len(path) > 1:
                continue  # Artifact names are host specific. The object itself is required.
            with self.subTest(removed=path):
                self.reports["node"] = copy.deepcopy(original)
                row = parent(self.reports["node"], path)
                del row[path[-1]]
                nested = path[0] == "operation" and len(path) > 1
                self.refuses(
                    f"node {path[0]}" if nested or isinstance(row, list) else f"missing {path[-1]}$"
                )
                if isinstance(row, dict) and path[0] != "artifacts":
                    row[path[-1]] = parent(original, path)[path[-1]]
                    row["extra"] = True
                    self.refuses("unexpected extra|expected")

    def test_every_changed_value_is_refused_except_free_text_and_measurements(self):
        original = self.reports["node"]
        free = {("platform",), ("encoding", "bytes"),
                ("finalizedState", "deployment", "transactionId")}
        named = {"host": "unknown host", "callData": "node(: guaranteed transcript| callData)",
                 "statement": "node:? statement", "source": "host source changed after this report"}
        random = {"publicIntentSha256", "blockHash", "finalizedHash", "extrinsicHash"}
        for path, value in leaves(original):
            # A deployment ID has no second copy in the report. The ledger audit checks it.
            if path in free or path[0] == "artifacts" or path[-1] in random | {
                    "check", "extrinsicIndex", "height", "finalizedHeight"}:
                continue
            with self.subTest(changed=path):
                self.reports["node"] = copy.deepcopy(original)
                changed = (not value if type(value) is bool else value + 1 if type(value) is int
                           else digest("changed") if len(value) == 64 else value + "x")
                parent(self.reports["node"], path)[path[-1]] = changed
                field = path[1] if path[0] == "refusals" else path[0]
                if path == ("finalizedState", "call", "transactionId"):
                    field = "submission recoveredTransactionId"
                self.refuses(named.get(field, f"node {field}"))

    def test_json_booleans_are_not_integers(self):
        self.reports["node"]["submission"]["broadcasts"] = True
        self.refuses("node submission broadcasts")

    def test_a_difference_between_valid_hosts_names_the_host_and_field(self):
        self.reports["swift-macos"]["statement"]["sharedFields"][7] = digest("other")
        self.refuses("swift-macos: statement fields differ from rust")
        self.setUp()
        self.reports["cpp"]["callData"]["guaranteedTranscriptSha256"] = digest("other")
        self.refuses("cpp: guaranteed transcript differ from rust")
        self.setUp()
        self.reports["cpp"]["compilerDigest"] = "6" * 64
        self.refuses("cpp compilerDigest differs from rust")
        self.reports["cpp"]["compilerDigest"] = "A" * 64
        self.refuses("cpp compilerDigest: expected a SHA-256 digest")

    def test_each_refusal_case_and_submission_outcome_is_required(self):
        for name in CHECK["REFUSALS"]:
            with self.subTest(case=name):
                self.setUp()
                self.reports["cpp"]["refusals"][name]["refused"] = False
                self.refuses(f"cpp {name} refused")
        for outcome in ("accepted", "rejected"):
            self.setUp()
            self.reports["cpp"]["submission"]["outcome"] = outcome
            self.refuses("cpp submission outcome")

    def test_reused_transactions_and_intents_are_refused(self):
        for path in (("encoding", "publicIntentSha256"),
                     ("finalizedState", "call", "extrinsicHash"),
                     ("finalizedState", "deployment", "transactionId")):
            with self.subTest(path=path):
                self.setUp()
                value = parent(self.reports["rust"], path)[path[-1]]
                parent(self.reports["cpp"], path)[path[-1]] = value
                self.refuses("cpp: reuses evidence from rust")

    def test_unfinalized_or_reordered_receipts_are_refused(self):
        self.reports["rust"]["finalizedState"]["call"]["finalizedHeight"] = "7"
        self.refuses("not finalized")
        self.setUp()
        self.reports["rust"]["finalizedState"]["deployment"].update(finalizedHeight="8")
        self.refuses("call precedes deployment")

    def test_simulators_and_emulators_cannot_claim_a_device(self):
        for host in ("swift-ios-simulator", "android-emulator"):
            self.setUp()
            self.reports[host]["evidence"] = "device"
            self.refuses(f"{host} evidence")

    def stale(self):
        found = set()
        for host, report in self.reports.items():
            try:
                CHECK["check_report"](report, root=self.root)
            except CHECK["ConformanceError"] as error:
                self.assertIn("host source changed after this report", str(error))
                found.add(host)
        return found

    def test_changed_chain_parameters_make_every_report_stale(self):
        replay = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-host-conformance.py"))
        current = replay["CHAIN_PARAMETERS"]
        copy = self.root / current.relative_to(ROOT)
        copy.parent.mkdir(parents=True, exist_ok=True)
        self.addCleanup(shutil.copyfile, current, copy)
        self.assertEqual(self.stale(), set())
        copy.write_bytes(current.read_bytes() + b"\n")
        self.assertEqual(self.stale(), set(HOSTS))

    def test_changed_host_source_invalidates_only_the_hosts_that_use_it(self):
        self.assertEqual(self.stale(), set())
        cases = {"runtime/src/source": set(HOSTS), CHECK["CORPUS"]: set(HOSTS),
                 "sdk/swift/source": {"swift-macos", "swift-ios-simulator"},
                 "sdk/typescript/src/source": {"node", "browser"},
                 "sdk/android/source": {"android-emulator"},
                 "scripts/proofs/replay-eligibility-escrow-funded.py": set(HOSTS),
                 "runtime/tests/common/refusal.rs": set(HOSTS),
                 "sdk/typescript/test/replay_evidence.py": {"node", "browser"},
                 "sdk/typescript/test/replay_host.py": {"node", "browser"},
                 "sdk/typescript/test/localnet.py": {"browser"},
                 "scripts/noctium-dev-env.sh":
                     {"browser", "swift-macos", "swift-ios-simulator", "android-emulator"},
                 "scripts/proofs/check-sdk-scalar-edition.py": {"browser"},
                 "runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json":
                     {"android-emulator"},
                 "runtime/tests/typed_witness_localnet.rs": {"rust"},
                 "runtime/tests/witness_cpp_smoke.cpp": {"cpp"}}
        for paths, hosts in (
            (("midnight-releases.json", "runtime/include/source", "runtime/Cargo.toml",
              "runtime/Cargo.lock", "runtime/rust-toolchain.toml",
              "runtime/tests/sdk_host_conformance.rs", "runtime/examples/sdk_scalar_receipt_audit.rs",
              "runtime/tests/fixtures/ledger-parameters/development.params",
              "tests/fixtures/scalar-witness/source"), set(HOSTS)),
            (("runtime/tests/typed_witness_localnet/source", "runtime/tests/fixtures/private-authoring/321/source",
              "runtime/tests/fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json"), {"rust"}),
            (("runtime/tests/witness_public_cpp_smoke.cpp",), {"cpp"}),
            (("sdk/node/source",), {"node"}),
            (("sdk/web/source", "runtime/web/source"), {"browser"}),
            (("sdk/typescript/pack.mjs", "sdk/typescript/package.json", "sdk/typescript/package-lock.json",
              "sdk/typescript/tsconfig.json", "sdk/typescript/test/proof/source",
              "sdk/typescript/test/installed/source"), {"node", "browser"}),
        ):
            cases.update(dict.fromkeys(paths, hosts))
        for name, expected in cases.items():
            path = self.root / name
            self.assertTrue(path.is_file(), f"missing host source {name}")
            before = path.read_bytes()
            with self.subTest(changed=name):
                path.write_bytes(before + b"\n")
                self.assertEqual(self.stale(), expected)
            path.write_bytes(before)
        added = self.root / "sdk/swift/added"
        added.write_text("new")
        self.addCleanup(added.unlink)
        self.assertEqual(self.stale(), {"swift-macos", "swift-ios-simulator"})

    def test_every_build_output_must_be_recorded(self):
        for host, names in CHECK["ARTIFACTS"].items():
            self.assertLessEqual({"verifier", "auditor"}, names)
            for name in names:
                with self.subTest(host=host, name=name):
                    self.setUp()
                    del self.reports[host]["artifacts"][name]
                    self.refuses(f"{host} artifacts: missing {name}")

    def test_missing_source_is_an_error(self):
        path = self.root / "scripts/proofs/native_k7_swift.py"
        before = path.read_bytes()
        path.unlink()
        self.addCleanup(path.write_bytes, before)
        with self.assertRaisesRegex(CHECK["ConformanceError"], "missing source"):
            CHECK["source_digest"]("swift-macos", self.root)

    def test_a_duplicate_key_in_a_valid_report_is_refused(self):
        text = json.dumps(self.reports["rust"])
        duplicate = '{"host": "cpp", ' + text[1:]
        self.assertEqual(json.loads(duplicate), self.reports["rust"])
        path = self.root / "duplicate.json"
        path.write_text(duplicate)
        error = io.StringIO()
        with contextlib.redirect_stderr(error):
            self.assertEqual(CHECK["main"]([str(path)]), 1)
        self.assertIn("duplicate JSON key", error.getvalue())

    def test_malformed_reports_fail_the_command(self):
        path = self.root / "bad.json"
        for text in ("[]", "{}", '"rust"', "{"):
            with self.subTest(text=text):
                path.write_text(text)
                error = io.StringIO()
                with contextlib.redirect_stderr(error), contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(CHECK["main"]([str(path)]), 1)
                self.assertIn("SDK host conformance failed", error.getvalue())


class ReplayTests(unittest.TestCase):
    """Runner checks that need no host. The host runs themselves are the real test."""

    @classmethod
    def setUpClass(cls):
        cls.replay = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-host-conformance.py"))

    def setUp(self):
        self.enterContext(FIXTURE["inventory"](CHECK["IDENTITY"]))

    def test_every_host_has_a_runner(self):
        self.assertEqual(self.replay["RUNNERS"].keys(), HOSTS.keys())

    def patched(self, **names):
        """Replace names in the runner and return its scope."""
        patch = mock.patch.dict(self.replay["replay"].__globals__, names)
        patch.start()
        self.addCleanup(patch.stop)

    def test_every_run_builds_in_a_target_that_no_other_worktree_uses(self):
        """Another worktree can overwrite a library in the shared target at any time."""
        def stop(context, _name):
            seen.append((context.target, context.work.resolve(), os.environ["CARGO_TARGET_DIR"]))
            raise ValueError("stopped")

        with tempfile.TemporaryDirectory() as directory:
            own = Path(directory).resolve() / "own"
            self.patched(replay=stop)
            for extra in ((), ("--target", str(own))):
                seen = []
                arguments = ["replay", "rust", str(own / "report.json"), *extra]
                with mock.patch.dict(os.environ, CARGO_TARGET_DIR="/shared"), \
                        mock.patch.object(sys, "argv", arguments), \
                        mock.patch.object(signal, "signal"), self.assertRaisesRegex(ValueError, "stopped"):
                    self.replay["main"]()
                [(target, work, exported)] = seen
                self.assertEqual(exported, str(target))
                self.assertEqual(target, own if extra else work / "cargo")

    def test_a_shared_cargo_target_is_refused_under_any_name(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            here, main, job = root / "here", root / "main", root / "job/cargo"
            for path in (here, main):
                (path / "runtime").mkdir(parents=True)
            self.patched(ROOT=here)
            shared = [path / "runtime/target" for path in (here, main)]
            refuse = self.replay["private_target"]
            for existing in (False, True):
                for path in shared:
                    names = [path, path / "debug", path.parent / "x/../target"]
                    if existing:
                        path.mkdir()
                        link = root / f"link-{path.parents[1].name}"
                        link.symlink_to(path)
                        names += [link, link / "nested"]
                        other = path.with_name("TARGET")
                        if other.exists():  # The usual macOS disk ignores case.
                            names.append(other)
                    for name in names:
                        with self.subTest(name=name, existing=existing), mock.patch.dict(
                                os.environ, NOCTIUM_CHECKOUT=str(main), CARGO_TARGET_DIR="before"):
                            with self.assertRaisesRegex(ValueError, "is in the shared Cargo target"):
                                refuse(root, name)
                            self.assertEqual(os.environ["CARGO_TARGET_DIR"], "before")
                    if not existing:
                        self.assertFalse(path.exists())
            # The shared target can itself be a link to another disk.
            shared[1].rmdir()
            shared[1].symlink_to(root / "disk")
            with mock.patch.dict(os.environ, NOCTIUM_CHECKOUT=str(main), CARGO_TARGET_DIR=str(job)):
                for exists in (False, True):
                    with self.subTest(disk=exists), self.assertRaisesRegex(
                            ValueError, "is in the shared Cargo target"):
                        refuse(root, root / "disk")
                    (root / "disk").mkdir(exist_ok=True)
                # A CI job names the target that it alone uses in CARGO_TARGET_DIR.
                self.assertEqual(refuse(root, job), job)
                self.assertEqual(refuse(root), root / "cargo")
            with mock.patch.dict(os.environ):
                os.environ.pop("NOCTIUM_CHECKOUT", None)
                with self.assertRaisesRegex(ValueError, "is in the shared Cargo target"):
                    refuse(root, shared[0])

    def test_a_cpp_host_runs_the_library_that_its_report_digests(self):
        """Cargo's macOS library names a file in its own build directory as the one to load."""
        cpp = self.replay["CPP"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            inner = root / "target/debug/build/out" / cpp["LIBRARY"]
            inner.parent.mkdir(parents=True)

            def build(value, output):
                source = root / "library.cpp"
                source.write_text(f'extern "C" int noctium_value() {{ return {value}; }}\n')
                name = ["-install_name", str(inner)] if sys.platform == "darwin" else []
                subprocess.run(["clang++", "-shared", "-fPIC", *name, source, "-o", output], check=True)

            build(1, inner)
            cargo = root / "target/debug" / cpp["LIBRARY"]
            shutil.copyfile(inner, cargo)
            host = root / "host.cpp"
            host.write_text('extern "C" int noctium_value();\nint main() { return noctium_value(); }\n')
            work = root / "work"
            work.mkdir()
            staged = cpp["stage_library"](work, cargo)
            self.assertEqual(staged, work / "runtime" / cpp["LIBRARY"])
            self.assertEqual(staged.read_bytes(), cargo.read_bytes())
            cpp["link"](host, root / "host", staged)
            self.assertEqual(subprocess.run([root / "host"], check=False).returncode, 1)
            staged.unlink()  # macOS caches the signature of a file that is changed in place.
            build(2, staged)
            self.assertEqual(subprocess.run([root / "host"], check=False).returncode, 2)

    def test_a_cpp_run_takes_the_compiler_from_its_bundle(self):
        cpp, external = self.replay["CPP"], subprocess.run
        work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (work / "params").mkdir()
        bundle = write_bundle(work / "bundle")
        (bundle / "circuit").mkdir()
        for path in (bundle / "circuit/entrypoint.zkir", work / "params/bls_midnight_2p9",
                     work / "params/bls_midnight_2p10"):
            path.write_bytes(b"test")
        rows = {role: {"event": event, "height": "5", "blockHash": "ab", "transactionId": "cd"}
                for role, event in (("deployment", "Deploy"), ("call", "Call"))}
        public = {**rows, "recoveredTransactionId": "cd", "sameTransactionBytes": True,
                  "recoveredAfterLostAck": True, "sourcePrivateValueMatched": True,
                  "providerCallCount": 5}

        def program(command, **options):
            if command[0] == "git":
                return external(command, **options)
            if command[0] == work / "run/host":
                (work / "run/public.json").write_text(json.dumps(public))
            return subprocess.CompletedProcess(command, 0)

        def prepare():
            (work / "run").mkdir()
            pins = {"MANIFEST": cpp["DIGEST"](bundle / "manifest.json"),
                    "SRS": cpp["DIGEST"](work / "params/bls_midnight_2p9")}
            self.enterContext(mock.patch.dict(cpp["prepare"].__globals__, pins))
            return cpp["prepare"](work / "run", bundle=bundle, parameter_cache=work / "params",
                                  target_dir=work)

        self.enterContext(mock.patch.dict(
            cpp["prepare"].__globals__, stage_library=mock.Mock(), link=mock.Mock()))
        self.enterContext(mock.patch.dict(cpp["BOUNDED"], rpc=lambda *_: "0xab"))
        self.enterContext(mock.patch.object(subprocess, "run", side_effect=program))
        self.assertEqual(prepare()("local")["compilerDigest"], COMPILER)
        shutil.rmtree(work / "run")
        write_bundle(bundle, "6" * 64)
        with self.assertRaisesRegex(ValueError, "the bundles name compiler 6+, but commit "):
            prepare()

    def test_the_cpp_report_digests_the_library_that_both_programs_load(self):
        linked = []

        def prepare(work, **_options):
            staged = work / "runtime" / cpp["LIBRARY"]
            staged.parent.mkdir()
            staged.write_bytes(b"runtime")

        cpp = self.replay["CPP"]
        link = mock.Mock(side_effect=lambda _source, _output, staged, *_options: linked.append(staged))
        with tempfile.TemporaryDirectory() as directory, mock.patch.dict(cpp, prepare=prepare, link=link):
            context = types.SimpleNamespace(work=Path(directory), target=Path(directory) / "cargo",
                                            library=cpp["LIBRARY"], bundle=None, params=None)
            selected = self.replay["cpp_host"](context)
            self.assertEqual(linked, [selected.artifacts["runtime"]])
            self.assertEqual(selected.artifacts["runtime"].read_bytes(), b"runtime")

    def test_the_native_audit_digests_the_library_that_its_cpp_host_loads(self):
        audit = self.replay["AUDIT"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            program, library = root / "program", audit["CPP"]["LIBRARY"]
            program.write_bytes(b"program")
            (root / "cargo/debug").mkdir(parents=True)
            (root / "cargo/debug" / library).write_bytes(b"Cargo output")

            def prepare(work, **_options):
                (work / "runtime").mkdir()
                (work / "runtime" / library).write_bytes(b"loaded")
                (work / "host").write_bytes(b"host")

            with mock.patch.dict(audit["CPP"], prepare=prepare), \
                    mock.patch.dict(audit["replay"].__globals__, build=lambda *_: program,
                                    prepare_inputs=lambda _work: (None, None)), \
                    contextlib.redirect_stderr(io.StringIO()):
                binaries = audit["replay"](root, True)["binaries"]
            self.assertEqual(binaries["runtime"], hashlib.sha256(b"loaded").hexdigest())

    def test_the_command_for_all_hosts_shares_one_target_that_it_removes(self):
        """The archive and every host must come from this run's own builds."""
        hosts = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-hosts.py"))
        scope, runs = hosts["main"].__globals__, []

        def record(*command, **_env):
            runs.append(([str(part) for part in command], os.environ["CARGO_TARGET_DIR"]))
            if "--target" in runs[-1][0]:
                Path(command[4]).write_text("{}")

        def pack(work):
            record("pack")
            return work / "sdk.tgz"

        with tempfile.TemporaryDirectory() as directory, mock.patch.dict(
                scope, run=record, pack=pack, REPORTS=Path(directory)), \
                mock.patch.dict(scope["REPLAY"]["AUDIT"], parameters=lambda _names: None,
                                verified_bundle=lambda: None), \
                mock.patch.dict(os.environ, CARGO_TARGET_DIR="/shared"), \
                mock.patch.object(sys, "argv", ["hosts", "--host", "node", "--host", "rust"]):
            hosts["main"]()
        [(_, target)] = {("target", exported) for _, exported in runs}
        self.assertTrue(Path(target).is_relative_to(ROOT.resolve() / "build/experiments"))
        self.assertFalse(Path(target).exists())
        self.assertEqual([command[command.index("--target") + 1] for command, _ in runs if "--target" in command],
                         [target, target])

    def test_the_node_rebuild_must_match_the_supplied_archive(self):
        hosts = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-hosts.py"))
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            reviewed, fresh = work / "reviewed", work / "fresh"
            reviewed.write_bytes(b"reviewed")
            fresh.write_bytes(b"other")
            with mock.patch.dict(hosts["main"].__globals__, pack=lambda _: fresh, REPORTS=work), \
                    mock.patch.dict(hosts["REPLAY"]["AUDIT"], parameters=lambda _: None,
                                    verified_bundle=lambda: None), \
                    mock.patch.dict(os.environ), \
                    mock.patch.object(sys, "argv", ["hosts", "--host", "node", "--archive", str(reviewed)]), \
                    mock.patch.dict(hosts["main"].__globals__, run=mock.Mock(side_effect=AssertionError("ran host"))), \
                    self.assertRaisesRegex(SystemExit, "differs from the supplied archive"):
                hosts["main"]()

    def test_the_command_for_all_hosts_checks_parameters_before_it_packs(self):
        hosts = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-hosts.py"))
        pack = mock.Mock(side_effect=AssertionError("packed"))
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.dict(hosts["main"].__globals__, pack=pack, REPORTS=Path(directory)), \
                mock.patch.dict(os.environ, NOCTIUM_REPLAY_PARAMETERS=directory), \
                mock.patch.object(sys, "argv", ["hosts"]), self.assertRaises(SystemExit) as caught:
            hosts["main"]()
        for name in ("bls_midnight_2p9", "bls_midnight_2p12", "dust/11/spend.prover"):
            self.assertIn(f"{name} (SHA-256 {self.replay['AUDIT']['PARAMETERS'][name]}) is missing",
                          str(caught.exception))

    def test_the_command_for_all_hosts_checks_the_bundle_before_it_packs(self):
        hosts = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-hosts.py"))
        pack = mock.Mock(side_effect=AssertionError("packed"))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            (root / "manifest.json").write_text("{}")
            for bundle, message in ((root / "absent", "absent is missing. Set NOCTIUM_TYPED_WITNESS_BUNDLE"), (root, "scalar witness manifest")):
                with self.subTest(bundle=bundle.name), \
                        mock.patch.dict(hosts["main"].__globals__, pack=pack, REPORTS=root), \
                        mock.patch.dict(hosts["REPLAY"]["AUDIT"], parameters=lambda _names: None), \
                        mock.patch.dict(os.environ, NOCTIUM_TYPED_WITNESS_BUNDLE=str(bundle)), \
                        mock.patch.object(sys, "argv", ["hosts"]), \
                        self.assertRaisesRegex(SystemExit, message):
                    hosts["main"]()

    def test_each_host_names_every_missing_parameter_file_before_it_builds(self):
        dust = {"dust/11/spend.bzkir", "dust/11/spend.prover", "dust/11/spend.verifier"}
        funded = {"bls_midnight_2p9", "bls_midnight_2p12", *dust}
        needed = dict.fromkeys(HOSTS, funded) | {
            "cpp": funded | {"bls_midnight_2p10"}, "browser": {"bls_midnight_2p9"}}
        audit = self.replay["AUDIT"]
        build = mock.Mock(side_effect=RuntimeError("build started"))
        self.patched(FORMAT=CHECK | {"source_digest": lambda _host: {}})
        bundle = write_bundle(Path(self.enterContext(tempfile.TemporaryDirectory())))
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.dict(audit, build=build), \
                mock.patch.dict(audit["prepare_inputs"].__globals__, verified_bundle=lambda: bundle), \
                mock.patch.dict(audit["PARAMETERS"], {
                    name: hashlib.sha256(name.encode()).hexdigest() for name in audit["PARAMETERS"]}), \
                mock.patch.dict(os.environ, NOCTIUM_REPLAY_PARAMETERS=directory):
            for host, names in needed.items():
                shutil.rmtree(Path(directory) / "dust", ignore_errors=True)
                for name in audit["PARAMETERS"]:
                    path = Path(directory) / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.unlink(missing_ok=True)
                    if name in names:
                        path.write_text(name)

                def run():
                    with tempfile.TemporaryDirectory() as work:
                        self.replay["replay"](types.SimpleNamespace(work=Path(work), target=None), host)

                with self.subTest(host=host), self.assertRaisesRegex(RuntimeError, "build started"):
                    run()
                build.reset_mock()
                write_bundle(bundle, "6" * 64)
                with self.assertRaisesRegex(ValueError, "the bundles name compiler 6+, but commit "):
                    run()
                write_bundle(bundle)
                for name in names:
                    path, pin = Path(directory) / name, audit["PARAMETERS"][name]
                    for problem in ("missing", "different"):
                        path.unlink() if problem == "missing" else path.write_text("other")
                        with self.subTest(host=host, name=name, problem=problem):
                            message = re.escape(f"{name} (SHA-256 {pin}) is {problem}")
                            with self.assertRaisesRegex(ValueError, message):
                                run()
                    path.write_text(name)
                build.assert_not_called()

    def test_the_native_audit_names_a_missing_input(self):
        path = ROOT / "scripts/proofs/replay-native-k7-audit.py"
        audit = self.replay["AUDIT"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()

            def message():
                env = dict(os.environ, NOCTIUM_REPLAY_PARAMETERS=str(root),
                           NOCTIUM_TYPED_WITNESS_BUNDLE=str(root / "absent"))
                result = subprocess.run([sys.executable, "-B", path, "--preflight"], env=env,
                                        capture_output=True, text=True, check=False)
                self.assertEqual((result.returncode, result.stdout), (1, ""))
                return result.stderr

            pin = audit["PARAMETERS"]["bls_midnight_2p9"]
            self.assertIn(f"bls_midnight_2p9 (SHA-256 {pin}) is missing", message())
        with mock.patch.dict(audit["main"].__globals__, parameters=lambda: None), \
                mock.patch.dict(os.environ, NOCTIUM_TYPED_WITNESS_BUNDLE="/noctium/absent"), \
                mock.patch.object(signal, "signal"), mock.patch.object(sys, "argv", ["audit"]), \
                mock.patch.dict(audit["main"].__globals__, replay=mock.Mock(side_effect=AssertionError)), \
                self.assertRaisesRegex(SystemExit, "absent is missing. Set NOCTIUM_TYPED_WITNESS_BUNDLE"):
            audit["main"]()

    def test_a_report_records_its_auditor_and_refuses_a_build_that_changes(self):
        """The auditor runs from a fixed path, so its digest must hold until the end."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            auditor, verifier, library = (root / name for name in ("auditor", "verifier", "library"))
            builds = {"sdk_host_conformance": verifier, "sdk_scalar_receipt_audit": auditor}
            row = sample("rust", {})

            def finalize(_context, _name, _selected):
                if changed:
                    changed.write_bytes(b"another worktree")
                return {role: row["finalizedState"][role] for role in ("deployment", "call")}

            offline = (None, CHECK["CALLBACKS"], row["refusals"])
            self.patched(
                FORMAT=CHECK | {"source_digest": lambda _host: {}, "check_report": lambda _report: None},
                CORPUS=ROOT / CHECK["CORPUS"], prepare_inputs=lambda *_: None, finalize=finalize,
                rust_test=lambda *_args, **_env: sample("rust", {}) | {
                    "statement": {"fieldCount": 22}})
            for changed in (None, auditor, verifier, library):
                auditor.write_bytes(b"auditor")
                verifier.write_bytes(b"verifier")
                library.write_bytes(b"library")
                selected = self.replay["host"](
                    "test", lambda: offline, None, {"offline": library, "live": library}, "check")
                context = types.SimpleNamespace(
                    work=root, target=root, bundle=write_bundle(root / "bundle"))
                with mock.patch.dict(self.replay["AUDIT"], build=lambda *args: builds[args[-1]]), \
                        mock.patch.dict(self.replay["RUNNERS"], rust=lambda _context: selected), \
                        contextlib.redirect_stderr(io.StringIO()):
                    if changed:
                        with self.subTest(changed=changed.name), self.assertRaisesRegex(
                                ValueError, "build changed during the run"):
                            self.replay["replay"](context, "rust")
                    else:
                        report = self.replay["replay"](context, "rust")
                        self.assertEqual(report["artifacts"]["auditor"], hashlib.sha256(b"auditor").hexdigest())
                        self.assertEqual(report["artifacts"]["verifier"],
                                         hashlib.sha256(b"verifier").hexdigest())
                        self.assertEqual(report["artifacts"].keys(), CHECK["ARTIFACTS"]["rust"])
                        self.assertEqual(report["compilerDigest"], COMPILER)

    def test_an_archive_with_another_native_client_is_refused(self):
        folder = ROOT / "sdk/typescript/test"
        with mock.patch.object(sys, "path", [str(folder), *sys.path]):
            package = runpy.run_path(str(folder / "check-replay-package.py"))
        addon, wasm = "node/noctium_node.node", "web/noctium_witness_bg.wasm"

        def build(command, **_options):
            output = Path(command[-1])
            files = [output] if output.suffix else [output / name.partition("/")[2] for name in members]
            for path in files:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(path.name.encode())

        for member, members in ((addon, [addon]), (wasm, [wasm, "web/noctium_witness.js"])):
            pins = {name: hashlib.sha256(Path(name).name.encode()).hexdigest() for name in members}
            for changed in (None, *members):
                with self.subTest(member=member, changed=changed), \
                        tempfile.TemporaryDirectory() as directory, \
                        mock.patch.object(package["subprocess"], "run", build):
                    if changed is None:
                        package["verify_native"](Path(directory), pins, member)
                        continue
                    with self.assertRaisesRegex(SystemExit, f"{changed} differs from a fresh build"):
                        package["verify_native"](Path(directory), pins | {changed: digest("x")}, member)

    def test_the_web_hosts_check_the_client_that_they_run(self):
        checked = []
        module = {"setup": lambda _work, args: {"archive": args.archive_sha256}}
        package = {"verify_sources": lambda *_: None,
                   "verify_native": lambda _work, _pins, member: checked.append(member)}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("debug/library", "srs", "sdk.tgz"):
                (root / name).parent.mkdir(exist_ok=True)
                (root / name).write_bytes(b"test")
            self.patched(run=lambda *_args, **_options: b"", browser_receipts=lambda *_: (None, "auditor"),
                         load=lambda path: package if path.name == "check-replay-package.py" else module)
            with mock.patch.dict(os.environ, CHROME="chrome"):
                for name, runner in (("node", "node_host"), ("browser", "browser_host")):
                    context = types.SimpleNamespace(
                        work=root / name, target=root, library="library", archive=root / "sdk.tgz",
                        srs=root / "srs", bundle=root, live=root / "live")
                    context.work.mkdir()
                    with contextlib.suppress(FileNotFoundError):  # The Node package is not unpacked.
                        browser = self.replay[runner](context)
        self.assertEqual(checked, ["node/noctium_node.node", "web/noctium_witness_bg.wasm"])
        served = root / "browser/web/web/noctium_witness_bg.wasm"  # The page loads this copy.
        self.assertEqual(browser.artifacts["wasm"], served)

    def test_a_proof_time_must_fit_its_run(self):
        check = self.replay["proof_seconds"]
        self.assertEqual(check({"proveLocallySeconds": 0.20349}, 1.5), 0.203)
        for value in (None, "0.2", True, 0, 0.0000004, 1.6, -1):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "proof time"):
                check({"proveLocallySeconds": value}, 1.5)

    def test_a_report_binds_every_file_that_its_run_uses(self):
        """Follow plain imports, late load() calls and the files that Rust sources compile in."""
        self.check_bound_sources(HOSTS.keys() - CHECK["PAUSED"])

    def test_paused_report_sources(self):
        self.check_bound_sources(CHECK["PAUSED"])

    def check_bound_sources(self, hosts):
        for host in hosts:
            with self.subTest(host=host):
                used = SOURCES["host_files"](CHECK, host)
                self.assertGreater(len(used), 10)
                self.assertEqual(SOURCES["unbound"](CHECK, host, used), SOURCES["NOT_USED"][host])

    def test_android_apps_link_the_archive_of_this_run_and_the_report_binds_it(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            context = types.SimpleNamespace(work=root / "work", target=root / "target", bundle=None, params=None)
            context.work.mkdir()
            context.target.mkdir()
            android = self.replay["load"](ROOT / "scripts/proofs/native_k7_android.py")

            def package(work, _bundle, _params, *, env):
                archive = work / "cargo/aarch64-linux-android/debug/libnoctium_runtime.a"
                archive.parent.mkdir(parents=True)
                archive.write_bytes(b"this build")
                return env, {"androidLossApk": work / "submit-loss.apk"}

            android.update(prepare_lost_submit=package, command=lambda *_: None)
            env, artifacts = self.replay["build_android"](context, android, {"ADB": "adb"})
            self.assertEqual(env, {"ADB": "adb"})
            self.assertEqual(artifacts.keys(), {"androidLossApk", "runtime", "witnessApk"})
            self.assertEqual(artifacts["runtime"].read_bytes(), b"this build")
            self.assertTrue(artifacts["runtime"].resolve().is_relative_to(context.target.resolve()))

    def test_a_missing_or_false_host_flag_is_never_reported_as_a_refusal(self):
        checks = dict.fromkeys(CHECK["REFUSALS"], "check")
        flags = ("one", "two")
        self.assertEqual(self.replay["refusals"]({"one": True, "two": True}, checks, flags),
                         {name: {"refused": True, "check": "check"} for name in checks})
        for report in ({"one": True}, {"one": True, "two": False}, {"one": True, "two": 1}):
            with self.assertRaisesRegex(ValueError, "two"):
                self.replay["refusals"](report, checks, flags)

    def test_browser_receipts_come_from_the_dropped_run_of_the_same_archive(self):
        summary = synthetic_run.summary()
        archive = summary["buildSha256"]["archive"]
        dropped = summary["publicReceipts"]["dropped"]
        with tempfile.TemporaryDirectory() as directory:
            given = Path(directory) / "summary.json"
            given.write_text(json.dumps(summary))
            self.assertEqual(self.replay["browser_receipts"](given, archive),
                             (dropped["browser"], summary["buildSha256"]["receiptAuditor"]))
            with self.assertRaisesRegex(ValueError, "another archive"):
                self.replay["browser_receipts"](given, digest("another"))
            dropped["browser"]["call"]["contractStateSha256"] = digest("x")
            given.write_text(json.dumps(summary))
            with self.assertRaisesRegex(ValueError, "invalid ScalarWitness finality evidence: state digest$"):
                self.replay["browser_receipts"](given, archive)


class LedgerPortTests(unittest.TestCase):
    def test_the_ledger_starts_only_after_the_port_is_free(self):
        # The build may outlast an earlier check, so the wait belongs next to the ledger start.
        replay = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-host-conformance.py"))
        events, replies = [], [0, 0, 111]

        class Probe:
            def __enter__(self):
                return self

            def __exit__(self, *_):
                return False

            def connect_ex(self, address):
                events.append(address)
                return replies.pop(0)

        @contextlib.contextmanager
        def ledger(_prefix):
            events.append("ledger")
            yield "endpoint"

        names = replay["finalize"].__globals__
        names["socket"] = types.SimpleNamespace(socket=Probe)
        names["time"] = types.SimpleNamespace(sleep=lambda _seconds: events.append("wait"))
        names["CHAIN"] = {"disposable_node": ledger}
        names["FINALITY"] = {"capture_start": lambda _: None, "verify": lambda *_, **__: "pair"}
        host = types.SimpleNamespace(live=lambda endpoint: endpoint)
        context = types.SimpleNamespace(auditor=None, srs=None)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(replay["finalize"](context, "rust", host), "pair")
        port = ("127.0.0.1", 39944)
        self.assertEqual(events, [port, "wait", port, "wait", port, "ledger"])


class RetainedReportTests(unittest.TestCase):
    """Compare the retained reports with their current sources."""

    REPORT_DIRECTORY = ROOT / "docs/development/host-conformance"
    PAUSED_REPORTS = {
        "android-emulator.json": "android-emulator",
        "cpp.json": "cpp",
        "swift-ios-simulator.json": "swift-ios-simulator",
        "swift-macos.json": "swift-macos",
    }
    PAUSED_REASON = "host paused by the owner, 26 Dec"

    def test_retained_reports_agree(self):
        directory = self.REPORT_DIRECTORY
        paths = {path.name: path for path in directory.glob("*.json")}
        required = {"rust.json", "node.json", *self.PAUSED_REPORTS}
        allowed = required | {"browser.json"}
        self.assertTrue(required <= paths.keys(), f"missing reports: {sorted(required - paths.keys())}")
        self.assertFalse(paths.keys() - allowed, f"unexpected reports: {sorted(paths.keys() - allowed)}")
        if "browser.json" not in paths:
            print("browser.json: absent")
        names = required | ({"browser.json"} if "browser.json" in paths else set())
        reports = []
        current = {}
        for name in sorted(names):
            report = json.loads(paths[name].read_bytes())
            missing = CHECK["REPORT"] - report.keys()
            extra = report.keys() - CHECK["REPORT"]
            self.assertFalse(extra, f"{name}: unexpected fields {sorted(extra)}")
            # A report from older source may also record fewer build outputs. A current one may not.
            if name in self.PAUSED_REPORTS:
                self.assertLessEqual(missing, {"compilerDigest"}, f"{name}: only compilerDigest may be absent")
                self.assertEqual(report.get("host"), self.PAUSED_REPORTS[name])
                print(f"{name}: {self.PAUSED_REASON}")
                continue
            self.assertFalse(missing, f"{name}: missing fields {sorted(missing)}")
            reports.append(report)
            current[report["host"]] = report["source"]
        self.assertEqual({report["host"] for report in reports} & {"rust", "node"}, {"rust", "node"})
        pending = HOSTS.keys() - current.keys()
        inventory = runpy.run_path(str(ROOT / "scripts/pending_evidence.py"))
        waiting = inventory["check"](ROOT)
        archived = {name for name in names if str(paths[name].relative_to(ROOT)) in waiting}
        if archived:
            rows = {}
            for report in reports:
                name = report["host"] + ".json"
                expected = CHECK["OPERATION"]
                if name in archived and report["operation"] != expected:
                    historical = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["historical_input"]
                    self.assertEqual(historical(str(paths[name].relative_to(ROOT))), report)
                    with self.assertRaisesRegex(CHECK["ConformanceError"], "operation: expected"):
                        CHECK["check_contents"](report)
                    expected = {**expected, "manifestSha256":
                                "3dcb0b502bd0508dd002aa7917321acaf49c1ecb237967a6320f482669e57739"}
                with mock.patch.dict(CHECK["check_contents"].__globals__, OPERATION=expected):
                    host = CHECK["check_contents"](report)
                self.assertNotIn(host, rows)
                rows[host] = report
                if f"{host}.json" in archived:
                    print(f"{paths[host + '.json'].relative_to(ROOT)}: needs evidence")
                else:
                    CHECK["check_report"](report)
            result = CHECK["compare_checked"](rows, tuple(pending))
        else:
            result = CHECK["compare"](reports, tuple(pending))
        self.assertEqual(set(result["compared"]), set(current))
        self.assertEqual(set(result["pending"]), set(pending))
        self.assertIs(result["complete"], not pending)
        self.assertIs(result["releaseApproved"], False)
        table = CHECK["table"](result, reports)
        for host in set(self.PAUSED_REPORTS.values()) - current.keys():
            [row] = [line for line in table.splitlines() if line.startswith(f"| {host} |")]
            self.assertEqual(row.count("Pending"), 4)


if __name__ == "__main__":
    unittest.main()
