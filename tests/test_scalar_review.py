"""Check what both parts of the ScalarWitness review must share with the program and its runs."""
from collections import Counter
from contextlib import redirect_stderr
from copy import deepcopy
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT / "sdk/typescript/test"), *sys.path]):
    import scalar_review as reviews

SOURCES = {"proofs/Policy.lean": "policy\n", "contracts/WitnessSource.lean": "source\n"}
OPERATION_PIN = "a" * 64
RUNS = {reviews.RUNS["hosts"]: "hosts\n", reviews.RUNS["native"]: "native\n"}
HOSTS = reviews.RUNS["hosts"]
COMMON = {"schemaVersion": 2, "operation": reviews.OPERATION, "releaseApproved": False}
SIGNATURE = {**COMMON, "state": "signed", "reviewer": {"kind": "agent", "name": "a reader", "model": "a model"},
             "scope": "both files", "limits": "nothing was run", "findings": []}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def git(root, *arguments):
    return subprocess.run(
        ["git", "-C", root, "-c", "user.name=test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", *arguments],
        check=True, capture_output=True, text=True).stdout.strip()


class Review(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.pins = {}
        for patched in (patch.object(reviews, "ROOT", self.root), patch.object(reviews, "PINS", self.pins)):
            patched.start()
            self.addCleanup(patched.stop)
        git(self.root, "init", "-q")
        self.older = self.commit({**SOURCES, "proofs/Policy.lean": "an older policy\n"})
        self.revision = self.commit(SOURCES)
        rows = [{"operation": "TypedWitness.Other.claim", "index": 0},
                {"operation": reviews.OPERATION, "index": 1}]
        self.registry = json.dumps({"sources": [{"operations": rows}]}).encode()
        provenance = {"modelSha256": "d" * 64,
                      "sourceSha256": {name: sha(text) for name, text in SOURCES.items()},
                      "relatedEvidenceSha256": {
                          "sdk-registry.json": hashlib.sha256(self.registry).hexdigest()}}
        self.report = {"operation": reviews.OPERATION, "roles": [
            {"role": role, "policyDeclaration": "Policy", "provenance": deepcopy(provenance)}
            for role in ("functional", "privacy", "native-soundness")]}
        self.source = {
            **SIGNATURE, "part": "source",
            "entrypointIndex": 1, "reviewedRevision": self.revision, "operationProfileSha256": OPERATION_PIN,
            "sourceSha256": {name: sha(text) for name, text in SOURCES.items()}, "policy": "Policy",
            "modelSha256": {role["role"]: "d" * 64 for role in self.report["roles"]}}
        for name, text in RUNS.items():
            self.write(name, text)
        self.run_part = {
            **SIGNATURE, "part": "run",
            "runSha256": {name: sha(text) for name, text in RUNS.items()}}
        self.sign_source()
        self.sign_run()

    def write(self, name, text):
        (self.root / name).parent.mkdir(parents=True, exist_ok=True)
        (self.root / name).write_text(text)

    def commit(self, files):
        for name, text in files.items():
            self.write(name, text)
        git(self.root, "add", ".")
        git(self.root, "commit", "-q", "-m", "sources")
        return git(self.root, "rev-parse", "HEAD")

    def sign(self, part, record):
        text = json.dumps(record)
        self.write(reviews.FILES[part], text)
        self.pins[part] = sha(text)

    def sign_source(self, **changes):
        self.sign("source", {"proofProfileSha256": sha(reviews.RENDER(self.report)), **self.source, **changes})

    def sign_run(self, **changes):
        self.sign("run", {"sourceReviewSha256": self.pins["source"], **self.run_part, **changes})

    def unsign(self, part, **changes):
        self.sign(part, {**COMMON, "part": part, "state": "not signed", "reason": "a new program", **changes})

    def verify(self, registry=None):
        notes = io.StringIO()
        with redirect_stderr(notes):
            pin = reviews.verify_source_review(self.report, sha(reviews.RENDER(self.report)), OPERATION_PIN,
                                               self.registry if registry is None else registry)
        self.notes = notes.getvalue()
        return pin

    def refuses(self, reason, *, registry=None, **changes):
        self.sign_source(**changes)
        with self.assertRaisesRegex(ValueError, reason):
            self.verify(registry)


class SourcePart(Review):
    def test_the_review_of_this_program_is_accepted(self):
        self.assertEqual(self.verify(), self.pins["source"])
        self.assertEqual(self.notes, "")

    def test_an_unsigned_source_part_stops_the_start(self):
        self.unsign("source")
        with self.assertRaisesRegex(reviews.NotSigned, "the source part of .* is not signed"):
            self.verify()

    def test_a_missing_file_is_not_an_unsigned_part(self):
        (self.root / reviews.FILES["source"]).unlink()
        with self.assertRaisesRegex(FileNotFoundError, Path(reviews.FILES["source"]).name):
            self.verify()

    def test_the_run_signature_does_not_cover_the_source(self):
        self.sign("source", {**self.source, "part": "run"})
        with self.assertRaisesRegex(ValueError, "the source part of .* signs something else"):
            self.verify()

    def test_a_changed_review_an_unknown_state_and_a_release_are_refused(self):
        path = self.root / reviews.FILES["source"]
        path.write_text(path.read_text() + "\n")
        with self.assertRaisesRegex(ValueError, "the source part of .* differs from its pin"):
            self.verify()
        self.refuses("unknown state", state="approved")
        self.refuses("unknown state", releaseApproved=True)
        self.refuses("signs something else", operation="TypedWitness.Other.claim")

    def test_a_signed_part_has_exactly_its_own_fields(self):
        for part, record in (("source", self.source | {"proofProfileSha256": "0" * 64}),
                             ("run", self.run_part | {"sourceReviewSha256": "0" * 64})):
            for name in record:
                with self.subTest(part=part, missing=name), self.assertRaisesRegex(ValueError, "lacks"):
                    self.sign(part, {key: value for key, value in record.items() if key != name})
                    reviews.signed(part)
            with self.subTest(part=part), self.assertRaisesRegex(ValueError, "adds the field approvedBy"):
                self.sign(part, {**record, "approvedBy": "a person"})
                reviews.signed(part)
        self.refuses("signs something else", schemaVersion=1)

    def test_a_signature_names_a_coding_agent(self):
        reader = SIGNATURE["reviewer"]
        for reviewer in ("a reader", {}, {**reader, "kind": "human"}, {**reader, "name": " "}, {**reader, "model": None},
                         {**reader, "approval": "full"}, {key: reader[key] for key in ("kind", "name")}):
            with self.subTest(reviewer=reviewer):
                self.refuses("does not name the agent", reviewer=reviewer)

    def test_a_signature_states_its_scope_limits_and_findings(self):
        for change in ({"scope": ""}, {"scope": ["both files"]}, {"limits": " "}, {"limits": None},
                       {"findings": "none"}, {"findings": [""]}, {"findings": None}):
            with self.subTest(change=change):
                self.refuses("does not state its scope, limits and findings", **change)
        self.sign_source(findings=["the policy names no failure"])
        self.assertEqual(self.verify(), self.pins["source"])

    def test_an_unsigned_part_carries_no_part_of_a_signature(self):
        for change in ({"reviewer": SIGNATURE["reviewer"]}, {"runSha256": {}}, {"reason": ""}):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "unsigned but not empty"):
                self.unsign("source", **change)
                reviews.signed("source")
        with self.assertRaisesRegex(ValueError, "unknown state"):
            self.unsign("source", releaseApproved=True)
            reviews.signed("source")

    def test_another_subject_is_refused(self):
        for change in ({"proofProfileSha256": "0" * 64}, {"operationProfileSha256": "0" * 64},
                       {"policy": "Other"}, {"modelSha256": {"functional": "d" * 64}}):
            with self.subTest(change=change):
                self.refuses(reviews.OTHER_SUBJECT, **change)

    def test_another_entrypoint_is_refused(self):
        for index in (0, 2, True, "1", None):
            with self.subTest(index=index):
                self.refuses("covers another entrypoint", entrypointIndex=index)

    def test_the_index_comes_from_the_registry_of_the_proofs(self):
        moved = json.loads(self.registry)
        moved["sources"][0]["operations"][1]["index"] = 0
        self.refuses("covers another SDK registry", registry=json.dumps(moved).encode(), entrypointIndex=0)

    def test_the_digests_decide_when_the_reviewed_commit_is_gone(self):
        gone = "0" * 40
        self.sign_source(reviewedRevision=gone)
        self.assertEqual(self.verify(), self.pins["source"])
        self.assertIn(f"no commit {gone}", self.notes)
        self.write("proofs/Policy.lean", "a weaker policy\n")
        with self.assertRaisesRegex(ValueError, "proofs/Policy.lean changed after"):
            self.verify()

    def test_a_reachable_reviewed_commit_must_have_the_reviewed_sources(self):
        self.refuses("the reviewed revision has another proofs/Policy.lean", reviewedRevision=self.older)

    def test_the_review_and_the_proofs_name_the_same_sources(self):
        [first, second] = SOURCES
        self.refuses(f"covers {first}", sourceSha256={second: sha(SOURCES[second])})
        self.refuses("covers proofs/New.lean",
                     sourceSha256={**self.source["sourceSha256"], "proofs/New.lean": "0" * 64})
        self.refuses(f"the proof profile covers another {first}",
                     sourceSha256={**self.source["sourceSha256"], first: "0" * 64})

    def test_the_sources_of_every_role_are_compared(self):
        self.report["roles"][2]["provenance"]["sourceSha256"]["proofs/Policy.lean"] = "0" * 64
        self.refuses("covers two versions of proofs/Policy.lean")
        self.report["roles"][2]["provenance"]["sourceSha256"] = {}
        self.refuses("names no source")

    def test_a_file_that_the_reviewed_commit_never_had_is_refused(self):
        self.write("proofs/New.lean", "new\n")
        for role in self.report["roles"]:
            role["provenance"]["sourceSha256"]["proofs/New.lean"] = sha("new\n")
        self.refuses("has no proofs/New.lean",
                     sourceSha256={**self.source["sourceSha256"], "proofs/New.lean": sha("new\n")})

    def test_a_name_or_a_short_commit_is_no_revision(self):
        for revision in ("HEAD", self.revision[:12], None):
            with self.subTest(revision=revision):
                self.refuses("names no revision", reviewedRevision=revision)


class RunPart(Review):
    def refuses_run(self, reason, run="hosts"):
        with self.assertRaisesRegex(ValueError, reason) as raised:
            reviews.signed_run(run)
        return raised.exception

    def test_each_signed_run_is_returned(self):
        for run in ("hosts", "native"):
            self.assertEqual(reviews.signed_run(run), RUNS[reviews.RUNS[run]].encode())

    def test_a_run_is_no_evidence_without_the_run_part(self):
        self.unsign("run")
        self.assertIsInstance(self.refuses_run("the run part of .* is not signed"), reviews.NotSigned)

    def test_a_run_is_no_evidence_without_the_source_part(self):
        self.unsign("source")
        self.sign_run()
        self.assertIsInstance(self.refuses_run("the source part of .* is not signed"), reviews.NotSigned)

    def test_a_run_that_the_review_does_not_name_is_not_signed(self):
        self.write(reviews.RUNS["native-loss"], RUNS[HOSTS])
        self.assertIsInstance(self.refuses_run("does not sign", "native-loss"), reviews.NotSigned)

    def test_each_run_has_an_explicit_state(self):
        self.assertEqual(reviews.run_states(), {"hosts": "signed", "native": "paused", "native-loss": "paused"})
        self.unsign("run")
        self.assertEqual(reviews.run_states(),
                         {"hosts": "not signed", "native": "paused", "native-loss": "paused"})
        self.sign_run()
        self.write(HOSTS, "another run\n")
        with self.assertRaisesRegex(ValueError, "changed after it was signed"):
            reviews.run_states()

    def test_a_run_changed_after_the_signature_is_refused(self):
        self.write(HOSTS, "another run\n")
        self.assertNotIsInstance(self.refuses_run("changed after it was signed"), reviews.NotSigned)

    def test_a_reviewed_source_changed_after_the_signature_ends_every_run(self):
        self.write("proofs/Policy.lean", "policy\n-- a comment\n")
        for run in ("hosts", "native"):
            self.assertNotIsInstance(self.refuses_run("proofs/Policy.lean changed after", run), reviews.NotSigned)
        with self.assertRaisesRegex(ValueError, "proofs/Policy.lean changed after"):
            reviews.run_states()

    def test_the_source_signature_does_not_cover_the_runs(self):
        self.sign("run", {**self.source, "runSha256": self.run_part["runSha256"]})
        self.refuses_run("the run part of .* signs something else")

    def test_a_new_source_review_needs_a_new_run_signature(self):
        self.sign_source(policy="Another policy")
        self.refuses_run("signed for another source review")


class ReplayPass(Review):
    def test_each_pass_needs_its_own_state_of_the_source_part(self):
        reviews.main([])
        with self.assertRaisesRegex(SystemExit, "Run without --first-pass"):
            reviews.main(["--first-pass"])
        self.unsign("source")
        reviews.main(["--first-pass"])
        with self.assertRaisesRegex(SystemExit, "source part is not signed"):
            reviews.main([])
        with self.assertRaisesRegex(SystemExit, "usage"):
            reviews.main(["--first"])

    def test_the_ordinary_pass_stops_when_a_signed_source_changed(self):
        self.write("proofs/Policy.lean", "another policy\n")
        with self.assertRaisesRegex(SystemExit, "proofs/Policy.lean changed after the ScalarWitness review"):
            reviews.main([])
        self.unsign("source")
        reviews.main(["--first-pass"])


class ProofReplay(unittest.TestCase):
    def replay(self, status, *options):
        """Run the proof replay up to its review step in an empty checkout."""
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "scripts/proofs").mkdir(parents=True)
            (root / "tools").mkdir()
            script = shutil.copy(ROOT / "scripts/proofs/replay-sdk-scalar.sh", root / "scripts/proofs")
            (root / "scripts/noctium-dev-env.sh").touch()
            for tool, code in (("python3", status), ("lake", 9)):
                path = root / "tools" / tool
                path.write_text(f'#!/bin/sh\necho "{tool} $*" >> "{root}/calls"\nexit {code}\n')
                path.chmod(0o755)
            result = subprocess.run(["bash", script, "report", *options], capture_output=True, text=True, check=False,
                                    env={**os.environ, "PATH": f"{root}/tools:{os.environ['PATH']}"})
            self.kept = [str(path) for path in (root / "build/experiments").glob("sdk-scalar.*")]
            calls = root / "calls"
            return result, calls.read_text().splitlines() if calls.is_file() else []

    def test_the_review_decides_before_any_proof(self):
        for options in ((), ("--first-pass",)):
            with self.subTest(options=options):
                result, calls = self.replay(1, *options)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(calls, [" ".join(("python3 -B sdk/typescript/test/scalar_review.py", *options))])

    def test_a_missing_input_stops_the_replay_and_is_named(self):
        with tempfile.NamedTemporaryFile() as file:
            present = {"NOCTIUM_PAIR_WITNESS_PROOF_SRS": file.name, "NOCTIUM_PAIR_CALLER_PROOF_SRS": file.name,
                       "NOCTIUM_SDK_BOUNDARY_REPORT": file.name}
            for name in present:
                with self.subTest(name=name), patch.dict(os.environ, present | {name: ""}):
                    result, calls = self.replay(0)
                    self.assertEqual((result.returncode, len(calls)), (2, 1))
                    self.assertIn(f"missing input: set {name} ", result.stderr)
            with patch.dict(os.environ, present):
                self.assertNotIn("missing input", self.replay(0)[0].stderr)

    def test_a_stopped_replay_keeps_and_names_its_folder(self):
        with tempfile.NamedTemporaryFile() as file:
            present = {"NOCTIUM_PAIR_WITNESS_PROOF_SRS": file.name, "NOCTIUM_PAIR_CALLER_PROOF_SRS": file.name,
                       "NOCTIUM_SDK_BOUNDARY_REPORT": file.name}
            for options in ((), ("--first-pass",)):
                with self.subTest(options=options), patch.dict(os.environ, present):
                    result, calls = self.replay(0, *options)
                    self.assertEqual((result.returncode, calls[-1].split()[0]), (9, "lake"))
                    folder, = self.kept
                    self.assertIn("The replay stopped. Its reports, rows and new records are in", result.stderr)
                    self.assertTrue(result.stderr.rstrip().endswith(Path(folder).name))

    def test_an_unknown_option_is_refused(self):
        result, calls = self.replay(0, "--first")
        self.assertEqual((result.returncode, calls), (2, []))
        self.assertIn("usage", result.stderr)


TOOL = r'''#!/bin/sh
tool=${0##*/}
call="$tool $*"
echo "$call" >> "$CALLS"
if [ -n "${RENDEZVOUS:-}" ]; then
  marker=
  case "$call" in
    *" proofs/SDKScalarFinality.lean") marker=scalar ;;
    "leanexport proofs.SDKPairWitnessPolicy "*) marker=witness ;;
    *" proofs/SDKPairArgumentsElaboration.lean") marker=arguments ;;
    *" proofs/SDKPairCallerPolicy.lean") marker=caller ;;
    "leanexport proofs.SDKConstructorInspectPolicy "*) marker=inspect ;;
    *" proofs/SDKInitializerPolicy.lean") marker=initializer ;;
  esac
  if [ -n "$marker" ]; then
    touch "$RENDEZVOUS.$marker"
    for name in scalar witness arguments caller inspect initializer; do
      attempts=0
      until [ -f "$RENDEZVOUS.$name" ]; do
        attempts=$((attempts + 1))
        [ "$attempts" -lt 150 ] || exit 64
        sleep .02
      done
    done
  fi
fi
for last; do
  if [ "$tool" = cargo ]; then echo "test $last ... ok"; fi
done
IFS=:
for part in $FAIL; do
  case "$call" in *"$part"*) exit 3 ;; esac
done
case "$call" in
  *check-sdk-inventory.sh*)
    for name in sdk-registry.json callbacks.tsv scalar-statement.json readbacks/sdk-one-readback.json \
      initializer-deployment/corpus.json initializer-deployment/report.json; do
      mkdir -p "$(dirname "$2/$name")"
      touch "$2/$name"
    done ;;
  *scripts/proofs/check-sdk-*-registration.py*) touch "$3/replay.json" ;;
  *'env which leanexport') echo leanexport ;;
esac
case "$last" in /*-report) mkdir "$last" ;; esac
exit 0
'''


class CollectingPass(unittest.TestCase):
    """Run every step of the proof replay with tools that only write down their call."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        for folder in ("scripts/proofs", "tools", ".lake/build/bin", "build/experiments"):
            (self.root / folder).mkdir(parents=True)
        self.script = shutil.copy(ROOT / "scripts/proofs/replay-sdk-scalar.sh", self.root / "scripts/proofs")
        (self.root / "scripts/noctium-dev-env.sh").touch()
        (self.root / "input").touch()
        for tool in ("tools/python3", "tools/lake", "tools/lean", "tools/cargo", "tools/bash", "tools/cmp",
                     "tools/leanexport", ".lake/build/bin/noctium"):
            (self.root / tool).write_text(TOOL)
            (self.root / tool).chmod(0o755)

    def replay(self, *options, fail=(), rendezvous=False):
        calls, report = self.root / "calls", self.root / "report"
        calls.write_text("")
        env = {**os.environ, "PATH": f"{self.root}/tools:{os.environ['PATH']}", "CALLS": str(calls),
               "FAIL": ":".join(fail), **dict.fromkeys((
                   "NOCTIUM_PAIR_WITNESS_PROOF_SRS", "NOCTIUM_PAIR_CALLER_PROOF_SRS",
                   "NOCTIUM_SDK_BOUNDARY_REPORT"), str(self.root / "input"))}
        env.pop("NOCTIUM_SCALAR_EDITION", None)
        if rendezvous:
            env["RENDEZVOUS"] = str(self.root / "ready")
        result = subprocess.run([shutil.which("bash"), self.script, report, *options],
                                capture_output=True, text=True, check=False, env=env)
        kept = list((self.root / "build/experiments").iterdir())
        failed = [line.split() for folder in kept if (folder / "failed-checks").is_file()
                  for line in (folder / "failed-checks").read_text().splitlines()]
        made = report.exists()
        for folder in (*kept, *([report] if made else ())):
            shutil.rmtree(folder)
        return result, calls.read_text().splitlines(), failed, made

    def test_six_operations_meet_before_their_shared_checks(self):
        result, calls, failed, made = self.replay(rendezvous=True)
        self.assertEqual((result.returncode, failed, made), (0, [], True), result.stderr)
        self.assertEqual(len(list(self.root.glob("ready.*"))), 6)

        def index(fragment):
            matches = [i for i, call in enumerate(calls) if fragment in call]
            self.assertTrue(matches, fragment)
            return matches[0]

        for consumer, producers in (
            ("proofs/SDKPairNativeJoin.lean", ("SDKCallerObservers.lean", "SDKPairArgumentsFrame.lean")),
            ("check-sdk-inspect-runtime.sh", ("check-sdk-initializer-abi.py", "check-sdk-inspect-abi.py")),
            ("check-named-sdk-readbacks.py", ("check-sdk-scalar-readback.py", "check-sdk-pair-readback.py",
                                              "check-sdk-caller-readback.py", "check-sdk-inspect-readback.py")),
        ):
            for producer in producers:
                self.assertLess(index(producer), index(consumer), producer)

    def test_every_deferred_check_runs_in_the_complete_pass(self):
        def calls(*options):
            result, lines, failed, made = self.replay(*options)
            self.assertTrue(made, result.stderr)
            self.assertFalse(failed)
            self.assertEqual(result.returncode, int(options == ("--first-pass",)))
            return Counter(re.sub(r"build/experiments/sdk-scalar[.][a-zA-Z0-9]{6}", "run",
                                  line.replace(str(self.root) + "/", "").removeprefix("python3 -B "))
                           for line in lines)

        first, records, complete = calls("--first-pass"), calls("--check-records"), calls()
        coverage = "scripts/proofs/sdk-operation-coverage.py run/scalar-report "
        policy = "--inventory run --policy sdk-development-v1"
        early = ("-m unittest tests.test_sdk_pair_finality tests.test_sdk_pair_composition.ComposedReceipt "
                 "tests.test_sdk_pair_witness_call.PairWitnessCallTest tests.test_sdk_finality_roles "
                 "tests.test_sdk_scalar_deployed_identity")
        finality = Counter([
            "-m unittest tests.test_sdk_pair_finality tests.test_sdk_pair_composition tests.test_sdk_pair_witness_call "
            "tests.test_sdk_finality_roles tests.test_sdk_finalized_identity tests.test_sdk_scalar_deployed_identity",
            coverage + policy,
            "tests/check-sdk-operation-coverage.py report run",
            "tests/check-sdk-registration-coverage.py report",
            "tests/check-sdk-scalar-edition.py report run/first input run/scalar-statement.json",
        ])
        registrations = [f"scripts/proofs/check-sdk-{op}-registration.py run/{op}-registration run/first leanexport"
                         for op in ("scalar", "pair")]
        review = ["sdk/typescript/test/scalar_review.py", "sdk/typescript/test/check-scalar-profile.py report",
                  "scripts/proofs/check-named-sdk-readbacks.py run/readbacks"]
        registration = ("-m unittest tests.test_sdk_source_agreement tests.test_sdk_registration_receipt"
                        "{} tests.test_sdk_elaboration_roles")
        retained = Counter([
            *registrations, *review, "tests/check-sdk-scalar-registration.py run/first",
            "-m unittest tests.test_sdk_pair_registration",
            registration.format(""),
            "-m unittest tests.test_sdk_scalar_readback tests.test_sdk_constructor_conformance "
            "tests.test_sdk_inspect_readback tests.test_sdk_pair_readback tests.test_sdk_caller_readback",
        ])
        self.assertEqual(first[registration.format(".RegistrationReceiptTest")], 1)
        for mode in (records, complete):
            self.assertEqual(mode[registration.format("")], 1)
        self.assertEqual(complete - first, retained + finality)
        self.assertEqual(first - complete, Counter([
            early, registration.format(".RegistrationReceiptTest"), *(call + " --produce" for call in registrations),
            *(call + " --first-pass" for call in review if "check-scalar-profile.py" not in call),
            "sdk/typescript/test/check-scalar-profile.py report --first-pass run/first",
            "scripts/proofs/write-sdk-readbacks.py run --first-pass", coverage + "--source-only " + policy,
        ]))
        self.assertEqual(complete - records, finality)
        self.assertEqual(records - complete, Counter([early, coverage + "--records-only " + policy]))
        graph = json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())
        self.assertIn("R6-i-first-pass", graph["R8"]["after"])
        self.assertLessEqual({"R9d-Initializer", "R9d-Pairs", "R6-i4"}, set(graph["R6-i-first-pass"]["after"]))
        steps = (ROOT / "scripts/evidence-steps.sh").read_text()
        self.assertIn('bash "$P/replay-sdk-scalar.sh" "$work/report" --check-records ;;', steps.split("  R6-i)")[1].split("\n  R9d-Initializer)")[0])
        self.assertEqual('traced sdk-operations bash "$P/replay-sdk-scalar.sh" "$work/report"',
                      steps.split("  R8)\n")[1].split(";;")[0].splitlines()[1].strip())

    def test_r8_refuses_an_edition_write_before_replay(self):
        steps = (ROOT / "scripts/evidence-steps.sh").read_text()
        guard = steps.split("  R8)\n")[1].split("traced sdk-operations")[0]
        for value, expected in (("", 0), ("report", 1)):
            result = subprocess.run(["bash", "-ec", guard], capture_output=True,
                                    env={**os.environ, "NOCTIUM_SCALAR_EDITION": value})
            self.assertEqual(result.returncode, expected, result.stderr)

    def test_unsigned_record_producer_and_failed_fresh_emission_stop(self):
        for mode, failure in (("--produce-records", "scalar_review.py"),
                              ("--first-pass", "check-sdk-inventory.sh")):
            result, calls, _, made = self.replay(mode, fail=(failure,))
            self.assertEqual(result.returncode, 3, result.stderr)
            self.assertFalse(made)
            self.assertIn(failure, calls[-1])

    def test_record_production_waits_for_all_six_operations(self):
        result, calls, failed, made = self.replay("--produce-records", rendezvous=True)
        self.assertEqual((result.returncode, failed, made), (0, [], False), result.stderr)
        self.assertIn("write-sdk-readbacks.py", calls[-1])
        self.assertEqual(sum(call.endswith(" --produce") for call in calls), 2)
        self.assertFalse(any("check-named-sdk-readbacks.py" in call for call in calls))
        self.assertFalse(any("sdk-operation-coverage.py" in call for call in calls))
        result, calls, _, _ = self.replay("--produce-records", fail=("check-sdk-caller-readback.py",))
        self.assertEqual(result.returncode, 3)
        self.assertFalse(any("write-sdk-readbacks.py" in call for call in calls))

    def test_without_a_failed_check_only_the_ordinary_pass_passes(self):
        result, calls, failed, made = self.replay()
        self.assertEqual((result.returncode, failed, made), (0, [], True), result.stderr)
        self.assertIn("tests/check-sdk-scalar-edition.py", calls[-1])
        result, calls, failed, made = self.replay("--first-pass")
        self.assertEqual((result.returncode, failed, made), (1, [], True), result.stderr)
        self.assertRegex(calls[-1], r"check-scalar-profile[.]py .* --first-pass .*/first$")
        self.assertIn("the first pass did not end with an error", result.stderr)

    def test_one_failed_check_stops_the_ordinary_pass_and_fails_the_first_pass(self):
        for check in ("replay-sdk-rewrites.sh", "--run scripts/proofs/SDKScalarABI.lean", "check-sdk-scalar-body.py",
                      "inspection_matches_lean_histories", "emitted_pair_pending_responses",
                      "check-named-sdk-readbacks.py", "cmp", "docs/development/sdk-supplement.json",
                      "check-sdk-pair.py /", "--initializer /"):
            with self.subTest(check=check):
                result, calls, failed, made = self.replay(fail=(check,))
                self.assertEqual((result.returncode, failed, made), (3, [], False))
                self.assertTrue(any(check in call for call in calls), check)
                self.assertFalse(any("sdk-operation-coverage.py" in call for call in calls))
                if check in ("--run scripts/proofs/SDKScalarABI.lean", "check-sdk-scalar-body.py",
                             "inspection_matches_lean_histories", "emitted_pair_pending_responses"):
                    self.assertFalse(any("check-named-sdk-readbacks.py" in call for call in calls))
                result, calls, failed, made = self.replay("--first-pass", fail=(check,))
                self.assertEqual((result.returncode, made), (1, False))
                self.assertTrue(failed)
                self.assertIn("The first pass is no evidence. These checks failed:", result.stderr)
                self.assertTrue(any("--initializer /" in call for call in calls))
                self.assertFalse(any("sdk-operation-coverage.py" in call for call in calls))

    def test_the_first_pass_lists_every_failed_check(self):
        names = ["check-sdk-scalar-registration.py", "check-sdk-initializer-deployment.sh",
                 "check-named-sdk-readbacks.py", "check-sdk-pair-registration.py"]
        result, _, failed, _ = self.replay("--first-pass", fail=[f"scripts/proofs/{name}" for name in names])
        self.assertEqual(result.returncode, 1)
        self.assertEqual([Path(next(word for word in line if word.startswith("scripts/"))).name
                          for line in failed], names)
        for line in failed:
            self.assertIn(" ".join(line), result.stderr)

    def test_a_step_that_later_steps_use_stops_both_passes(self):
        for step in ("check-sdk-source-pins.py", "check-sdk-inventory.sh", "lake build", "proofs/SDKScalarPolicy.lean",
                     "sdk-operation-coverage.py"):
            for options in ((), ("--first-pass",)):
                with self.subTest(step=step, options=options):
                    result, calls, failed, made = self.replay(*options, fail=(step,))
                    self.assertEqual((result.returncode, failed, made), (3, [], False))
                    self.assertIn(step, calls[-1])

    def test_the_deployment_check_makes_every_record_and_keeps_a_failure(self):
        script = shutil.copy(ROOT / "scripts/proofs/check-sdk-initializer-deployment.sh", self.root / "scripts/proofs")
        calls = self.root / "calls"
        checks = [f"{folder}/check-sdk-{name}.py" for name in ("initializer-deployment", "deployment-corpus")
                  for folder in ("tests", "scripts/proofs")]
        for fail in ("", *checks):
            with self.subTest(fail=fail):
                calls.write_text("")
                (self.root / "work").mkdir()
                result = subprocess.run(
                    [shutil.which("bash"), script, self.root / "work", self.root / "input", "--exhaustive"],
                    cwd=self.root, capture_output=True, text=True, check=False,
                    env={**os.environ, "PATH": f"{self.root}/tools:{os.environ['PATH']}", "CALLS": str(calls),
                         "FAIL": fail})
                shutil.rmtree(self.root / "work")
                self.assertEqual(result.returncode, 3 if fail else 0, result.stderr)
                self.assertEqual({line.split()[2] for line in calls.read_text().splitlines()[1:]}, set(checks))


class CommittedReview(unittest.TestCase):
    def test_every_part_is_signed_or_says_that_it_is_not(self):
        for part in reviews.FILES:
            try:
                review = reviews.signed(part)
            except reviews.NotSigned:
                continue
            self.assertEqual(review["state"], "signed")


if __name__ == "__main__":
    unittest.main()
