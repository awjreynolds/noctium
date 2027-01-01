import argparse
import importlib.util
import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import random_contracts as random

SPEC = importlib.util.spec_from_file_location("command", ROOT / "scripts/random-contracts.py")
command = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(command)
TEXT = "text: accepted, the text means a refusal"
WRONG_OUTPUT = "call 1 Subject.e0: [WrongOutput] Recorded outputs differ."


def contract(name="r1", **changed):
    entry = {"name": "e0", "accepted": 3, "sealedReads": 0, "refused": [], "recording": []}
    plain = {
        "name": name,
        "stage": "judge",
        "text": [],
        "replay": [],
        "stopped": [],
        "changes": {},
        "entries": [entry],
        "replayed": {"e0": 3},
        "atCircuit": {"e0": 3},
        "attempts": 24,
        "decided": 24,
        "forms": [],
        "instructions": {},
        "operations": {},
        "direct": {},
        "choices": [],
    }
    return plain | changed


def verdict(results, known=None, least=None):
    with redirect_stdout(io.StringIO()):
        report = command.summary(results, [])
    return command.verdict(report, {"known": known or {}, "atLeast": least or {}})


class FailureKinds(unittest.TestCase):
    def test_same_kind_with_other_numbers_and_entries(self):
        self.assertEqual(
            random.kind_of(WRONG_OUTPUT), random.kind_of("call 12 Subject.e1: [WrongOutput] Recorded outputs differ.")
        )
        self.assertNotEqual(
            random.kind_of(WRONG_OUTPUT), random.kind_of("call 1 Subject.e0: refusal")
        )

    def test_position_of_a_compiler_message_is_left_out(self):
        self.assertEqual(
            random.kind_of("Subject.lean:5:1: held"), random.kind_of("Subject.lean:44:3: held")
        )

    def test_each_stage(self):
        invariant = "Subject.lean:1:2: native producer invariant: output 3 differs"
        limit = (
            "Subject.lean:1:2: native producer invariant: native producer resource limit exceeded"
        )
        cases = [
            ({"stage": "crash", "messages": ["Lean ended with exit code -11"]}, "crash: ", True),
            ({"stage": "harness", "messages": ["no record"]}, "harness: ", True),
            ({"stage": "backend", "messages": [invariant]}, "own check: ", True),
            ({"stage": "backend", "messages": [limit]}, "refusal: ", False),
            ({"stage": "frontend", "messages": ["unknown name"]}, "refusal: ", False),
            (contract(replay=[WRONG_OUTPUT]), "replay: ", True),
        ]
        for result, start, fails in cases:
            with self.subTest(result=result):
                self.assertTrue(random.failures(result)[0].startswith(start))
                self.assertEqual(random.failure(result) is not None, fails)
        self.assertEqual(random.failures(contract()), [])

    def test_a_name_that_only_the_compiler_makes_is_internal(self):
        names = [
            "__noctium:order:0",
            "__noctium_let_0_v",
            "_noctium_fold_acc_2",
            "$evaluated",
            "%input_a0",
            "noctium_if_local_3",
        ]
        for name in names:
            with self.subTest(name=name):
                result = {"stage": "frontend", "messages": [f"unknown helper value '{name}'"]}
                self.assertTrue(random.failure(result).startswith("own check: "))
        for name in ("a0", "noctium_uint_type", "noctium_witness_circuit", "o_1", "v__2"):
            with self.subTest(name=name):
                result = {"stage": "frontend", "messages": [f"unknown helper value '{name}'"]}
                self.assertIsNone(random.failure(result))

    def test_a_text_complaint_hides_no_other_failure(self):
        found = random.failures(
            contract(text=[TEXT], replay=[WRONG_OUTPUT], stopped=["exit code 101"])
        )
        self.assertEqual([kind.split(":")[0] for kind in found], ["stopped", "replay", "text"])

    def test_an_entry_without_replay_or_with_a_failed_record_fails(self):
        self.assertEqual(
            random.failures(contract(replayed={})), ["no replay: an entry was never replayed"]
        )
        entry = {"name": "e0", "accepted": 1, "refused": [], "recording": ["unsupported scalar"]}
        self.assertEqual(
            random.failures(contract(entries=[entry])), ["recording: unsupported scalar"]
        )

    def test_a_change_that_nobody_judged_fails(self):
        found = random.failures(contract(changes={random.UNJUDGED: 1}))
        self.assertEqual(found, ["replay: a change was accepted and not judged"])


class Standing(unittest.TestCase):
    def test_only_a_judged_contract_has_files_to_plant_in(self):
        refused = {"stage": "frontend", "messages": ["unknown name"]}
        self.assertEqual(random.standing(refused), "refused")
        self.assertEqual(random.standing(contract()), "passed")
        self.assertEqual(random.standing(contract(text=[TEXT])), "failed")


class Verdict(unittest.TestCase):
    def known(self, *kinds):
        return {"r1": [command.mark(kind) for kind in kinds]}

    def test_known_text_difference_beside_a_wrong_output_or_a_stop(self):
        known = self.known(TEXT)
        self.assertEqual(verdict([contract(text=[TEXT])], known), [])
        self.assertEqual(len(verdict([contract(text=[TEXT], replay=[WRONG_OUTPUT])], known)), 1)
        self.assertEqual(len(verdict([contract(text=[TEXT], stopped=["exit code 101"])], known)), 1)

    def test_a_replay_or_a_stop_is_never_known(self):
        for changed in ({"replay": [WRONG_OUTPUT]}, {"stopped": ["exit"]}, {"replayed": {}}):
            result = contract(**changed)
            self.assertEqual(len(verdict([result], self.known(*random.failures(result)))), 1)

    def test_a_known_error_of_another_seed_or_another_reason(self):
        known = self.known(TEXT)
        self.assertEqual(len(verdict([contract("r2", text=[TEXT])], known)), 1)
        self.assertEqual(len(verdict([contract(text=["text: NEW"])], known)), 1)
        self.assertEqual(verdict([contract()], known), [])

    def test_an_ordinary_refusal_must_be_known_too(self):
        refused = {"name": "r1", "stage": "frontend", "messages": ["unknown name"]}
        self.assertEqual(len(verdict([refused])), 1)
        self.assertEqual(verdict([refused], self.known("refusal: unknown name")), [])

    def test_too_little_reached(self):
        self.assertEqual(len(verdict([contract()], least={"acceptedCalls": 4})), 1)
        self.assertEqual(verdict([contract()], least={"acceptedCalls": 3}), [])


def summary_of(**tally):
    plain = {"calls": 1, "tried": 0, "trials": 0, "refused": 0, "outcomes": {}, "untried": {}}
    return json.dumps({
        "refusedByLedger": 0,
        "refusedByHost": 0,
        "changedValues": {"Subject.e0": plain | tally},
        "refusedAlone": {"Subject.e0": {"rule": "judged"}},
    }).encode()


class Judge(unittest.TestCase):
    def test_refusal_summary_has_no_changed_values(self):
        summary = {"changedValues": {}, "refusedByHost": 1, "refusedByLedger": 2}
        self.assertEqual(random.read_summary(json.dumps(summary)), {"host": 1, "ledger": 2, "changes": {}})

    def test_missing_direct_counts_stop_the_run(self):
        for bad in (None, -1, True):
            summary = json.loads(summary_of()) | {"refusedByLedger": bad}
            with self.assertRaisesRegex(random.Broken, "direct refusal counts"):
                random.read_summary(json.dumps(summary))

    def test_missing_change_counts_stop_the_run(self):
        for summary in (b"", b"{}", b'{"refusedAlone":{}}', b'{"changedValues":[]}'):
            with self.subTest(summary=summary), self.assertRaisesRegex(random.Broken, "changedValues"):
                random.read_summary(summary)

    def test_counts_every_entry_in_the_replay_summary(self):
        summary = json.loads(summary_of(tried=2, refused=2))
        counts = summary["changedValues"]
        counts["Subject.e1"] = dict(counts["Subject.e0"], tried=3, outcomes={"other call": 1})
        self.assertEqual(
            random.read_summary(json.dumps(summary))["changes"],
            {"tried": 5, "refused by the circuit": 4, "other call": 1},
        )

    def test_a_joint_change_counts_once_and_an_untried_one_apart(self):
        kept = {
            "another call": {
                "a0": {"alone": 0, "withOthers": 1},
                "a1": {"alone": 0, "withOthers": 1},
            }
        }
        summary = summary_of(
            tried=3,
            refused=2,
            outcomes={"another call": 1},
            untried={"no reads": 1},
            notRefused=kept,
        )
        self.assertEqual(
            random.read_summary(summary)["changes"],
            {"tried": 3, "refused by the circuit": 2, "another call": 1, "not tried: no reads": 1},
        )

    def test_a_change_without_an_outcome_stops_the_run(self):
        with self.assertRaisesRegex(random.Broken, "counts 3 changes"):
            random.read_summary(summary_of(tried=3, refused=2))

    def answers(self, *complaints, stopped=()):
        return {"complaints": list(complaints), "stopped": list(stopped), "changes": {}, "host": 0, "ledger": 0}

    def judged(self, answers, accepted, refused, **record):
        calls = [[{"operation": "e0"}] * accepted, [{"operation": "e0", **record}] * refused]
        with (
            patch.object(random, "products", return_value=({}, {})),
            patch.object(random, "replay", side_effect=answers),
            patch.object(Path, "read_text", side_effect=map(json.dumps, calls)),
        ):
            return random.judge(contract(), Path("nowhere"))

    def test_every_complaint_about_a_refused_call_differs(self):
        good = self.answers()
        for stop in (
            "refusal", "preparation failed: underflow.", "[Inputs] Invalid", "[WitnessPlan] Plan",
            *(f"witness step 2: [{name}] No" for name in (
                "WalletRead", "WitnessRequest", "WitnessResult", "WitnessStopped", "WitnessLimit",
                "WitnessCompletion", "WitnessFiles")),
        ):
            result = self.judged([good, self.answers(f"call 1 Subject.e0: {stop}")], 1, 1)
            self.assertEqual((len(result["replay"]), result["direct"]["host"]), (1, 0), stop)
        result = self.judged([good, good | {"host": 1}], 1, 1)
        self.assertEqual((result["replay"], result["direct"]["host"]), ([], 1))
        self.assertEqual(result["atCircuit"], {"e0": 1})
        result = self.judged([good, good], 1, 1)
        self.assertEqual(result["direct"], {"circuit": 1, "host": 0, "ledger": 0})
        self.assertEqual(result["atCircuit"], {"e0": 2})

    def test_ledger_refusals_need_a_matching_replay_and_stop_before_the_circuit(self):
        ledger = self.answers() | {"ledger": 1}
        result = self.judged([ledger], 0, 1, ledgerRefusal={})
        self.assertEqual(result["atCircuit"], {})
        host = self.judged([self.answers() | {"host": 1}], 0, 1)
        self.assertEqual(host["atCircuit"], {})
        circuit = self.judged([self.answers()], 0, 1)
        with redirect_stdout(io.StringIO()):
            report = command.summary([result, host, circuit], [])
        self.assertEqual([report["refusedBy" + kind] for kind in ("Ledger", "Host", "Circuit")], [1, 1, 1])
        with self.assertRaisesRegex(random.Broken, "ledger count"):
            self.judged([self.answers()], 0, 1, ledgerRefusal={})
        for message in ("preparation failed", "[CircuitAccepted]"):
            answer = self.answers(f"call 1 Subject.e0: {message}")
            mismatch = self.judged([answer], 0, 1, ledgerRefusal={})
            self.assertTrue(mismatch["replay"])
            self.assertEqual(sum(mismatch["direct"].values()), 0)

    def test_a_host_stop_of_an_accepted_call_differs(self):
        result = self.judged([self.answers("call 1 Subject.e0: [Inputs] Invalid arguments.")], 1, 0)
        self.assertEqual(len(result["replay"]), 1)

    def test_refused_calls_alone_are_replayed(self):
        result = self.judged([self.answers()] * 3, 0, 3)
        self.assertEqual(dict(result["replayed"]), {"e0": 3})

    def test_a_stop_beside_a_disagreement_keeps_both(self):
        result = self.judged(
            [self.answers(WRONG_OUTPUT), self.answers(stopped=["exit code 101"])], 1, 1
        )
        self.assertEqual((len(result["replay"]), len(result["stopped"])), (1, 1))

    def run_replay(self, code, output):
        run = type("Run", (), {"returncode": code, "stdout": output, "stderr": b"{}"})
        with patch.object(random.subprocess, "run", return_value=run):
            return random.replay(Path("nowhere"), [])

    def test_exit_codes(self):
        self.assertEqual(
            self.run_replay(1, b"call 1 S.e0: outputs\n")["complaints"], ["call 1 S.e0: outputs"]
        )
        stopped = self.run_replay(101, b"native project check failed\n")
        self.assertEqual((stopped["complaints"], len(stopped["stopped"])), ([], 1))
        self.assertEqual(len(self.run_replay(1, b"")["stopped"]), 1)

    def found(self, fault="fault", **answer):
        with tempfile.TemporaryDirectory(dir=ROOT / "tests") as folder:
            result = {"folder": folder}
            with (
                patch.object(random, "WORK", Path(folder).parent),
                patch.object(random.random_faults, "plant", return_value=True),
                patch.object(random, "judge", return_value=contract(**answer)),
            ):
                return random.found_after(fault, [result])[0]

    def test_event_faults_need_a_log_disagreement(self):
        for fault in ("event-field-changed", "events-swapped", "event-dropped"):
            with self.subTest(fault=fault):
                self.assertIsNone(self.found(fault, replay=[WRONG_OUTPUT]))
                self.assertEqual(self.found(fault, replay=["call 1 S.e0: [WrongEvents]"]), 1)

    def test_a_renamed_cause_shows_where_the_judge_compares_it(self):
        stop = "call 1 S.e0: witness step 2: [WitnessStopped] Private steps stopped."
        self.assertEqual(self.found("source-cause-renamed", replay=[stop]), 1)
        self.assertIsNone(self.found("later-cause-renamed", replay=[stop]))
        for fault in ("source-cause-renamed", "later-cause-renamed"):
            with self.subTest(fault=fault):
                self.assertEqual(self.found(fault, replay=["call 1 S.e0: preparation failed"]), 1)
                for other in ("[WitnessLimit] No", "[WitnessCompletion] No", "[WalletRead] No"):
                    self.assertIsNone(self.found(fault, replay=[f"call 1 S.e0: {other}"]))

    def test_only_a_disagreement_finds_a_fault(self):
        self.assertEqual(self.found(replay=[WRONG_OUTPUT]), 1)
        self.assertEqual(self.found(replay=[WRONG_OUTPUT], stopped=["exit code 101"]), 1)
        self.assertIsNone(self.found(stopped=["exit code 101"]))
        self.assertIsNone(self.found(replay=["call 1 Subject.e0: [WalletJournal] Private state differs."]))


class FirstFailure(unittest.TestCase):
    def run_first(self, results, ignore=()):
        args = argparse.Namespace(
            seed=1, count=1, block=1, jobs=1, ignore=list(ignore), fault="and-is-or"
        )
        with (
            patch.object(command.random, "run_jobs", return_value=results) as run,
            redirect_stdout(io.StringIO()),
        ):
            code = command.first_failure({}, args)
        self.assertEqual(run.call_args.kwargs["fault"], "and-is-or")
        return code

    def test_exit_code(self):
        self.assertEqual(self.run_first([contract()]), 0)
        self.assertEqual(self.run_first([contract(replay=[WRONG_OUTPUT])]), 1)
        self.assertEqual(self.run_first([contract(text=[TEXT])], ignore=[TEXT]), 0)


class Shrinking(unittest.TestCase):
    def shrunk(self, start, answer):
        def run_jobs(env, jobs, workers, size, fault):
            return [contract(choices=job["choices"], **answer(job["choices"])) for job in jobs]

        first = contract(replay=[WRONG_OUTPUT], choices=start)
        with patch.object(random, "run_jobs", side_effect=run_jobs):
            return random.shrink({}, first)

    def test_finds_the_smallest_choices_that_still_fail(self):
        def answer(choices):
            return {"replay": [WRONG_OUTPUT] if 7 in choices and sum(choices) > 9 else []}

        self.assertEqual(self.shrunk([4, 9, 7, 0, 3, 8, 8, 1], answer), [3, 7])

    def test_other_failures_are_no_progress(self):
        self.assertEqual(self.shrunk([2, 5], lambda _: {"text": [TEXT]}), [2, 5])


class Crashes(unittest.TestCase):
    def compiled(self, answer, names=("a", "b", "c")):
        """Compile the jobs, where answer gives the text, exit code and stop of each process."""
        runs = []

        def lean(env, module, text):
            directory = Path(json.loads(text.split(" ", 2)[2]))
            names = [job["name"] for job in json.loads((directory / "jobs.json").read_text())]
            runs.append(names)
            lines, code, stopped = answer(names)
            for name in names[: lines.count("\n") + 1]:
                (directory / name).mkdir()
            (directory / "results.jsonl").write_text(lines)
            return type("Run", (), {"returncode": code, "stdout": "", "stderr": ""}), stopped

        with (
            tempfile.TemporaryDirectory() as root,
            patch.object(random, "command", side_effect=lean),
        ):
            jobs = [{"name": name} for name in names]
            results = random.compile_jobs({}, jobs, Path(root) / "part")
        return [(row["name"], row["stage"]) for row in results], runs

    def lines(self, names):
        return "".join(json.dumps({"name": name, "stage": "judge"}) + "\n" for name in names)

    def test_a_crash_belongs_to_the_job_without_a_result(self):
        for code in (-11, 1):
            with self.subTest(code=code):
                results, runs = self.compiled(
                    lambda names, code=code: (
                        (self.lines(names[: names.index("b")]), code, "")
                        if "b" in names
                        else (self.lines(names), 0, "")
                    )
                )
                self.assertEqual(results, [("a", "judge"), ("b", "crash"), ("c", "judge")])
                self.assertEqual(runs, [["a", "b", "c"], ["b"], ["c"]])

    def test_a_result_that_was_cut_off_runs_again(self):
        results, runs = self.compiled(
            lambda names: (
                (self.lines("a") + self.lines("b")[:15], -9, "too much")
                if "a" in names
                else (self.lines(names), 0, "")
            )
        )
        self.assertEqual(results, [("a", "judge"), ("b", "judge"), ("c", "judge")])
        self.assertEqual(runs, [["a", "b", "c"], ["b"], ["c"]])

    def test_a_stop_after_the_last_result_keeps_its_reason(self):
        with self.assertRaisesRegex(random.Broken, "^too much memory\n"):
            self.compiled(lambda names: (self.lines(names), -9, "too much memory"))

    def limited(self, held, seconds):
        """Compile a, b and c in real processes that hold and sleep as told, with a small limit."""
        lean = f"""#!{sys.executable}
import json, sys, time
directory = json.loads(sys.stdin.read().splitlines()[1].split(" ", 2)[2])
held = []
with open(directory + "/results.jsonl", "w") as results:
    for job in json.load(open(directory + "/jobs.json")):
        if job["name"] == {held!r}:
            held.append(b"x" * 300_000_000)
        time.sleep({seconds!r}[job["name"]])
        results.write(json.dumps({{"name": job["name"], "stage": "judge"}}) + "\\n")
        results.flush()
"""
        with (
            tempfile.TemporaryDirectory() as root,
            patch.object(random, "library", return_value="none"),
            patch.object(random, "LEAN_MEGABYTES", 200),
        ):
            program = Path(root) / "lean"
            program.write_text(lean)
            program.chmod(0o755)
            with patch.dict("os.environ", PATH=f"{root}:{os.environ['PATH']}"):
                jobs = [{"name": name} for name in ("a", "b", "c")]
                return random.compile_jobs(dict(os.environ), jobs, Path(root) / "part")

    def test_a_contract_that_takes_all_memory_is_named_and_the_run_goes_on(self):
        results = self.limited("b", {"a": 1, "b": 4, "c": 0})
        self.assertEqual(
            [(row["name"], row["stage"]) for row in results],
            [("a", "judge"), ("b", "crash"), ("c", "judge")],
        )
        self.assertEqual(results[1]["messages"], ["Lean used more than 200 MB of memory"])
        self.assertTrue(random.failure(results[1]).startswith("crash: "))

    def test_the_memory_of_an_earlier_contract_blames_no_other(self):
        results = self.limited("a", {"a": 0, "b": 2, "c": 0})
        self.assertEqual(
            [(row["name"], row["stage"]) for row in results],
            [("a", "judge"), ("b", "judge"), ("c", "judge")],
        )


class Workflow(unittest.TestCase):
    def test_a_job_runs_the_short_run(self):
        script = "scripts/check-random-contracts.sh"
        self.assertIn("scripts/random-contracts.py", (ROOT / script).read_text())
        workflow = (ROOT / ".github/workflows/conformance.yml").read_text()
        self.assertIn(f"run: bash {script}", workflow)


if __name__ == "__main__":
    unittest.main()
