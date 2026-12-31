from contextlib import redirect_stdout
import copy
from functools import reduce
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

from record_faults import accepted_changes, places, refuse_every_change

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
TRACE = runpy.run_path(str(ROOT / "scripts/proofs/stop-trace.py"))
read, repository, build, compare = (
    TRACE[name] for name in ("read", "repository", "build", "compare"))
KEPT, HOSTILE = read(ROOT / TRACE["TRACE"]), read(ROOT / TRACE["HOSTILE"])
FACTS = repository(ROOT)
OTHER = "9" * 64
COPIED = (*TRACE["FILES"], *TRACE["PLAN_FILES"], *HOSTILE["testFiles"],
          *(TRACE[name] for name in ("HOSTILE", "KERNEL", "ACCEPTED", "VERIFIER_FILE",
                                       "FINGERPRINTS", "PLAN_FILE")),
          "midnight-releases.json", f"profiles/{TRACE['PROFILE']}-target.json")
FREE_VALUES = {
    "only a new build gives it": r"live\.manifestSha256",
    "only the node of the run gives it, no value may stand for two things":
        r"live\.stops\.[AB]\.(address|(deploy|stop)\.(block|transaction|readAtBlock))",
    "only the node of the run gives it, the order is checked":
        r"live\.stops\.[AB]\.(deploy|stop)\.(height|readAtHeight)",
    "check looks for it in the history of this clone": r"commit"}

FIRST, SECOND = (KEPT["live"]["stops"][name] for name in "AB")


def at(record, place):
    return reduce(lambda value, key: value[key], place, record)


def put(record, place, value):
    at(record, place[:-1])[place[-1]] = value


def leaves(record):
    return [place for place in places(record) if not isinstance(at(record, place), dict | list)]


def replaced_everywhere(record):
    """Yield the places of each value with a record that holds another value in all of them."""
    groups = {}
    for place in leaves(record):
        value = at(record, place)
        groups.setdefault((type(value), value), []).append(place)
    for (kind, value), found in groups.items():
        changed = copy.deepcopy(record)
        for place in found:
            text = kind is str and ("e" if value[:1] != "e" else "d") + value[1:]
            put(changed, place, not value if kind is bool else value + 1 if kind is int else text)
        yield found, changed


def copied_over(record, chosen):
    """Yield each pair of places with a record that holds the value of the second in both."""
    for place in chosen:
        for source in chosen:
            if type(at(record, place)) is type(at(record, source)) and at(record, place) != at(
                    record, source):
                changed = copy.deepcopy(record)
                put(changed, place, at(record, source))
                yield place, source, changed


def refusal(check, *given):
    try:
        check(*given)
    except SystemExit as reason:
        return str(reason)
    return None


class KeptRecord(unittest.TestCase):
    def test_passes_and_names_what_is_not_checked(self):
        named = TRACE["check"](ROOT, KEPT)
        self.assertEqual(named[:len(TRACE["UNCHECKED"])], list(TRACE["UNCHECKED"]))
        for record in (None, [], "text"):
            self.assertEqual(refusal(compare, FACTS, record), "stop trace: the record is no object")

    def test_every_single_change_is_refused(self):
        refuse_every_change(self, KEPT, lambda record: compare(FACTS, record))

    def test_every_value_that_is_changed_everywhere_is_refused_or_named(self):
        used = set()
        for found, changed in replaced_everywhere(KEPT):
            if refusal(compare, FACTS, changed) is None:
                names = {".".join(map(str, place)) for place in found} - {"live.commit"}
                reasons = {reason for name in names for reason, free in FREE_VALUES.items()
                           if re.fullmatch(free, name)}
                self.assertEqual(len(reasons), 1, f"accepted: {names}")
                used |= reasons
        self.assertEqual(used, set(FREE_VALUES))

    def test_no_entry_of_the_run_takes_the_value_of_another(self):
        chosen = [place for place in leaves(KEPT) if place[0] == "live"]
        accepted = [(place, source) for place, source, changed in copied_over(KEPT, chosen)
                    if refusal(compare, FACTS, changed) is None]
        self.assertEqual(accepted, [])


class WrongRecords(unittest.TestCase):
    """The wrong records that the review of 30 December 2026 found, and one for each other link."""

    def refuses(self, reason, *changes):
        record = copy.deepcopy(KEPT)
        for place, value in changes:
            put(record, place.split("."), value)
        self.assertRegex(refusal(compare, FACTS, record) or "accepted", reason)

    def test_another_first_state_that_all_entries_repeat(self):
        self.refuses("the expected first state is not the rebuilt one",
                     *((f"live.{place}.stateSha256", "0" * 64)
                       for place in ("expected", "stops.A.deploy", "stops.B.deploy")))

    def test_another_end_state_that_both_stops_repeat(self):
        self.refuses("stop A: the end state is not the rebuilt one",
                     *((f"live.stops.{code}.stop.stateSha256", "0" * 64) for code in "AB"))

    def test_one_transaction_for_two_events(self):
        value = KEPT["live"]["stops"]["A"]["deploy"]["transaction"]
        self.refuses(f"{value} stands for two things", ("live.stops.A.stop.transaction", value))

    def test_one_block_at_two_heights(self):
        self.refuses("a height names two blocks, or a block has two heights",
                     ("live.stops.A.stop.block", KEPT["live"]["stops"]["A"]["deploy"]["block"]))

    def test_two_blocks_at_one_height(self):
        self.refuses("a height names two blocks, or a block has two heights",
                     ("live.stops.A.deploy.readAtBlock", "0" * 64))

    def test_an_indexer_or_a_toolkit_is_no_node(self):
        releases = read(ROOT / "midnight-releases.json")["releases"]
        images = {f"{name}@{digest}": row for row in releases
                  for name, digest in row.get("images", {}).items() if name != TRACE["NODE"]}
        self.assertGreater(len(images), 1)
        for image, row in images.items():
            with self.subTest(image=image):
                self.refuses("live.node has another text", ("live.node", image), (
                    "node", {key: row.get(key) for key in ("version", "ledger")}))
        self.refuses("the node is no published version",
                     ("live.node", f"{TRACE['NODE']}@sha256:{OTHER}"))

    def test_an_unknown_entry_without_a_value(self):
        self.refuses("another value than this repository gives: record.unexpected",
                     ("unexpected", None))

    def test_two_values_for_one_key(self):
        text = (ROOT / TRACE["TRACE"]).read_text()
        twice = text.replace('"operation":', '"operation": "Different.stop", "operation":', 1)
        self.assertNotEqual(twice, text)
        with TemporaryDirectory() as folder:
            path = Path(folder) / "twice.json"
            path.write_text(twice)
            self.assertEqual(refusal(read, path), "the record gives operation twice")

    def test_each_link_has_its_own_reason(self):
        for reason, place, value in (
                ("another circuit", "circuitSha256", OTHER),
                ("another circuit", "circuitBytes", 13697),
                ("another contract", "contractSha256", OTHER),
                ("another plan", "planSha256", OTHER),
                ("not the key of the circuit", "expected.verifierSha256", OTHER),
                ("stop A: the installed key", "stops.A.deploy.verifierSha256", OTHER),
                ("stop B: the first state", "stops.B.deploy.stateSha256", OTHER),
                ("stop A: a read before", "stops.A.stop.readAtHeight", FIRST["stop"]["height"] - 1),
                ("stop A: the readback is not before", "stops.A.deploy.readAtHeight", FIRST["stop"]["height"] + 1),
                ("the two runs overlap", "stops.A.stop.readAtHeight", SECOND["deploy"]["height"] + 1),
                ("no whole number from 1", "stops.A.stop.height", True)):
            with self.subTest(place=place, value=value):
                self.refuses(reason, (f"live.{place}", value))
        for place in (("deploy",), ("stop", "verifierSha256"), ("secondStop",)):
            record = copy.deepcopy(KEPT)
            del at(record, ("live", "stops", "B", *place[:-1]))[place[-1]]
            self.assertIn(f"live.stops.B.{'.'.join(place)} is missing",
                          refusal(compare, FACTS, record))


class FreshRun(unittest.TestCase):
    """A run draws new codes, so its record names their fingerprints."""

    def setUp(self):
        self.live = copy.deepcopy(KEPT["live"])
        self.live["fingerprints"] = {"A": "a" * 64, "B": "b" * 64}
        before, after = TRACE["rebuilt_states"](FACTS["key"], self.live["fingerprints"])
        self.live["expected"]["stateSha256"] = before
        for stop in self.live["stops"].values():
            stop["deploy"]["stateSha256"], stop["stop"]["stateSha256"] = before, after

    def test_a_run_with_its_own_codes_is_accepted_and_every_single_change_refused(self):
        trace = build(FACTS, self.live)
        self.assertEqual(trace["live"], self.live)
        refuse_every_change(self, trace, lambda record: compare(FACTS, record))

    def test_the_states_belong_to_the_fingerprints_of_the_run(self):
        prints = self.live["fingerprints"]
        first = "stop trace: the expected first state is not the rebuilt one"
        for changed in ({"A": prints["B"], "B": prints["A"]}, prints | {"B": OTHER}, FACTS["fingerprints"]):
            self.assertEqual(refusal(build, FACTS, self.live | {"fingerprints": changed}), first)
        del self.live["fingerprints"]
        self.assertEqual(refusal(build, FACTS, self.live), first)

    def test_a_fingerprint_stands_for_nothing_else(self):
        self.live["manifestSha256"] = self.live["fingerprints"]["A"]
        self.assertEqual(refusal(build, FACTS, self.live),
                         f"stop trace: {'a' * 64} stands for two things")

    def test_try_writes_nothing_and_write_uses_the_same_check(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        (root / TRACE["TRACE"]).parent.mkdir(parents=True)
        record = root / "live.json"
        main = TRACE["main"]
        for commit, refused in ((KEPT["commit"], None), ("8" * 40, "a named commit is missing")):
            record.write_text(json.dumps(self.live | {"commit": commit}))
            for mode in ("try", "write"):
                (root / TRACE["TRACE"]).unlink(missing_ok=True)
                with (self.subTest(mode=mode, commit=commit),
                      mock.patch.dict(main.__globals__, ROOT=root,
                                      new_trace=lambda _, live: TRACE["new_trace"](ROOT, live)),
                      mock.patch("sys.argv", ["", mode, str(record)]),
                      redirect_stdout(io.StringIO())):
                    self.assertEqual(refusal(main), refused and f"stop trace: {refused}")
                    self.assertEqual((root / TRACE["TRACE"]).exists(),
                                     mode == "write" and not refused)


class Repository(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        for name in COPIED:
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, self.root / name)

    def refuses(self, reason):
        self.assertRegex(refusal(repository, self.root) or "accepted", reason)

    def edit(self, name, old, new):
        text = (self.root / name).read_text()
        self.assertIn(old, text)
        (self.root / name).write_text(text.replace(old, new, 1))

    def test_accepts_the_files_of_this_checkout(self):
        self.assertEqual(repository(self.root), FACTS)

    def test_each_other_file_is_refused(self):
        for name, old, new, reason in (
                (TRACE["ACCEPTED"], "stop", "Stop", "is not the accepted claim"),
                (TRACE["PROOF"], ": Rules EitherKey", ": Rules EitherKeyLeak", "another theorem"),
                ("proofs/EitherKeyBytesFront.lean", "[\n  123", "[\n  124",
                 "names another circuit"),
                ("tests/EitherKey/Hostile.lean", "namespace", "namespace ",
                 "Hostile.lean is another file")):
            with self.subTest(name=name):
                self.edit(name, old, new)
                self.refuses(reason)
                shutil.copyfile(ROOT / name, self.root / name)
        (self.root / TRACE["VERIFIER_FILE"]).write_bytes(b"another key")
        self.refuses("verifier-key.bin is not the key of the circuit")

    def test_a_version_that_contradicts_the_claim_is_refused(self):
        profile = f"profiles/{TRACE['PROFILE']}-target.json"
        for ledger in ("9.9.9", "10.1.0.0-rc.0", "10.1.0.0-rc.22", "10.1.0.0"):
            with self.subTest(ledger=ledger):
                (self.root / profile).write_text(json.dumps(read(ROOT / profile) | {"ledger": ledger}))
                self.refuses("the target has another ledger than the claim")
        shutil.copyfile(ROOT / profile, self.root / profile)
        releases = read(ROOT / "midnight-releases.json")
        row, = [row for row in releases["releases"] if KEPT["live"]["node"].partition("@")[2]
                == row.get("images", {}).get(TRACE["NODE"])]
        row["ledger"] = "10.1.0.0-rc.2"
        (self.root / "midnight-releases.json").write_text(json.dumps(releases))
        self.assertEqual(refusal(build, repository(self.root), KEPT["live"]),
                         "stop trace: the node has another ledger than the claim")

    def test_a_module_of_the_test_and_its_digest_cannot_leave_together(self):
        for name in HOSTILE["testFiles"]:
            if name.endswith(".rs") and not name.endswith("main.rs"):
                with self.subTest(name=name):
                    hostile = copy.deepcopy(HOSTILE)
                    del hostile["testFiles"][name]
                    (self.root / TRACE["HOSTILE"]).write_text(json.dumps(hostile))
                    (self.root / name).unlink()
                    self.refuses(f"the module {Path(name).name} of the test is gone")
                    shutil.copyfile(ROOT / name, self.root / name)

    def test_another_kept_plan_does_not_fit_the_run(self):
        (self.root / TRACE["PLAN_FILE"]).write_text("{}")
        self.assertEqual(refusal(build, repository(self.root), KEPT["live"]),
                         "stop trace: the run used another plan")

    def test_other_fingerprints_with_their_own_digests_do_not_fit_the_run(self):
        known = read(ROOT / TRACE["FINGERPRINTS"])
        for name in "AB":
            changed = copy.deepcopy(known)
            changed[f"fingerprint{name}"] = "e" + known[f"fingerprint{name}"][1:]
            codes = [bytes.fromhex(changed[f"fingerprint{code}"]) for code in "AB"]
            key = (ROOT / TRACE["VERIFIER_FILE"]).read_bytes()
            states = {}
            for state, stopped in (("before", False), ("after", True)):
                states[state] = TRACE["digest"](
                    TRACE["rebuild_stop_state"].stop(key, *codes, stopped=stopped))
                changed["reconstruction"]["stop"][state] |= {
                    "actualSha256": states[state], "expectedSha256": states[state]}
            (self.root / TRACE["FINGERPRINTS"]).write_text(json.dumps(changed))
            facts = repository(self.root)
            self.assertEqual(TRACE["rebuilt_states"](facts["key"], facts["fingerprints"]),
                             list(states.values()))
            logged = {key: value for key, value in KEPT["live"].items() if key != "fingerprints"}
            self.assertEqual(refusal(build, facts, logged),
                             "stop trace: the expected first state is not the rebuilt one")

    def test_every_change_of_the_second_checkers_record_is_refused(self):
        kernel = read(ROOT / TRACE["KERNEL"])
        fit, form = TRACE["fit"], TRACE["SECOND_KERNEL"]
        found = accepted_changes(kernel, lambda record: fit(record, form, "second checker"))
        a_count_edited_by_hand_is_not_found = {("changed", ("declarations",))}
        self.assertEqual(found, a_count_edited_by_hand_is_not_found)
        for key, value, reason in (("exportSha256", "no digest", "exportSha256 has another text"),
                                   ("declarations", -1, "declarations is no whole number from 1"),
                                   ("axioms", "propext sorryAx", "axioms has another text"),
                                   ("theorem", "EitherKeyProof.other", "theorem has another text")):
            (self.root / TRACE["KERNEL"]).write_text(json.dumps(kernel | {key: value}))
            self.refuses(reason)

    def test_other_counts_than_the_claim_are_refused(self):
        for more, control in ((1, 8144), (0, 8146)):
            hostile = copy.deepcopy(HOSTILE)
            hostile |= {"changedCases": 5329 + more,
                        "casesWithControlContract": 5334 + more + control}
            hostile["controlContract"]["cases"] = control
            [(place, refused)] = hostile["wires"]["%v0"]["refusedBy"].items()
            hostile["wires"]["%v0"] |= {"cases": 11 + more, "refusedBy": {place: refused + more}}
            (self.root / TRACE["HOSTILE"]).write_text(json.dumps(hostile))
            self.refuses("another number of values than the claim")

    def commit(self):
        for words in ("init --quiet", "add .", "-c user.name=t -c user.email=t@localhost commit "
                      "--quiet --no-verify -m state", "rev-parse HEAD"):
            done = subprocess.run(["git", "-C", str(self.root), *words.split()], check=True,
                                  text=True, capture_output=True)
        return done.stdout.strip()

    def test_files_of_another_commit_are_refused_and_an_absent_one_is_named(self):
        for name, key in ((TRACE["KERNEL"], "commit"), (TRACE["HOSTILE"], "commit")):
            self.edit(name, read(self.root / name)[key], "8" * 40)
        absent = f"commit {'8' * 40}, which this clone does not have"
        first = self.commit()
        trace = build(repository(self.root), KEPT["live"] | {"commit": first})
        self.assertEqual(TRACE["check"](self.root, trace), [*TRACE["UNCHECKED"], absent])
        self.assertEqual(refusal(TRACE["new_trace"], self.root, trace["live"]),
                         "stop trace: a named commit is missing")

    def test_the_run_binds_the_contract_and_the_second_checker_binds_the_proofs(self):
        self.edit(TRACE["HOSTILE"], HOSTILE["commit"], "8" * 40)
        run = self.commit()
        self.edit("proofs/EitherKeyView.lean", "namespace", "namespace ")
        checked = self.commit()

        def answer(live, kernel):
            self.edit(TRACE["KERNEL"], read(self.root / TRACE["KERNEL"])["commit"], kernel)
            trace = build(repository(self.root), KEPT["live"] | {"commit": live})
            return refusal(TRACE["check"], self.root, trace)

        self.assertIsNone(answer(run, checked))
        self.assertIn(f"proofs/EitherKeyView.lean is another file than in commit {run[:9]}",
                      answer(run, run))
        self.edit(TRACE["CONTRACT"], "already stopped", "stopped already")
        changed = self.commit()
        self.edit(TRACE["CONTRACT"], "stopped already", "already stopped")
        self.assertIn(f"{TRACE['CONTRACT']} is another file than in commit {changed[:9]}",
                      answer(changed, checked))


class SharedDefinitions(unittest.TestCase):
    """A change below a recorded theorem gives a note with every record to renew."""

    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.texts = {"Noctium/Low.lean": "def low := 1\n", "Noctium/Beside.lean": "def beside := 1\n",
                      "proofs/High.lean": "import Lean\nimport Noctium.Low\n",
                      **dict.fromkeys(TRACE["IMPORTS"]["SETTINGS"], "1\n"),
                      **{theorem: "import proofs.High\n" for theorem, _ in TRACE["RESTS"].values()}}
        for name, text in self.texts.items():
            self.write(name, text)
        for words in ("init -q", "add .", "-c user.name=t -c user.email=t@localhost commit -qm state"):
            subprocess.run(["git", *words.split()], cwd=self.root, check=True)
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=self.root, check=True,
                                capture_output=True, text=True).stdout.strip()
        self.record(commit)

    def write(self, name, text):
        (self.root / name).parent.mkdir(parents=True, exist_ok=True)
        (self.root / name).write_text(text)

    def record(self, commit):
        for name in TRACE["RESTS"]:
            self.write(name, json.dumps({"commit": commit}))

    def test_every_file_below_a_theorem_is_seen(self):
        theorems = {theorem for theorem, _ in TRACE["RESTS"].values()}
        for record, (theorem, _) in TRACE["RESTS"].items():
            self.assertIsNone(TRACE["stale"](self.root, record))
            for name, text in self.texts.items():
                with self.subTest(record=record, name=name):
                    self.write(name, text + "-- changed\n")
                    found = TRACE["stale"](self.root, record)
                    self.write(name, text)
                    if name == "Noctium/Beside.lean" or name in theorems - {theorem}:
                        self.assertIsNone(found)
                    else:
                        self.assertIn(f"and {name} changed below {theorem}", found)

    def test_the_reason_names_every_record_and_its_command(self):
        self.write("Noctium/Low.lean", "def low := 2\n")
        with mock.patch.dict(os.environ, GITHUB_ACTIONS="false"):
            text = "\n".join(TRACE["notes"](self.root))
        for named in ("tests/either-key-vocabulary.txt", *TRACE["RESTS"], TRACE["TRACE"],
                      "examples/TwoPersonBlind/CLAIM.md",
                      "replay-either-key.sh --kernel --record", "stop-trace.py write",
                      "replay-cell-calls.sh --kernel --record",
                      "Renew once, before the step from next to main"):
            self.assertIn(named, text)
        with mock.patch.dict(os.environ, GITHUB_ACTIONS="true"):
            lines = TRACE["notes"](self.root)
        self.assertEqual(len(lines), len(TRACE["RESTS"]))
        start = "::warning title=Renew before the step to main::"
        shown = [line.removeprefix(start) for line in lines]
        self.assertFalse(any(line.startswith("::") or "\n" in line for line in shown), lines)
        self.assertEqual("\n".join(shown).replace("%0A", "\n").replace("%25", "%"), text)
        self.assertEqual(TRACE["annotation"]("5%\r\n"), f"{start}5%25%0D%0A")

    def test_a_commit_that_this_clone_does_not_have_is_refused(self):
        self.record("8" * 40)
        for record in TRACE["RESTS"]:
            self.assertIn(f"{record}: git cannot compare with commit {'8' * 40}",
                          refusal(TRACE["stale"], self.root, record))

    def test_the_command_for_the_page_writes_the_commit_of_the_record(self):
        page = "examples/TwoPersonBlind/CLAIM.md"
        text = (ROOT / page).read_text()
        self.write(page, text)
        self.record("12345678" * 5)
        _, renewals = TRACE["RESTS"][TRACE["TWO_CODES"]]
        subprocess.run(["bash", "-c", dict(renewals)[page]], cwd=self.root, check=True)
        old = read(ROOT / TRACE["TWO_CODES"])["commit"][:9]
        self.assertEqual((self.root / page).read_text(),
                         text.replace(f"Noctium commit {old}", "Noctium commit 123456781"))


if __name__ == "__main__":
    unittest.main()
