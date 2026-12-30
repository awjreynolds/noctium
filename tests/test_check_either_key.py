import copy
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key.py"))
compare, sampled = CHECK["compare"], CHECK["sampled"]


def rows(leaks):
    names = [f"{state}, code {code}" for state in ("one", "two") for code in "AB"]
    other = [["30", "7"], ["0", "7"]] if leaks else [["30", "7"], ["30", "7"]]
    expected = [{"case": name, "fields": list(other[i % 2]), "reads": ["5"]}
                for i, name in enumerate(names)]
    proved = [row | {"returns": {"done": True}, "secrets": 32, "skipped": 0, "k": 13}
              for row in expected]
    return expected, copy.deepcopy(proved)


def changes(value):
    if isinstance(value, dict):
        for key, item in value.items():
            yield key, {name: other for name, other in value.items() if name != key}
            for path, other in changes(item):
                yield f"{key}.{path}", value | {key: other}
    elif isinstance(value, list):
        for i, item in enumerate(value):
            yield f"{i} missing", value[:i] + value[i + 1:]
            yield f"{i} twice", value[:i + 1] + value[i:]
            for path, other in changes(item):
                yield f"{i}.{path}", value[:i] + [other] + value[i + 1:]
    elif isinstance(value, bool):
        yield "changed", not value
        yield "as a number", int(value)
    elif isinstance(value, int):
        yield "changed", value + 1
    else:
        yield "changed", value + "1"


WRITER = runpy.run_path(str(ROOT / "scripts/proofs/write-either-key-bytes.py"))
LOCAL = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))["LOCAL"]
REPORTED_ONLY = ("skipped.changed", "k.changed")
REFUSAL = "^EitherKey.*: (another (number|record|result)|[a-z]+ differ from the proof)"


class AcceptedClaim(unittest.TestCase):
    ACCEPTED = "316351831ff8761c22c82a8998960112a70cdd1f084518bab9f6f1285fcd39b5"

    def test_the_accepted_text_stands_unchanged_above_the_note(self):
        text = (ROOT / "examples/EitherKey/CLAIM.md").read_text()
        accepted, line, note = text.partition("\n---\n")
        self.assertEqual(sha256(accepted.encode()).hexdigest(), self.ACCEPTED)
        self.assertIn(WRITER["SIGNED"], accepted)
        self.assertTrue(line and note.strip().startswith("Note of "))


class CompareProofs(unittest.TestCase):
    def test_accepts_equal_fields_and_the_expected_leak(self):
        for contract, leaks in (("EitherKey", False), ("EitherKeyControl", False),
                                ("EitherKeyLeak", True)):
            self.assertEqual(len(compare(contract, *rows(leaks))), 2)

    def test_refuses_a_leak_elsewhere_and_a_missing_leak(self):
        for contract, leaks in (("EitherKey", True), ("EitherKeyControl", True),
                                ("EitherKeyLeak", False)):
            with self.assertRaisesRegex(SystemExit, "the codes differ in"):
                compare(contract, *rows(leaks))

    def test_refuses_every_change(self):
        for contract, leaks in (("EitherKey", False), ("EitherKeyLeak", True)):
            for side in range(2):
                given = rows(leaks)
                for path, changed in changes(given[side]):
                    if path.endswith(REPORTED_ONLY):
                        continue
                    pair = [changed if i == side else given[i] for i in range(2)]
                    with self.subTest(contract=contract, side=side, path=path):
                        with self.assertRaisesRegex(SystemExit, REFUSAL):
                            compare(contract, *pair)


class CompareLiteral(unittest.TestCase):
    data = bytes(range(256)) + b"abc" * 100

    def test_accepts_the_literal_of_the_file(self):
        WRITER["compare"](WRITER["literal"](self.data), self.data)

    def test_counter_literal_tracks_every_emitted_byte(self):
        held = (ROOT / "tests/SlotTrace/Bytes.lean").read_bytes()
        parts = re.findall(rb"ArtifactBytes.Bytes := \[([0-9,\s]+)\]", held)
        data = bytes(int(n) for part in parts for n in part.split(b","))
        render = WRITER["counter_literal"]
        self.assertEqual(render(data), held)
        for i, byte in enumerate(data):
            for replacement in (bytes([byte ^ 1]), b"", bytes([byte, byte])):
                self.assertNotEqual(render(data[:i] + replacement + data[i + 1:]), held)
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "counter.zkir"
            command = [sys.executable, WRITER["__file__"], str(file), "--check", "--counter"]
            file.write_bytes(data)
            subprocess.run(command, capture_output=True, check=True)
            file.write_bytes(data + b" ")
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("counter literal differs", result.stderr)

    def test_blind_checker_rejects_one_whitespace_change(self):
        folder = ROOT / "tests/EitherKeyBlind"
        texts = {name: (folder / name.removeprefix("EitherKey")).read_text()
                 for name in WRITER["IMPORTED"]}
        data = WRITER["read_literal"](texts)
        place = data.index(b" ")
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "EmergencyStop.stop.zkir"
            command = [sys.executable, WRITER["__file__"], str(file), "--check", "--blind"]
            file.write_bytes(data)
            subprocess.run(command, capture_output=True, check=True)
            file.write_bytes(data[:place] + b"\t" + data[place + 1:])
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertEqual(result.stderr.strip(), f"the literal differs from the file at byte {place}")

    def test_names_the_first_changed_byte(self):
        text = WRITER["literal"](self.data)
        for place in range(len(self.data)):
            changed = bytearray(self.data)
            changed[place] ^= 1
            with self.assertRaisesRegex(SystemExit, f"differs from the file at byte {place}$"):
                WRITER["compare"](text, bytes(changed))
        for other in (self.data[:-1], self.data + b"x"):
            with self.assertRaisesRegex(SystemExit, "differs from the file at byte"):
                WRITER["compare"](text, other)

    def test_file_and_literal_cannot_change_together(self):
        texts = {name: (ROOT / "proofs" / name).read_text() for name in WRITER["IMPORTED"]}
        signed = WRITER["read_literal"](texts)
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / "scripts/proofs/write-either-key-bytes.py"
            script.parent.mkdir(parents=True)
            script.write_text(Path(WRITER["__file__"]).read_text())
            (Path(tmp) / "proofs").mkdir()
            file = Path(tmp) / "EitherKey.stop.zkir"
            for data, status in ((signed, 0), (signed + b"\n", 1)):
                file.write_bytes(data)
                subprocess.run([sys.executable, script, file], check=True)
                checked = subprocess.run([sys.executable, script, file, "--check"],
                                         capture_output=True, text=True)
                self.assertEqual(checked.returncode, status, checked.stderr)
        self.assertIn("the signed claim names the file", checked.stderr)

    def test_refuses_every_changed_line(self):
        texts = WRITER["literal"](self.data)
        refusal = "^the (literal|circuit)|^a part of the literal"
        for name in texts:
            lines = texts[name].splitlines(keepends=True)
            for i, line in enumerate(lines):
                for other in ("", line + line, "x" + line, line.rstrip("\n") + " -- x\n"):
                    text = "".join(lines[:i]) + other + "".join(lines[i + 1:])
                    if text == texts[name]:
                        continue
                    with self.subTest(name=name, line=line, other=other):
                        with self.assertRaisesRegex(SystemExit, refusal):
                            WRITER["compare"](texts | {name: text}, self.data)


def calls():
    codes = [bytes([byte]) * 32 for byte in (3, 2, 4, 2)]
    digests = [list(sha256(code).digest()) for code in codes]
    return [{"case": f"state {i // 2}, code {'AB'[i % 2]}", "code": list(codes[i]),
             "A": digests[i // 2 * 2], "B": digests[i // 2 * 2 + 1]} for i in range(4)]


class SampledCalls(unittest.TestCase):
    def test_accepts_two_codes_in_two_states(self):
        sampled("EitherKey", calls())

    def test_refuses_the_same_code_twice(self):
        for pair in (0, 2):
            given = calls()
            given[pair + 1]["code"] = given[pair]["code"]
            with self.assertRaisesRegex(SystemExit, "a code does not open digest B"):
                sampled("EitherKey", given)

    def test_refuses_the_first_pair_twice(self):
        with self.assertRaisesRegex(SystemExit, "both pairs start from the same digest A"):
            sampled("EitherKey", calls()[:2] * 2)

    def test_refuses_one_digest_for_both_codes(self):
        given = calls()
        for case in given[:2]:
            case["B"] = case["A"]
            case["code"] = given[0]["code"]
        with self.assertRaisesRegex(SystemExit, "both digests are the same"):
            sampled("EitherKey", given)

    def test_refuses_every_change(self):
        for path, changed in changes(calls()):
            with self.subTest(path=path):
                with self.assertRaisesRegex(SystemExit, "^EitherKey: "):
                    sampled("EitherKey", changed)


class ReplaySchedule(unittest.TestCase):
    REPLAY = "scripts/proofs/replay-either-key.sh"
    WORK = """#!/usr/bin/env bash
echo "+ $1 ${*:2}" >> "$ROOT/log"
sleep 0.02
echo "- $1 ${*:2}" >> "$ROOT/log"
if [[ ${EITHER_KEY_PRINT:-} == 1 && $* == *tests/EitherKeyRules.lean ]]; then
  echo "the vocabulary"
  exit
fi
[[ -z ${EITHER_KEY_PRINT:-} && ( -z ${FAIL:-} || "$*" != *"$FAIL"* ) ]]
"""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        (self.root / self.REPLAY).parent.mkdir(parents=True)
        shutil.copy(ROOT / self.REPLAY, self.root / self.REPLAY)
        for name, text in {
            "bin/work": self.WORK,
            "bin/lake": '#!/usr/bin/env bash\n[[ $1 == build ]] || work "$LEAN_NUM_THREADS" "$@"\n',
            "bin/cargo": '#!/usr/bin/env bash\nwork "$CARGO_BUILD_JOBS" cargo\n',
            "bin/python3": '#!/usr/bin/env bash\nwork "$((3 * ${RAYON_NUM_THREADS:-1}))" "$@"\n',
            "scripts/noctium-dev-env.sh": 'PATH="$ROOT/bin:$PATH"\nCARGO_TARGET_DIR=$ROOT\n'
                                          'NOCTIUM_CHECKOUT=$ROOT\n',
            "scripts/proofs/mint-source-closure.sh": (
                'work "$((NOCTIUM_PROOF_JOBS * LEAN_NUM_THREADS))" closure\n'
                'base_lean_path=/library\n'
                'isolated_lean() { work "$LEAN_NUM_THREADS" "$@"; }\n'),
        }.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            path.chmod(0o755)

    def replay(self, *options, **settings):
        (self.root / "log").unlink(missing_ok=True)
        result = subprocess.run(
            ["bash", str(self.root / self.REPLAY), *options], capture_output=True, text=True,
            check=False, env=os.environ | {"ROOT": str(self.root), "LEAN_NUM_THREADS": "3",
                                         "MIDNIGHT_PP": ""} | settings)
        log = (self.root / "log").read_text().splitlines()
        self.assertEqual(list((self.root / "build/experiments").iterdir()), [])
        return result, [line.split(" ", 2) for line in log]

    def test_no_more_than_four_threads_run(self):
        for options in ((), ("--kernel",)):
            result, log = self.replay(*options, EITHER_KEY_PRINT="0")
            self.assertEqual(result.returncode, 0, result.stderr)
            used, peak = 0, 0
            for sign, threads, _ in log:
                used += int(threads) if sign == "+" else -int(threads)
                peak = max(peak, used)
            self.assertEqual((used, peak), (0, 4))

    def test_only_the_kernel_option_runs_the_kernel_files(self):
        local = [name for name, (script, _) in LOCAL.items() if script == self.REPLAY]
        self.assertEqual(len(local), 13)
        for options, runs in (((), False), (("--kernel",), True)):
            result, log = self.replay(*options)
            text = "\n".join(what for sign, _, what in log if sign == "+")
            self.assertIn("/Blind/EmergencyStop.stop.zkir --check --blind", text)
            self.assertIn("/Parcel/ParcelTally.unloadPair.zkir --check --counter", text)
            self.assertIn("tests/SlotTrace/Contract.lean", text)
            for part in ("Contract", "BytesFront", "BytesBack", "Bytes", "Source"):
                self.assertIn(f"tests/EitherKeyBlind/{part}.lean", text)
            if runs:
                order = [text.index(f"tests/EitherKeyBlind/{part}.lean")
                         for part in ("Kernel", "View", "Proof")]
                self.assertEqual(order, sorted(order))
            for name in [*local, "check-either-key-disjunction.py",
                         "check-either-key-second-kernel.py"]:
                self.assertEqual(name in text, runs, name)
            self.assertEqual("NOT RUN: the kernel proofs" in result.stderr, not runs)

    def test_only_the_record_option_renews_the_vocabulary_and_the_export(self):
        vocabulary = self.root / "tests/either-key-vocabulary.txt"
        vocabulary.parent.mkdir()
        for options in ((), ("--kernel",), ("--kernel", "--record")):
            vocabulary.write_text("old\n")
            result, log = self.replay(*options)
            self.assertEqual(result.returncode, 0, result.stderr)
            renews = "--record" in options
            self.assertEqual(vocabulary.read_text(), "the vocabulary\n" if renews else "old\n")
            calls = [what for sign, _, what in log if sign == "+" and "second-kernel.py" in what]
            self.assertEqual([call.endswith(".py --record") for call in calls], [renews] * len(calls))
        result = subprocess.run(["bash", str(self.root / self.REPLAY), "--record"],
                                capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 2)

    def test_the_parameters_are_fetched_first_and_only_into_the_own_folder(self):
        fetch = f"-B scripts/proving_parameters.py --fetch {self.root}/build/verified-params"
        _, log = self.replay()
        self.assertEqual([what for _, _, what in log[:2]], [fetch, fetch])
        _, log = self.replay(MIDNIGHT_PP="/given")
        self.assertFalse([what for _, _, what in log if "proving_parameters" in what])

    def test_each_failed_worker_fails_the_replay(self):
        _, log = self.replay("--kernel")
        workers = [what for sign, _, what in log if sign == "+"]
        names = {word for what in workers for word in what.split()
                 if word.endswith((".lean", ".py")) and word != "NoctiumMain.lean"}
        self.assertEqual(len(names), 39)
        for name in sorted(names | {"closure", "cargo"}):
            with self.subTest(name=name):
                result, _ = self.replay("--kernel", FAIL=name)
                self.assertEqual(result.returncode, 1)


if __name__ == "__main__":
    unittest.main()
