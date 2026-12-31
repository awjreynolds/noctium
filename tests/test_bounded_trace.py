import copy
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

from record_faults import refuse_every_change
from test_stop_trace import at, copied_over, leaves, put, refusal, replaced_everywhere

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
TRACE = runpy.run_path(str(ROOT / "scripts/proofs/bounded-trace.py"))
check = TRACE["check"]
COMMIT, COMPILER = "c" * 40, "f" * 64
FREE = (r"scalars\.(address|compilerDigest|inclusionHash|inclusionHeight|intentId|manifestSha256"
        r"|stateSha256|transactionId)",
        r"guarded\.(manifestSha256|(deployment|calls\.[01]\.receipt)\.(blockHash|finalizedHash"
        r"|height|finalizedHeight|extrinsicHash|extrinsicIndex|transactionId|intentId"
        r"|contractAddress|contractStateBytes|contractStateSha256))",
        r"escrow\.(bundles\.(registry|vault)\.(manifestSha256|verifierKeySha256)|extrinsicHash"
        r"|extrinsicIndex|finalizedHash|finalizedHeight|inclusionHash|inclusionHeight|intentId"
        r"|leanVerifiedStatements\.(registry|vault)\.sha256|registryAddress|registryStateSha256"
        r"|transactionId|vaultAddress|vaultStateSha256)")


def digest(number):
    return f"{number:064x}"


def guarded_report():
    """Return a report with the form of the replay and invented chain values."""
    form, _ = TRACE["guarded_form"]()
    rows = [{"blockHash": digest(first), "height": str(height), "finalizedHash": digest(first),
             "finalizedHeight": str(height), "extrinsicHash": digest(first + 1),
             "extrinsicIndex": 4, "transactionId": digest(first + 2),
             "intentId": digest(first + 3), "contractAddress": digest(1), "event": event,
             "contractStateBytes": 900, "contractStateSha256": digest(first % 32 + 4)}
            for first, height, event in ((16, 5, "Deploy"), (32, 8, "Call"), (48, 11, "Call"))]
    calls = [{"expected": expected, "privateRevision": revision, "receipt": row}
             for expected, revision, row in zip("70", ("r2", "r3"), rows[1:], strict=True)]
    return form | {"entrypoint": "GuardedWitness.claim", "manifestSha256": digest(2),
                   "deployment": rows[0], "calls": calls}


def record(commit=COMMIT, compiler=COMPILER):
    """Return the kept receipts with the pins of this checkout and an invented third report."""
    parts = {part: json.loads((ROOT / name).read_text())
             for part, name in TRACE["RECEIPTS"].items()}
    parts["scalars"] |= TRACE["PINS"] | {"compilerRevision": commit}
    for bundle in parts["escrow"]["bundles"].values():
        bundle |= {"compilerDigest": compiler, "compilerRevision": commit}
    return parts | {"commit": commit, "node": TRACE["CHAIN"]["NODE_IMAGE"],
                    "guarded": guarded_report()}


class Record(unittest.TestCase):
    def refuses(self, reason, *changes):
        changed = record()
        for place, value in changes:
            put(changed, [int(key) if key.isdigit() else key for key in place.split(".")], value)
        self.assertRegex(refusal(check, changed, COMPILER) or "accepted", reason)

    def test_the_good_record_passes(self):
        self.assertIsNone(check(record(), COMPILER))
        for other in (None, [], "text", {}):
            self.assertIsNotNone(refusal(check, other, COMPILER))

    def test_every_single_change_is_refused_or_named(self):
        numbers = {("changed", place) for place in leaves(record()) if place[-1] == "extrinsicIndex"
            or place in (("scalars", "inclusionHeight"),
                         ("guarded", "calls", 0, "receipt", "contractStateBytes"))}
        refuse_every_change(self, record(), lambda live: check(live, COMPILER), numbers)

    def test_every_value_that_is_changed_everywhere_is_refused_or_named(self):
        accepted = set()
        for found, changed in replaced_everywhere(record()):
            if refusal(check, changed, COMPILER) is None:
                accepted |= {".".join(map(str, place)) for place in found}
        self.assertEqual({name for name in accepted if name != "commit"
                          and not name.endswith("compilerRevision")
                          and not any(re.fullmatch(free, name) for free in FREE)}, set())

    def test_no_digest_of_a_run_takes_the_value_of_another(self):
        good = record()
        chosen = [place for place in leaves(good) if re.fullmatch("[0-9a-f]{64}", str(at(good, place)))]
        accepted = {place for place, _, changed in copied_over(good, chosen)
                    if refusal(check, changed, COMPILER) is None}
        self.assertEqual(accepted, set())

    def test_the_compiler_digests_are_no_pins(self):
        for value in (TRACE["PINS"]["sourceSha256"], COMPILER):
            self.refuses("stands for two things", ("scalars.compilerDigest", value))

    def test_one_state_has_one_length(self):
        self.refuses("stands for two things", ("guarded.deployment.contractStateBytes", 1))

    def test_the_calls_stand_in_order_on_one_contract(self):
        self.refuses("not in order", ("guarded.calls.0.receipt.height", "5"))
        self.refuses("not in order", ("guarded.calls.1.receipt.finalizedHeight", "10"))
        self.refuses("another contract", ("guarded.calls.1.receipt.contractAddress", digest(3)))
        for place in ("deployment", "calls.1.receipt"):
            self.refuses("the state of another entry",
                         (f"guarded.{place}.contractStateSha256", digest(4)))
        self.refuses("before its block", ("escrow.finalizedHeight", 10))

    def test_one_height_names_one_block(self):
        self.refuses("a height names two blocks", ("guarded.deployment.finalizedHash", digest(9)))
        self.refuses("a height names two blocks", ("escrow.finalizedHash", digest(9)))

    def test_the_guarded_circuit_and_plan_are_those_that_the_run_pins(self):
        replay = (ROOT / "runtime/tests/typed_witness_localnet/guarded.rs").read_text()
        for name in ("circuitSha256", "impactSha256"):
            self.assertIn(guarded_report()[name], replay)


class Files(unittest.TestCase):
    def test_join_takes_the_one_marked_row(self):
        good = record()
        with TemporaryDirectory() as name:
            folder = Path(name)
            for part in ("scalars", "escrow"):
                (folder / part).mkdir()
                (folder / part / "receipt.json").write_text(json.dumps(good[part]))
            row = TRACE["GUARDED"]["MARKER"] + json.dumps(good["guarded"])
            join, target = TRACE["join"], folder / "live.json"
            with mock.patch.dict(join.__globals__, {
                    "SCALARS": TRACE["SCALARS"] | {"OUT": folder / "scalars"},
                    "ESCROW": TRACE["ESCROW"] | {"OUT": folder / "escrow"}}):
                for text in ("nothing\n", f"{row}\n{row}\n"):
                    (folder / "report").write_text(text)
                    self.assertEqual(refusal(join, folder / "report", target), "bounded trace: "
                                     "the GuardedWitness replay did not give one report")
                    self.assertFalse(target.exists())
                (folder / "report").write_text(f"test one ... ok\n{row}\nend\n")
                join(folder / "report", target)
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
            self.assertEqual(json.loads(target.read_text()), good | {"commit": head})

    def test_write_keeps_the_form_of_the_replays_and_refuses_another_compiler(self):
        live, write = record(), TRACE["write"]
        with TemporaryDirectory() as name:
            (Path(name) / "docs/development").mkdir(parents=True)
            with mock.patch.dict(write.__globals__, {
                    "ROOT": Path(name), "compiler_digest": lambda *_: COMPILER}), \
                    mock.patch.object(subprocess, "run") as pins:
                self.assertIn("another compiler", refusal(write, live))
                self.assertEqual(list(Path(name).rglob("*.json")), [])
                pins.assert_not_called()
                live["scalars"]["compilerDigest"] = COMPILER
                write(live)
            self.assertEqual(pins.call_args.args[0][2:],
                             ["scripts/record_pins.py", "write", "bounded"])
            for part, file in TRACE["RECEIPTS"].items():
                self.assertEqual((Path(name) / file).read_text(),
                                 json.dumps(live[part], sort_keys=True, indent=2) + "\n")

    def test_the_program_reads_the_compiler_of_the_checkout(self):
        compiler = TRACE["compiler_digest"]()
        with TemporaryDirectory() as name:
            file = Path(name) / "live.json"
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
            for given, commit, options, reason in (
                    (compiler, head, [], ""), (COMPILER, head, [], "compilerDigest"),
                    (compiler, COMMIT, [], f"{COMMIT} is not in the history"),
                    (compiler, head, ["-O"], "Unset PYTHONOPTIMIZE")):
                status = int(bool(reason))
                file.write_text(json.dumps(record(commit, given)))
                result = subprocess.run(
                    [sys.executable, "-B", *options, "scripts/proofs/bounded-trace.py", "try", str(file)],
                    cwd=ROOT, capture_output=True, text=True, check=False)
                self.assertEqual(result.returncode, status, result.stderr)
                self.assertIn(reason, result.stderr)
                self.assertEqual(TRACE["LATER"] in result.stdout, status == 0)
                self.assertNotRegex(result.stdout.partition("Not checked")[0], "final|happened")


class Script(unittest.TestCase):
    """The real script of the three runs, with stand-ins for every program that it starts."""

    def start(self, broken="none", kept=False):
        """Return the exit code, the Python programs that ran and the files that are left."""
        root = Path(self.enterContext(TemporaryDirectory())).resolve()
        name = "scripts/proofs/replay-bounded-localnet.sh"
        programs = {"scripts/noctium-dev-env.sh": 'export NOCTIUM_CHECKOUT="$PWD"',
                    "bin/lake": "", "bin/cargo": "",
                    "bin/python3": 'echo "${2##*/} ${3:-}" >> ran\n[[ $2 != *"$BROKEN"* ]] || exit 1\n'
                                   'if [[ ${3:-} == join ]]; then echo record > "$5"; fi'}
        for file, text in programs.items():
            (root / file).parent.mkdir(parents=True, exist_ok=True)
            (root / file).write_text(f"#!/usr/bin/env bash\nset -e\n{text}\n")
            (root / file).chmod(0o755)
        (root / name).parent.mkdir()
        (root / name).write_bytes((ROOT / name).read_bytes())
        record = root / "build/experiments/bounded-live.json"
        if kept:
            record.parent.mkdir(parents=True)
            record.write_text("kept")
        result = subprocess.run(
            ["bash", root / name], capture_output=True, text=True, check=False,
            env={"PATH": f"{root / 'bin'}:/usr/bin:/bin", "HOME": str(root), "BROKEN": broken})
        ran = root / "ran"
        return (result.returncode, ran.read_text().splitlines() if ran.exists() else [],
                [file.name for file in (root / "build/experiments").iterdir()])

    def test_the_three_runs_give_one_record_that_is_checked(self):
        self.assertEqual(self.start(), (0, [
            "replay-bounded-scalars-finality.py ", "replay-guarded-witness-finality.py ",
            "replay-eligibility-escrow-funded.py ", "bounded-trace.py join",
            "bounded-trace.py try"], ["bounded-live.json"]))

    def test_a_failed_run_leaves_no_record_and_no_scratch(self):
        for broken in ("bounded-scalars", "guarded-witness", "eligibility-escrow"):
            with self.subTest(broken=broken):
                status, ran, left = self.start(broken)
                self.assertEqual((status, left), (1, []))
                self.assertIn(broken, ran[-1])

    def test_a_kept_record_is_not_overwritten(self):
        self.assertEqual(self.start(kept=True), (2, [], ["bounded-live.json"]))


if __name__ == "__main__":
    unittest.main()
