"""Offline checks for the layout migration record and its unit test list."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-layout-migration.py"))
RAW = REPLAY["RECORD"].read_bytes()
DIGEST = "5" * 64
UNIT = REPLAY["UNIT"]


def manifests(compiler=DIGEST, **digests):
    """Return the manifest of each bundle, all by one compiler except the given ones."""
    names = {name: digests.get(name.replace("-", "_"), compiler) for name in REPLAY["PINS"]}
    compilers = {name: {"sourceDigest": digest} if digest else {} for name, digest in names.items()}
    return {name: json.dumps({"compiler": compiler, "bundle": name,
                              "entries": [{"role": "source", "name": "Contract.lean"}]})
            for name, compiler in compilers.items()}


def pins(texts):
    return {name: hashlib.sha256(text.encode()).hexdigest() for name, text in texts.items()}


MANIFESTS = manifests()
PINS = pins(MANIFESTS)
GOOD = json.dumps(json.loads(RAW) | {
    "trial": False, "compilerDigest": DIGEST, "manifests": MANIFESTS, "pins": PINS})


class RetainedRecordTests(unittest.TestCase):
    def test_retained_record(self):
        result = REPLAY["check_record"](RAW, REPLAY["PIN"])
        expected = (["4", "7", "10", "13", "16", "19", "23", "26", "29"]
                    if result["recordSha256"] == REPLAY["PREVIOUS_RECEIPT"]
                    else ["5", "8", "11", "14", "17", "20", "23", "26", "29"])
        self.assertEqual(result["heights"], expected)
        self.assertIs(result["liveLedgerRun"], False)
        self.assertIs(result["trial"], False)
        self.assertEqual(result["competingTransactions"], 5)

    def test_old_manifests_have_no_live_credit(self):
        report = json.loads(RAW)
        with self.assertRaisesRegex(ValueError, "manifest"):
            REPLAY["validate"](report)
        for name in report["manifests"]:
            changed = copy.deepcopy(report)
            changed["manifests"][name] += " "
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "manifest"):
                REPLAY["validate"](changed, retained=True)

    def test_record_pin(self):
        with self.assertRaisesRegex(ValueError, "record pin"):
            REPLAY["check_record"](RAW + b" ", REPLAY["PIN"])


class UnitTestListTests(unittest.TestCase):
    def setUp(self):
        self.listed = REPLAY["listed_unit_tests"]()

    def output(self, names):
        return "".join(f"test {name} ... ok\n" for name in sorted(names))

    def test_every_listed_test_passed(self):
        self.assertIn(UNIT + "a_migration_is_never_deployed", self.listed)
        passed = REPLAY["check_unit_run"](self.output(self.listed), self.listed)
        self.assertEqual(passed, len(self.listed))

    def test_a_lost_test_is_named(self):
        lost = UNIT + "a_migration_is_never_deployed"
        for output in (self.output(self.listed - {lost}),
                       self.output(self.listed).replace(lost + " ... ok", lost + " ... ignored")):
            with self.assertRaisesRegex(ValueError, "did not pass: " + lost + "$"):
                REPLAY["check_unit_run"](output, self.listed)

    def test_a_new_test_is_named(self):
        new = UNIT + "observe::a_new_test"
        with self.assertRaisesRegex(ValueError, "missing from runtime-suites.json: " + new + "$"):
            REPLAY["check_unit_run"](self.output(self.listed | {new}), self.listed)

    def test_an_empty_list_is_refused(self):
        with self.assertRaisesRegex(ValueError, "did not pass"):
            REPLAY["check_unit_run"]("", set())


class PreparationReached(Exception):
    """The live run passed its first checks. The test goes no further."""


class LiveRunTests(unittest.TestCase):
    """Start live runs in a scratch repository, up to the preparation of the parameters."""

    def setUp(self):
        directory = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.root, self.bundles = directory / "checkout", directory / "bundles"
        for path in {"Noctium/Version.lean", *REPLAY["IDENTITY"]["SOURCES"]} - {"Noctium"}:
            self.write(path, "one\n")
        self.write("README.md", "one\n")
        self.git("init", "-q")
        self.commit()
        identify = REPLAY["IDENTITY"]["compiler_digest"]
        self.enterContext(mock.patch.dict(identify.__globals__, emission_inputs=lambda *_: ({"Noctium/Version.lean"}, [])))
        texts = manifests(identify(self.root, "HEAD", "Contract.lean"))
        for name, text in texts.items():
            (self.bundles / name).mkdir(parents=True)
            (self.bundles / name / "manifest.json").write_text(text)
        self.enterContext(mock.patch.dict(
            REPLAY["run_live"].__globals__, ROOT=self.root, PINS=pins(texts)))
        stop = mock.Mock(side_effect=PreparationReached("prepared"))
        self.enterContext(mock.patch.dict(REPLAY["COUNTER"]["FUNDS"], prepare_parameters=stop))

    def write(self, path, text):
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def git(self, *arguments):
        subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@localhost",
                        "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *arguments],
                       cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "change")

    def start(self):
        REPLAY["run_live"](self.bundles, self.root)

    def test_bundles_of_an_older_compiler_are_refused(self):
        with self.assertRaisesRegex(PreparationReached, "^prepared$"):
            self.start()
        self.write("README.md", "two\n")
        self.commit()
        with self.assertRaisesRegex(PreparationReached, "^prepared$"):
            self.start()
        self.write("Noctium/Version.lean", "two\n")
        self.commit()
        with self.assertRaisesRegex(ValueError, "the bundles name compiler .*, but commit "):
            self.start()


class LayoutMigrationTests(unittest.TestCase):
    def setUp(self):
        self.use_pins(PINS)
        self.report = json.loads(GOOD)
        REPLAY["validate"](self.report)

    def use_pins(self, values):
        patch = mock.patch.dict(REPLAY["validate"].__globals__, PINS=values)
        patch.start()
        self.addCleanup(patch.stop)

    def refuse(self, message):
        with self.assertRaisesRegex(ValueError, message):
            REPLAY["validate"](self.report)

    def refuse_bundles(self, message, texts):
        self.use_pins(pins(texts))
        self.report = json.loads(GOOD) | {"manifests": texts, "pins": pins(texts)}
        self.refuse(message)

    def test_compiler_digest(self):
        self.report["compilerDigest"] = "6" * 64
        self.refuse("the record names another compiler digest than its bundles")
        self.report["compilerDigest"] = None
        self.refuse("the record names no compiler digest")
        del self.report["compilerDigest"]
        self.refuse("the record names no compiler digest")
        for name in PINS:
            with self.subTest(name=name):
                field = name.replace("-", "_")
                self.refuse_bundles(name + " names no compiler digest", manifests(**{field: None}))
                self.refuse_bundles("name different compilers", manifests(**{field: "6" * 64}))
        self.refuse_bundles("next-total and prior-store name different compilers",
                            manifests(next_total="6" * 64))

    def test_bundle_manifests(self):
        for name in PINS:
            with self.subTest(name=name):
                self.report = json.loads(GOOD)
                self.report["manifests"][name] += " "
                self.refuse(name + " manifest")
                del self.report["manifests"][name]
                self.refuse("bundle manifests")

    def test_scope(self):
        for field, value in (("releaseCredit", True), ("releaseCredit", 0),
                             ("trial", True), ("trial", 0), ("code", "0" * 39), ("code", None),
                             ("genesis", self.report["start"]["blockHash"]),
                             ("pins", self.report["pins"] | {"next-total": "0" * 64}),
                             ("journal", "private")):
            with self.subTest(field=field):
                self.report = json.loads(GOOD) | {field: value}
                self.refuse("scope")

    def test_refusals(self):
        original = copy.deepcopy(self.report)
        for name in original["refusals"]:
            with self.subTest(name=name):
                self.report = copy.deepcopy(original)
                self.report["refusals"][name] = "BindingMismatch"
                self.refuse("refusals")
                del self.report["refusals"][name]
                self.refuse("refusals")

    def test_interruption(self):
        original = copy.deepcopy(self.report)
        for field, value in (("childExitCode", 0), ("childExitCode", 42.0),
                             ("phaseAfterLostAcknowledgement", "Committed"),
                             ("firstHostResumedFrom", "journal"), ("refusals", {})):
            with self.subTest(field=field, value=value):
                self.report = copy.deepcopy(original)
                self.report["interruption"][field] = value
                self.refuse("interruption")

    def test_receipt_order_and_count(self):
        rows = self.report["receipts"]
        self.report["receipts"] = rows[:4] + rows[5:]
        self.refuse("receipt count")
        self.report["receipts"] = rows[:4] + [rows[5], rows[4]] + rows[6:]
        self.refuse("^staged upgrade: inclusion order$")

    def test_state_bytes(self):
        row = self.report["receipts"][4]
        row["contractStateHex"] = ("00" if row["contractStateHex"][:2] != "00" else "01") + row["contractStateHex"][2:]
        self.refuse("invalid ScalarWitness finality evidence: state digest$")

    def test_extrinsics(self):
        original = copy.deepcopy(self.report)
        for name in REPLAY["EXTRINSICS"]:
            with self.subTest(name=name):
                self.report = copy.deepcopy(original)
                self.report["extrinsics"][name] += "00"
                self.refuse(name + " extrinsic")

    def refuse_competition(self, message, change):
        self.report = json.loads(GOOD)
        change(self.report["competition"])
        self.refuse(message)

    def test_competing_outcomes(self):
        for name, facts in REPLAY["RACES"].items():
            for field in facts:
                with self.subTest(name=name, field=field):
                    self.refuse_competition(name + " race", lambda races: races[name].update({field: "Accepted"}))
                    self.refuse_competition(name + " race", lambda races: races[name].pop(field))
        self.refuse_competition("migration race", lambda races: races["migration"].update(ownerTransactionId="0"))
        self.refuse_competition("competition", lambda races: races.update(journal="private"))

    def test_competing_transactions(self):
        for name, role in REPLAY["LANDINGS"]:
            for field, value in (("events", ["TxApplied"]), ("blockHash", "0"), ("extrinsicIndex", True),
                                 ("height", 40), ("journal", "private")):
                with self.subTest(name=name, role=role, field=field):
                    self.refuse_competition(f"{name} {role}", lambda races: races[name][role].update({field: value}))

    def test_competing_order(self):
        def swap(races):
            race = races["upgrade"]
            race["stranger"], race["owner"] = (race["owner"] | {"events": race["stranger"]["events"]},
                                               race["stranger"] | {"events": race["owner"]["events"]})
        self.refuse_competition("upgrade owner order", swap)
        # The owner's call landed only inside the stranger's transaction, so the two IDs differ.
        self.refuse_competition("increase merged order", lambda races: races["increase"].update(
            ownerTransactionId=races["increase"]["merged"]["transactionId"]))
        self.refuse_competition("increase merged order", lambda races: races["increase"]["merged"].update(
            height=races["upgrade"]["owner"]["height"]))

    def test_competing_retirement(self):
        main = self.report["receipts"][7]
        self.refuse_competition("^staged upgrade: inclusion order$", lambda races: races.update(retirement=main))
        self.refuse_competition("competing retirement", lambda races: races["retirement"].update(
            contractAddress=main["contractAddress"]))
        self.refuse_competition("competing retirement", lambda races: races["retirement"].update(
            transactionId=races["migration"]["ownerTransactionId"]))

    def test_competing_extrinsics(self):
        for name in REPLAY["COMPETING_EXTRINSICS"]:
            with self.subTest(name=name):
                self.refuse_competition(name + " extrinsic",
                                        lambda races: races["extrinsics"].update({name: races["extrinsics"][name] + "00"}))

    def test_migration_must_change_the_state(self):
        rows = self.report["receipts"]
        for field in ("contractStateHex", "contractStateBytes", "contractStateSha256"):
            rows[4][field] = rows[3][field]
        self.refuse("contract states")
        # The following total call would then also see the old cells.
        for field in ("contractStateHex", "contractStateBytes", "contractStateSha256"):
            rows[5][field] = rows[3][field]
        self.refuse("contract states")


if __name__ == "__main__":
    unittest.main()
