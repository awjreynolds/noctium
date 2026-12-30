"""Check that the composition checker rejects altered inventories."""

import copy
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check-compositions.py"
spec = importlib.util.spec_from_file_location("check_compositions", SCRIPT)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

CLAIMS = [
    {
        "id": "store",
        "direction": "reverse",
        "scope": "entrypoint",
        "theorems": [{"name": "Noctium.store_sound", "premises": ["admitted : Scalar value"]}],
        "openPremises": [],
    },
    {
        "id": "store-witness",
        "direction": "forward",
        "scope": "entrypoint",
        "theorems": [{"name": "Noctium.store_witness", "premises": []}],
        "openPremises": ["producerProfile"],
    },
]
OWNERS = {"no casts": {"kind": "gap", "issue": 97, "reason": ""}}
OPEN_PROOFS = [
    {"id": "writes", "rows": ["effect.w*"], "reason": "No theorem covers this.", "issue": 97}
]


def probe(ty, diagnostic=None, claims=(), context="stored"):
    return {
        "surface": "effect",
        "op": "write",
        "context": context,
        "combination": f"ty={ty}, state=cell {ty}",
        "diagnostic": diagnostic,
        "claims": list(claims),
        "shippedUnchanged": True,
    }


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.rows = [
            probe("Native", claims=["store", "store-witness"]),
            probe("Bool", claims=["store"]),
            probe("Bool", claims=["store"], context="guarded"),
            probe("Bytes32"),
            probe("JubjubPoint", "no casts"),
        ]
        self.document = copy.deepcopy(checker.build(CLAIMS, self.rows, OWNERS, OPEN_PROOFS))

    def problems(self):
        return "\n".join(checker.check(self.document, CLAIMS, self.rows))

    def outcome(self, **fields):
        return next(
            outcome
            for outcome in self.document["rows"][0]["outcomes"]
            if all(outcome.get(name) == value for name, value in fields.items())
        )

    def test_generated_inventory_passes_and_expands_to_its_rows(self):
        self.assertEqual(self.problems(), "")

        def order(row):
            return json.dumps(row, sort_keys=True)

        self.assertEqual(
            sorted(checker.expand(self.document), key=order), sorted(self.rows, key=order)
        )

    def test_two_varying_types_expand_to_their_own_rows(self):
        pairs = [("Bool", "Bytes32"), ("Bytes32", "Bool"), ("Bool", "Bool"), ("Native", "Native")]
        rows = [{**probe("Native"), "combination": f"source={a}, target={b}"} for a, b in pairs]
        document = checker.build(CLAIMS, rows, {}, OPEN_PROOFS)
        self.assertEqual(checker.check(document, CLAIMS, rows), [])
        self.assertEqual(
            {row["combination"] for row in checker.expand(document)},
            {row["combination"] for row in rows},
        )

    def test_proof_status_by_direction(self):
        outcome = self.outcome(claims=["store", "store-witness"])
        self.assertEqual(outcome["proof"], {"reverse": "proved", "forward": "conditional"})
        self.assertEqual(
            self.outcome(claims=[])["proof"], {"reverse": "unproved", "forward": "unproved"}
        )
        self.assertEqual(
            self.document["summary"]["effect"],
            {"admitted": 4, "provedReverseOnly": 3, "refused": 1, "unproved": 1},
        )

    def test_new_admitted_combination_needs_a_row(self):
        self.rows.append(probe("OpaqueString"))
        self.assertIn("missing row: effect | write | stored", self.problems())

    def test_removed_combination(self):
        self.rows.pop(0)
        self.assertIn("row is no longer derived", self.problems())

    def test_duplicate_row(self):
        self.outcome(claims=[])["combinations"]["ty={T}, state=cell {T}"].append("Bytes32")
        self.assertIn("duplicate recorded row", self.problems())

    def test_conflicting_derived_rows(self):
        self.rows.append(probe("Bytes32", "no casts"))
        self.assertIn("duplicate derived row", self.problems())

    def test_stale_diagnostic(self):
        self.rows[-1] = probe("JubjubPoint", "curve casts are unavailable")
        self.assertIn("'no casts' is now 'curve casts are unavailable'", self.problems())

    def test_refusal_that_became_admitted(self):
        self.rows[-1] = probe("JubjubPoint")
        self.assertIn("'no casts' is now None", self.problems())

    def test_unproved_row_cannot_claim_a_theorem(self):
        self.outcome(claims=[])["claims"] = ["store"]
        self.assertIn("stale proof scope", self.problems())

    def test_unknown_claim_and_declaration(self):
        self.outcome(claims=[])["claims"] = ["invented"]
        self.document["claims"][0]["theorems"][0]["name"] = "Noctium.invented"
        problems = self.problems()
        self.assertIn("unknown claim: invented", problems)
        self.assertIn("unknown declaration: Noctium.invented", problems)

    def test_changed_premise(self):
        self.document["claims"][0]["theorems"][0]["premises"] = []
        self.assertIn("theorem premises differ", self.problems())

    def test_diagnostic_needs_an_owner_or_a_reason(self):
        item = self.document["diagnostics"][0]
        item["issue"] = None
        self.assertIn("needs an owning issue or a reason", self.problems())
        item["reason"] = "No open issue covers this."
        self.assertEqual(self.problems(), "")
        item["kind"] = "unknown"
        self.assertIn("diagnostic has no kind", self.problems())

    def test_unproved_operation_needs_one_owner(self):
        self.document["openProofs"] = []
        self.assertIn("unproved operation needs one owner: effect.write: []", self.problems())
        self.document["openProofs"] = [*OPEN_PROOFS, {**OPEN_PROOFS[0], "id": "again"}]
        self.assertIn("needs one owner: effect.write: ['writes', 'again']", self.problems())

    def test_open_proof_family_is_complete_and_current(self):
        family = copy.deepcopy(OPEN_PROOFS[0])
        for change, problem in [
            ({"rows": ["effect.write", "effect.read"]}, "stale proof family: writes: effect.read"),
            ({"issue": None}, "needs an issue and a reason: writes"),
            ({"reason": ""}, "needs an issue and a reason: writes"),
        ]:
            self.document["openProofs"] = [{**family, **change}]
            self.assertIn(problem, self.problems())
        self.document["openProofs"] = [family, {**family, "rows": []}]
        self.assertIn("duplicate proof family: writes", self.problems())

    def test_proved_operation_needs_no_owner(self):
        both = [{**claim, "openPremises": []} for claim in CLAIMS]
        rows = [probe("Native", claims=["store", "store-witness"])]
        self.assertEqual(checker.check(checker.build(both, rows, {}), both, rows), [])
        owned = checker.build(both, rows, {}, OPEN_PROOFS)
        self.assertIn("stale proof family: writes: effect.w*", checker.check(owned, both, rows))

    def test_trigger_must_report_its_diagnostic(self):
        trigger = self.document["diagnostics"][0]["trigger"]
        trigger["combination"] = "ty=Native, state=cell Native"
        self.assertIn("trigger does not report the diagnostic", self.problems())

    def test_edited_proof_label(self):
        self.outcome(claims=[])["proof"]["reverse"] = "proved"
        self.assertIn("not in generated form", self.problems())

    def test_emit_keeps_owners_and_reports_a_new_diagnostic(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            script = root / "scripts" / SCRIPT.name
            script.parent.mkdir()
            script.write_text(SCRIPT.read_text())
            inventory = root / checker.INVENTORY.relative_to(ROOT)
            inventory.parent.mkdir(parents=True)
            inventory.write_text(checker.render(self.document))
            page = inventory.parent / checker.PAGE.name
            page.write_text("3 admitted rows are about a container of coins")
            derived = root / "derived.jsonl"
            self.rows.append(probe("OpaqueString", "no strings"))
            derived.write_text(
                "\n".join(json.dumps(line) for line in [{"claims": CLAIMS}, *self.rows])
            )
            result = subprocess.run(
                [sys.executable, str(script), "--emit", "--derived", str(derived)],
                capture_output=True,
                text=True,
                check=False,
            )
            emitted = json.loads(inventory.read_text())
        self.assertEqual(result.returncode, 1)
        self.assertIn("diagnostic has no kind: no strings", result.stderr)
        self.assertNotIn("no casts", result.stderr)
        self.assertIn("must say '0 admitted rows are about a container of coins'", result.stderr)
        self.assertEqual(emitted["diagnostics"][0]["issue"], 97)

    def effect_calls(self, *rows):
        claim = {
            "id": "effect-call",
            "direction": "both",
            "scope": "default entrypoint artifact",
            "theorems": [{"name": "Noctium.EffectCall.iff_source", "premises": []}],
            "openPremises": [],
        }
        return [claim], [{**row, "claims": ["effect-call"]} for row in rows]

    def test_state_effect_citations_are_kept_and_checked(self):
        covered = self.effect_calls(probe("Bytes32"), probe("Bool"))
        claims, rows = checker.add_effect_calls(CLAIMS, self.rows, covered)
        document = checker.build(claims, rows, OWNERS, OPEN_PROOFS)
        self.assertEqual(document["summary"]["effect"]["provedBoth"], 2)
        kept = checker.add_effect_calls(CLAIMS, self.rows, checker.recorded_effect_calls(document))
        self.assertEqual(checker.check(document, *kept), [])
        fewer = checker.add_effect_calls(CLAIMS, self.rows, self.effect_calls(probe("Bool")))
        self.assertIn("stale proof scope", "\n".join(checker.check(document, *fewer)))

    def test_state_effect_citation_needs_an_admitted_row(self):
        for row in (probe("JubjubPoint"), probe("OpaqueString")):
            with self.assertRaisesRegex(ValueError, "covered row is not admitted"):
                checker.add_effect_calls(CLAIMS, self.rows, self.effect_calls(row))

    def coin_rows(self):
        list_row = "path=[], coin, state=tree list coin"
        rows = [
            (list_row, "effect-call"),
            ("path=[Bool], coin, state=tree recordSet coin under [Bool]", "effect-call"),
            ("path=[], coin, state=tree recordMapKey coin valueTy=Bool", "effect-call"),
            (list_row, "store"),
            ("path=[], state=tree list Bool", "effect-call"),
        ]
        rows = [{**probe("Bool", claims=[c]), "combination": name} for name, c in rows]
        refused = {**probe("Bool", "no casts"), "combination": list_row}
        declared = {**rows[0], "surface": "state"}
        event = {**rows[0], "op": "emitEvent", "combination": "shieldedSpend"}
        return [*rows, refused, declared, event]

    def test_the_page_states_the_counted_coin_rows(self):
        rows = self.coin_rows()
        sentences = checker.coin_sentences(rows)
        self.assertEqual([text.split()[0] for text in sentences], ["4", "2", "1", "1"])
        self.assertEqual(checker.check_page(". ".join(sentences), rows), [])

    def test_a_wrong_missing_or_second_coin_number_on_the_page_is_refused(self):
        rows = self.coin_rows()
        sentences = checker.coin_sentences(rows)
        for place, text in enumerate(sentences):
            wrong = f"9{text[1:]}"
            for put in ([wrong], [], [text, wrong]):
                page = ". ".join([*sentences[:place], *put, *sentences[place + 1 :]])
                with self.subTest(page=page):
                    problems = checker.check_page(page, rows)
                    self.assertEqual(len(problems), 1)
                    self.assertIn(f"must say {text!r}", problems[0])

    def test_a_lost_coin_row_without_a_proof_is_noticed(self):
        rows = self.coin_rows()
        page = ". ".join(checker.coin_sentences(rows))
        rows = [row for row in rows if row["claims"] != ["store"]]
        self.assertEqual(
            checker.check_page(page, rows),
            ["compositions.md must say '3 admitted rows are about a container of coins', "
             "found ['4 admitted rows are about a container of coins']"],
        )

    def test_committed_inventory_is_consistent(self):
        text = checker.INVENTORY.read_text()
        document = json.loads(text)
        problems, _ = checker.check_document(document)
        self.assertEqual(problems, [])
        rows = list(checker.expand(document))
        self.assertEqual(
            checker.summarize({c["id"]: c for c in document["claims"]}, rows), document["summary"]
        )
        self.assertEqual(checker.render(document), text)



class EffectCallRows(unittest.TestCase):
    """Run the replay script with stand-ins for Lean and for the composition check."""

    REPLAY = "scripts/proofs/replay-effect-calls.sh"

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.kept = self.root / "kept.jsonl"
        [profile] = (ROOT / "profiles").glob("*-target.json")
        for source in (ROOT / self.REPLAY, profile):
            copied = self.root / source.relative_to(ROOT)
            copied.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(source, copied)
        self.write("scripts/noctium-dev-env.sh", 'PATH="$PWD/bin:$PATH"\n')
        self.write("scripts/proofs/mint-source-closure.sh", (
            "isolated_lean() {\n"
            "  echo \"$* | $(ls \"${EFFECT_CALL_ARTIFACTS:-/dev/null}\")\" >> lean-calls\n"
            "  if [[ -n ${EFFECT_CALL_ROWS:-} ]]; then echo row > \"$EFFECT_CALL_ROWS\"; fi\n}\n"))
        self.write("tests/CompositionInventory.lean", "import Noctium.IR\n")
        self.write("scripts/check-compositions.py", (
            "import pathlib, sys\n"
            "print('checked', pathlib.Path(sys.argv[2]).read_text())\n"
            "sys.exit('1 problems')\n"))
        self.write("bin/lake", (
            "#!/usr/bin/env bash\n"
            "while [[ $# -gt 0 ]]; do\n"
            "  if [[ $1 == --output ]]; then mkdir -p \"$2\"; touch \"$2/a.zkir\"; fi\n  shift\ndone\n"))

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        path.chmod(0o755)

    def replay(self, *arguments):
        return subprocess.run(["bash", str(self.root / self.REPLAY), *arguments],
                              capture_output=True, text=True, check=False)

    def test_the_rows_stay_when_the_check_finds_old_rows(self):
        result = self.replay(str(self.kept))
        self.assertIn("checked row", result.stdout, result.stderr)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(self.kept.read_text(), "row\n")
        self.assertEqual(list((self.root / "build/experiments").iterdir()), [])

    def test_without_a_file_the_rows_go(self):
        result = self.replay()
        self.assertIn("checked row", result.stdout, result.stderr)
        self.assertFalse(self.kept.exists())

    def test_only_the_kernel_option_runs_the_kernel_proof(self):
        proof = "scripts/proofs/OwnedKernel.lean"
        for options, runs in (((), 0), (("--kernel",), 1)):
            with self.subTest(options=options):
                (self.root / "lean-calls").unlink(missing_ok=True)
                result = self.replay(*options)
                self.assertIn("checked row", result.stdout, result.stderr)
                calls = (self.root / "lean-calls").read_text().splitlines()
                self.assertEqual([call for call in calls if proof in call],
                                 [f"-D warningAsError=true {proof} | a.zkir"] * runs)
                self.assertEqual("NOT RUN: the kernel evaluation" in result.stderr, runs == 0)

    def test_the_kernel_option_keeps_the_rows(self):
        self.replay("--kernel", str(self.kept))
        self.assertEqual(self.kept.read_text(), "row\n")

    def test_a_file_that_exists_or_a_relative_path_is_refused(self):
        self.kept.write_text("old")
        for name in (str(self.kept), "rows.jsonl", str(self.root / "absent/rows.jsonl")):
            result = self.replay(name)
            self.assertEqual((result.returncode, result.stdout), (2, ""))
            self.assertIn("usage:", result.stderr)
        self.assertEqual(self.kept.read_text(), "old")


class ScratchFolders(unittest.TestCase):
    """A proof script deletes its own scratch folder, and no other, when a step fails."""

    REPLAYS = ("check-reuse-theorems", "replay-effect-calls", "replay-helper-lowering",
               "replay-reuse-evaluator", "replay-shipped-operations")
    FAILING_LAKE = "#!/usr/bin/env bash\nls build/experiments >made\nexit 7\n"

    def failed_replay(self, name, root):
        for folder in ("bin", "scripts/proofs", "build/experiments/other"):
            (root / folder).mkdir(parents=True)
        for folder in ("Noctium", "examples", "profiles", "tests"):
            (root / folder).symlink_to(ROOT / folder)
        (root / "scripts/noctium-dev-env.sh").write_text('PATH="$PWD/bin:$PATH"\n')
        lake = root / "bin/lake"
        lake.write_text(self.FAILING_LAKE)
        lake.chmod(0o755)
        script = root / f"scripts/proofs/{name}.sh"
        shutil.copy(ROOT / f"scripts/proofs/{name}.sh", script)
        return subprocess.run(["bash", str(script)], capture_output=True, text=True, check=False)

    def test_only_the_own_folder_goes(self):
        for name in self.REPLAYS:
            with self.subTest(name), tempfile.TemporaryDirectory() as folder:
                root = Path(folder).resolve()
                result = self.failed_replay(name, root)
                self.assertEqual(result.returncode, 7, result.stderr)
                self.assertEqual(len((root / "made").read_text().split()), 2)
                left = [path.name for path in (root / "build/experiments").iterdir()]
                self.assertEqual(left, ["other"])


if __name__ == "__main__":
    unittest.main()
