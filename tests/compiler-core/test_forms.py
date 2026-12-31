"""Run with python3 tests/compiler-core/test_forms.py."""

from collections import Counter
import contextlib
import io
import json
from pathlib import Path
import re
import runpy
import subprocess
import shutil
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
script = runpy.run_path(str(ROOT / "scripts/compare-forms.py"))
FORMS = script["grammar"](path.read_text() for path in sorted((ROOT / "Noctium").rglob("*.lean")))


class Forms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        (ROOT / "build").mkdir(exist_ok=True)

    def test_every_form_survives_grouping(self):
        def messages(records):
            for _, row in records:
                for attempt in row["records"]:
                    for phase in ("compiled", "elaborated"):
                        for message in attempt[phase] or []:
                            message[1][0] = ""
            return records

        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            work = Path(directory).relative_to(ROOT)
            script["prepare"](work)
            for frontend in ("core", "authored"):
                lines = []
                for name, parts in FORMS.items():
                    choices = script["case_lines"](parts, frontend)
                    line = next(line for line in choices if " read_as " not in line)
                    lines.append(line.replace(f" {line.split()[1]} ", f" case{len(lines)} ", 1))
                for start in range(0, len(lines), 40):
                    batch = lines[start:start + 40]
                    def run(grouped):
                        path = work / "groups.lean"
                        body = []
                        for line in batch:
                            prefix, expr = line.split(" := ", 1)
                            body.append(f"{prefix} := ({expr})" if grouped else f"{prefix} :=  {expr} ")
                        rows = script["run_cases"](path, "\n".join(body), frontend)
                        self.assertEqual([line.split()[1] for line in batch], [k for k, _ in rows])
                        Path(f"{path}.messages").unlink()
                        shutil.rmtree(f"{path}.out", ignore_errors=True)
                        return messages(rows)
                    plain, grouped = run(False), run(True)
                    for text, before, after in zip(batch, plain, grouped, strict=True):
                        with self.subTest(text=text):
                            self.assertEqual(before, after)

    def test_grouping_at_contract_boundaries(self):
        header = "import Noctium.Frontend\nopen scoped Noctium\nopen Noctium\n"
        coins = (ROOT / "tests/Coins.lean").read_text().split("  entry deposit uses")[0]
        mint = coins + """  entry mintTo uses mintInputs where
    readSelf as own
    mintCoinTo(disclose(domain), disclose(amount), disclose(nonce), RECIPIENT) as paid
    return paid
  end
end"""
        split = coins + """  entry split uses splitInputs where
    read coins[disclose(key)] as coin
    remove coins[disclose(key)]
    readSelf as own
    sendCoin(coin, @own@, @coin_value@) as (part, change)
    insert coins[disclose(partKey)] := @part@
    discard change
  end
end"""
        forward = coins + """  entry forward uses forwardInputs arguments [offered, amount, recipient] where
    receiveCoin(@disclose(offered)@, @anyColor@) as coin
    sendCoin(coin, contractOrUser(@false@, disclose(recipient)), disclose(amount)) as (sent, change)
    if @change_isSome@ then {
      write pot := @change@
    } else {}
  end
end"""
        fab = header + """
private def schema : Types.CompositeEnv := {}
private def scalarType : Types.CompositeType := .scalar .native
noctium_circuit hashInput where
  private secret : Native
  private opening : Native
  output digest : Native := @assumeFreshOpening(transientCommitFab(schema, scalarType, opening, [secret]))@
end"""
        literal = fab.split("  output digest")[0] + """
  output digest : Bytes32 := disclose(persistentHashFab(schema, scalarType, [@5@]))
end"""
        counter = header + """
noctium_circuit request where
  public x : Native
  output ok : Bool := x == @1@
end
noctium_contract Adjust where
  counter hits
  cell pot : UInt 8
  entry adjust uses request where
    increment hits by @5@
    write pot := @5@
  end
end"""
        typed = (ROOT / "tests/TypedPublicAddress.lean").read_text().split("  entry sendToContractRaw")[0] + "end"
        sibling = (ROOT / "tests/OrderedSiblingCalls.lean").read_text().split("    return firstObserved")[0] + "  end\nend"
        cases = [
            (mint.replace("RECIPIENT", "@own@"), "own address"),
            (mint.replace("RECIPIENT", "contractOrUser(@true@, @own@)"), "own address"),
            (split, None),
            (split.replace("    insert coins[disclose(partKey)] := @part@", ""), "not used on every path"),
            (forward, None),
            (forward.replace("    if @change_isSome@ then {\n      write pot := @change@\n    } else {}", "    when @change_isSome@ write pot := @change@"), None),
            (fab, None), (literal, "a literal here needs its leaf type"),
            (counter, None), (counter.replace("by @5@", "by @70000@"), None),
            (counter.replace("x == @1@", "cast(UInt 8, @300@) == uint(1)"), "unsigned constant exceeds its type"),
            (typed.replace("publicAddressContract(contractRecipient)", "@publicAddressContract(contractRecipient)@"), None),
            (sibling.replace("target, disclose(callCommitment(", "target, @disclose(callCommitment(")
             .replace("Expected])))", "Expected]))@)"), None),
        ]
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            path = Path(directory) / "Groups.lean"
            def compile_case(source, output):
                path.write_text(source + "\n")
                result = subprocess.run([ROOT / ".lake/build/bin/noctium", "compile", path, "--output", output],
                                        capture_output=True, text=True)
                message = re.sub(r":\d+:\d+:", ":", result.stdout + result.stderr)
                return result.returncode, message, script["inventory"](output)
            for i, (source, reason) in enumerate(cases):
                with self.subTest(i=i):
                    self.assertIn("@", source)
                    plain, grouped = [compile_case(re.sub("@([^@]+)@", replacement, source), path.parent / f"{i}-{n}")
                                      for n, replacement in enumerate((r" \1 ", r"(\1)"))]
                    self.assertEqual(plain[0], int(reason is not None), plain[1])
                    if reason:
                        self.assertIn(reason, plain[1])
                        self.assertEqual(plain[1], grouped[1])
                    else:
                        self.assertTrue(plain[2])
                    self.assertEqual(plain[0], grouped[0], grouped[1])
                    self.assertEqual(plain[2], grouped[2])

    def test_grammar(self):
        source = (
            'scoped syntax "one(" nlexpr ")" : nlexpr\n'
            'scoped syntax:50 (name := two) nlexpr:51 "=="\n  nlexpr:51 : nlexpr\n'
            'scoped syntax "three(" "[" nlexpr,* "]" ")" : nlexpr\n'
            'scoped syntax "other" nlexpr : nlcstmt\n'
        )
        self.assertEqual(
            list(script["grammar"]([source])),
            ["<nlexpr> == <nlexpr>", "one( <nlexpr> )", "three( [ <nlexpr*> ] )"],
        )

    def test_repeated_form(self):
        source = 'scoped syntax "one(" nlexpr ")" : nlexpr\n'
        with self.assertRaisesRegex(SystemExit, "two forms read as one"):
            script["grammar"]([source, source])

    def test_every_form_is_read(self):
        coverage = (ROOT / "tests/SyntaxFormCoverage.lean").read_text()
        listed = coverage.split("def expressionForms", 1)[1].split("def effectForms", 1)[0]
        self.assertEqual(len(re.findall(r'"[^"]+"', listed)), len(FORMS))

    def test_every_hole_changes(self):
        for name, parts in FORMS.items():
            for frontend in script["FRONTENDS"]:
                cases = script["assignments"](parts, frontend)
                for index in range(sum(hole is not None for hole, _ in parts)):
                    with self.subTest(name=name, frontend=frontend, index=index):
                        self.assertGreater(len({case[index] for case in cases}), 1)

    def test_right_operands_change_one_at_a_time(self):
        name = "secp256k1EcdsaVerify( <nlexpr> , <nlexpr> , <nlexpr> , <nlexpr> )"
        cases = script["assignments"](FORMS[name], "core")
        right = ("digest", "ks", "kt", "kp")
        self.assertIn(right, cases)
        for index in range(4):
            self.assertIn((*right[:index], "small", *right[index + 1:]), cases)

    def test_a_refused_form_gets_every_case(self):
        words = next(name for name in FORMS if name.startswith("if "))
        call = next(name for name in FORMS if name.startswith("ite("))
        counts = [len(script["case_lines"](FORMS[name], "core")) for name in (words, call)]
        self.assertEqual(counts[0], counts[1])
        self.assertTrue(any("then small - small else" in line
                            for line in script["case_lines"](FORMS[words], "core")))

    def rows(self):
        for name, parts in FORMS.items():
            for frontend in script["FRONTENDS"]:
                for line in script["case_lines"](parts, frontend):
                    yield name, re.sub(r" case\d+ ", " ", line)

    def test_no_two_rows_are_the_same_case(self):
        rows = [" ".join(line.split()) for _, line in self.rows()]
        repeated = [row for row, count in Counter(rows).items() if count > 1]
        self.assertEqual(repeated, [])

    def test_lean_reads_each_row_as_the_form_in_its_label(self):
        values = sorted({(name, line.split(" := ", 1)[1]) for name, line in self.rows()
                         if " read_as " not in line})
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            rows, kinds = Path(directory) / "rows", Path(directory) / "kinds"
            rows.write_text("\n".join(value for _, value in values))
            source = (ROOT / "tests/compiler-core/FormKinds.lean.in").read_text()
            path = Path(directory) / "FormKinds.lean"
            path.write_text(source.replace("ROWS", str(rows)).replace("KINDS", str(kinds)))
            result = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            found = kinds.read_text().splitlines()
        self.assertEqual(len(found), len(values))
        read = {}
        for (name, _), kind in zip(values, found):
            read.setdefault(name, set()).add(kind)
        self.assertEqual({name: kinds for name, kinds in read.items() if len(kinds) != 1}, {})
        self.assertEqual(len({kind for kinds in read.values() for kind in kinds}), len(FORMS))

    def test_the_chosen_reading_reaches_lean(self):
        cases = ("authored_form name () := none(FormCases.Score) read_as ident\n"
                 "authored_form type () := none(FormCases.Score) read_as nltype\n")
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            work = Path(directory).relative_to(ROOT)
            name, kind = script["planted_records"](work, cases)
        self.assertIn("unsupported readable witness expression", json.dumps(name["records"]))
        self.assertTrue(kind["files"])

    def test_a_nominal_operand_keeps_the_inferred_output_type(self):
        value = "serialize( score , 4 )"
        self.assertIn(f"core_form (score : FormCases.Score) := {value}", [line for _, line in self.rows()])
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            record, = script["planted_records"](
                Path(directory).relative_to(ROOT),
                f"core_form serialized (score : FormCases.Score) := {value}\n")
        self.assertIn("1/serialized.zkir", record["files"])

    def test_each_try_keeps_its_own_files(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            record, = script["planted_records"](
                Path(directory).relative_to(ROOT),
                "core_form both (score : FormCases.Score) := cast(UInt 8, score)\n")
        tries = {name.split("/")[0] for name in record["files"]}
        self.assertEqual(tries, {"0", "5"})

    def test_lists_reach_each_limit_and_one_more(self):
        name = next(name for name in FORMS if name.startswith("transientHashNativeVector"))
        lengths = {case[0].count("number") for case in script["assignments"](FORMS[name], "core")}
        self.assertLessEqual({32, 33, 1024, 1025}, lengths)

    def test_no_signature_uses_a_name_twice(self):
        for head, bases in script["RIGHT"].items():
            if "Verify" in head:
                for base in bases:
                    self.assertEqual(len(set(base)), len(base), head)

    def test_differences(self):
        before = {"a": [1], "b": [2], "c": [3]}
        after = {"b": [2], "c": [4], "d": [5]}
        found = script["differences"](before, after)
        self.assertEqual([line.splitlines()[0] for line in found], ["missing a", "changed c", "extra d"])
        self.assertEqual(script["differences"](before, before), [])

    def test_wrongly_refused(self):
        check = script["wrongly_refused"]
        self.assertEqual(check({"core add( <nlexpr> , <nlexpr> )": [9, 1, ""]}), [])
        self.assertEqual(len(check({"core add( <nlexpr> , <nlexpr> )": [9, 0, ""]})), 1)
        self.assertEqual(len(check({"core left( Payload <ident> , <nlexpr> )": [9, 1, ""]})), 1)

    def test_files_are_compared_by_their_whole_path(self):
        def inventory(files):
            with tempfile.TemporaryDirectory() as directory:
                for name, content in files.items():
                    path = Path(directory) / name
                    path.parent.mkdir(exist_ok=True)
                    path.write_bytes(content)
                return script["inventory"](Path(directory))

        first = inventory({"case0.zkir": b"A"})
        self.assertNotEqual(first, inventory({"case0.zkir": b"B", "other.zkir": b"A"}))
        self.assertNotEqual(first, inventory({"other.zkir": b"A"}))
        self.assertNotEqual(first, inventory({"part/case0.zkir": b"A"}))
        self.assertEqual(first, inventory({"case0.zkir": b"A"}))

    def test_an_operand_that_is_never_accepted_is_reported(self):
        accepted, refused = {"files": {"a": "1"}}, {"files": {}}
        names = [*script["TYPES"], *script["TWINS"], *script["ONLY"]["core"]]
        cases = {f"core_form {name}": accepted for name in names}
        check = script["unusable_operands"]
        self.assertEqual(check({"core <ident>": cases}), [])
        found = check({"core <ident>": {**cases, "core_form score": refused}})
        self.assertEqual(found, ["core score: no case with this operand can be accepted"])

    def outcome(self, found, expected, *options, full=None):
        with tempfile.TemporaryDirectory() as directory:
            pins, record = Path(directory) / "pins.json", Path(directory) / "full.json"
            pins.write_text(json.dumps(script["summary"](expected)))
            record.write_text(json.dumps(expected if full is None else full))
            results = []
            for against in ([], ["--against", str(record)]):
                patched = {"run_all": lambda jobs, only: found, "BASELINE": pins}
                arguments = ["compare-forms.py", *options, *against]
                with mock.patch.dict(script["main"].__globals__, patched), \
                        mock.patch("sys.argv", arguments), \
                        contextlib.redirect_stdout(io.StringIO()):
                    try:
                        script["main"]()
                        results.append("")
                    except SystemExit as error:
                        results.append(str(error))
        return results

    def test_a_selected_form_that_is_gone_is_reported(self):
        accepted = {"case": {"files": {"case.zkir": "1"}, "records": []}}
        expected = {"core add(": accepted, "authored add(": accepted, "core mul(": accepted}
        kept = {"core add(": accepted, "authored add(": accepted}
        self.assertEqual(self.outcome(kept, expected, "--only", "^add"), ["", ""])
        for result in self.outcome({"core add(": accepted}, expected, "--only", "^add"):
            self.assertIn("missing authored add(", result)
        for result in self.outcome({}, expected, "--only", "^add"):
            self.assertIn("missing core add(", result)
        for result in self.outcome({}, {}, "--only", "^absent"):
            self.assertIn("no form", result)

    def test_an_empty_selection_writes_nothing(self):
        accepted = {"core add(": {"case": {"files": {"case.zkir": "1"}, "records": []}}}
        for mode in ("--record", "--update"):
            for found in ({}, accepted):
                with self.subTest(mode=mode, found=bool(found)), \
                        tempfile.TemporaryDirectory() as directory:
                    target = Path(directory) / "kept.json"
                    target.write_text("kept")
                    arguments = ["compare-forms.py", mode, *([str(target)] * (mode == "--record"))]
                    patched = {"run_all": lambda jobs, only: found, "BASELINE": target}
                    refused = contextlib.nullcontext() if found else \
                        self.assertRaisesRegex(SystemExit, "no form matches")
                    with mock.patch.dict(script["main"].__globals__, patched), \
                            mock.patch("sys.argv", arguments), refused:
                        script["main"]()
                    self.assertEqual(target.read_text() == "kept", not found)

    def test_an_empty_record_is_no_agreement(self):
        accepted = {"core add(": {"case": {"files": {"case.zkir": "1"}, "records": []}}}
        pinned, against = self.outcome(accepted, accepted, full={})
        self.assertEqual(pinned, "")
        self.assertIn("extra core add(", against)

    def test_every_message_counts(self):
        lines = (ROOT / "tests/compiler-core/FormMessages.lean.in").read_text()
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            work = Path(directory).relative_to(ROOT)
            records = script["planted_records"](work, lines)
        plain, warned, moved, informed = records
        self.assertEqual(len({json.dumps(record["records"]) for record in records}), 4)
        self.assertIn("planted", json.dumps(warned["records"]))
        self.assertIn("warning", json.dumps(warned["records"]))
        self.assertIn("information", json.dumps(informed["records"]))
        for record in (plain, warned, moved, informed):
            self.assertIn("emitted 1 circuit relation(s)", json.dumps(record["records"]))
            self.assertTrue(record["files"])

    def test_a_constructor_local_shows_what_may_fail(self):
        cases = ("core_form total () := boolAnd(true, false)\n"
                 "core_form lossy (small : UInt 8) := small - small\n")
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            total, partial = script["planted_records"](Path(directory).relative_to(ROOT), cases)
        self.assertEqual(total["records"][-1]["elaborated"], [])
        self.assertIn("a constructor local requires a total expression",
                      json.dumps(partial["records"][-1]["elaborated"]))


if __name__ == "__main__":
    unittest.main()
