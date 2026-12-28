#!/usr/bin/env python3
"""Check that a Rust, Python or Lean test that accepts any error is counted."""

import contextlib
import io
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-bare-refusals.py"))
bare_refusals = CHECK["bare_refusals"]


class BareRefusals(unittest.TestCase):
    def test_an_assertion_that_accepts_any_error_is_counted(self):
        for source in ("assert!(call(1).is_err());", "assert!(\n    call\n        .is_err( )\n);",
                       'assert!(call().is_err(), "reason");', "assert!(matches!(call(), Err(_)));",
                       "assert!(matches!(call(), Err( .. )));", "assert!(!call().is_ok());",
                       "#[should_panic]\nfn a() {}"):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 1)

    def test_a_match_arm_that_ignores_the_error_is_counted(self):
        for source in ("match call() { Err(_) => {} Ok(_) => panic!(\"accepted\") }",
                       "match call() { Ok(_) => panic!(\"accepted\"), Err(_error) => (), }",
                       'match call() {\n  Ok(run) => assert_eq!(run.status, "failed"),\n'
                       "  Err( .. ) => { }\n}"):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 1)
        self.assertEqual(bare_refusals(
            "match call() { Err(Error::Receipt) => {} other => panic!(\"{other:?}\") }"), 0)

    def test_a_panic_after_an_accepted_result_is_counted(self):
        for source in ('if call().is_ok() { panic!("accepted"); }',
                       'if call(|x| { x })\n    .is_ok( )\n{\n    anyhow::bail!("accepted")\n}'):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 1)
        for source in ('if !call().is_ok() { panic!("refused"); }',
                       'if call().is_ok() { return; }',
                       'let error = call().unwrap_err();\n'
                       'if error != Error::Receipt { panic!("{error}"); }'):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 0)

    def test_a_comparison_of_is_ok_with_false_is_counted(self):
        for source in ("assert_eq!(call().is_ok(), false);",
                       'assert_eq!(\n    call(1, 2)\n        .is_ok(),\n    false,\n    "x"\n);',
                       "assert_eq!(call().is_ok() /* result */, false);",
                       "assert_eq!(false, call().is_ok());"):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 1)
        for source in ("assert_eq!(call().is_ok(), true);", "assert_eq!(ready, false);",
                       "assert_eq!(true /* accepted */, call().is_ok());",
                       "assert_eq!(call().unwrap_err(), Error::Receipt);"):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 0)

    def test_conditional_success_needs_a_reason_on_the_refused_branch(self):
        for source in ("assert_eq!(call(1, 2).is_ok(), valid);",
                       'assert_eq!(phase == before, check(a, b).is_ok(), "case");',
                       "assert_eq!(\n    check().is_ok(),\n    after == Some((phase, n))\n);"):
            with self.subTest(source=source):
                self.assertEqual(CHECK["rust_bare_refusals"]("/*a\nb*/\n" + source), [3])
        for source in ("assert_eq!(true, call(1, 2).is_ok());",
                       'assert_eq!(left, right, "{}", call().is_ok());'):
            self.assertEqual(bare_refusals(source), 0)

    def test_storing_success_before_demanding_failure_still_needs_a_reason(self):
        for source in (
            "let accepted = run().is_ok(); assert!(!accepted);",
            'let valid = call(a, b)\n.is_ok(); record(valid); assert!(!valid, "case");',
        ):
            self.assertEqual(CHECK["rust_bare_refusals"](source), [1])
        for source in (
            "let valid = run().is_ok(); assert!(valid);",
            "let valid = run().is_ok(); assert!(!other);",
            "let valid = run().is_ok(); let valid = false; assert!(!valid);",
            "fn a() { let valid = run().is_ok(); } fn b() { assert!(!valid); }",
        ):
            self.assertEqual(bare_refusals(source), 0)

    def test_rust_record_requires_a_nonempty_reason(self):
        check = CHECK["check_rust"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "case.rs").write_text("assert!(call().is_err());")
            record = root / "record.json"
            record.write_text(json.dumps({"case.rs": {"count": 1, "reason": " "}}))
            with patch.dict(check.__globals__, ROOT=root, RECORD=record,
                            tracked=lambda pattern: ["case.rs"]):
                with self.assertRaisesRegex(SystemExit, "Each recorded Rust file needs a reason"):
                    check()

    def test_an_error_that_is_taken_and_not_used_is_counted(self):
        for source in ("call().unwrap_err();", "let _ = call().unwrap_err();",
                       'fn a() {\n    if b { c(); }\n    call(Input { at: 1 })\n'
                       "        .unwrap_err( );\n}",
                       'let a = 1; // why\ncall(a).expect_err("accepted");',
                       'let a = 1;\ncall(a).expect_err(&format!("accepted {}", a));'):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 1)
        for source in ("let error = call(Input { at: 1 }).unwrap_err();",
                       "for a in b { c(a); }\n// why\nlet error = call().unwrap_err();",
                       "error = call().unwrap_err();", "return call().unwrap_err();",
                       "let error = if a { call() } else { other() }.unwrap_err();",
                       'assert_eq!(call().expect_err("accepted").to_string(), "reason");',
                       "assert_eq!(call().unwrap_err(), Error::Receipt);"):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 0)

    def test_a_check_that_an_earlier_refusal_skips_is_counted(self):
        for source in ('if let Ok(run) = prepare(1) { refused(run.check(), "reason"); }',
                       "for a in [1] {\n  if let Ok(run) = prepare(Input { at: a }, [|x| { x }])\n"
                       '  {\n    refused_in("case", run.check(), "reason");\n  }\n}',
                       "if let Ok((a, _)) = call() { assert_eq!(a, 1); }",
                       'if let Ok(_) = call() { panic!("accepted"); }'):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 1)
        for source in ('if let Ok(run) = prepare() { refused(run.check(), "reason"); }\n'
                       'else { panic!("refused too early"); }',
                       'let run = prepare().unwrap(); refused(run.check(), "reason");',
                       "if let Ok(value) = read() { total += value; }\nassert_eq!(total, 1);",
                       'if let Err(error) = call() { panic!("{error}"); }'):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 0)

    def test_an_assertion_that_names_the_error_is_not_counted(self):
        for source in ('refused(call(), "reason");', "assert_eq!(call(), Err(Error::Receipt));",
                       "assert!(matches!(call(), Err(Error::Receipt)));", "assert!(call().is_ok());",
                       '#[should_panic(expected = "reason")]\nfn a() {}'):
            with self.subTest(source=source):
                self.assertEqual(bare_refusals(source), 0)

    def test_comments_and_strings_neither_hold_nor_hide_a_match(self):
        self.assertEqual(bare_refusals('// a.is_err()\n/* b.is_err() */ let c = "d.is_err()";'), 0)
        self.assertEqual(bare_refusals('let a = r#"is "/*" open"#; b.is_err(); c("//").is_err();'), 2)
        self.assertEqual(bare_refusals("split('\"'); a.is_err(); split('\"');"), 1)


def python(body):
    return "def test(self):\n" + "".join(f"    {line}\n" for line in body.split("\n"))


class PythonBareRefusals(unittest.TestCase):
    def lines(self, body):
        return CHECK["python_bare_refusals"](python(body))

    def test_record_checks_name_distinct_reasons(self):
        check = CHECK["python_bare_refusals"]
        helper = "def require(condition, reason): pass\n"
        first = 'require(row.valid, "validity")'
        for second in ('require(row.ready)', 'require(row.ready, "")', 'require(row.ready, "validity")'):
            with self.subTest(second=second):
                self.assertEqual(check(helper + python(first + "\n" + second)), [4])
        self.assertEqual(check(helper + python(first + '\nrequire(row.ready, reason="readiness")')), [])

    def test_a_refusal_without_a_text_is_listed(self):
        for body in ("with self.assertRaises(ValueError):\n    call()",
                     "with a, self.assertRaises((ValueError, KeyError)):\n    call()",
                     "self.assertRaises(ValueError, call)", "return self.assertRaises(ValueError)",
                     'with self.assertRaisesRegex(ValueError, "."):\n    call()',
                     'with self.assertRaisesRegex(ValueError, r"\\w+\\s\\w+"):\n    call()',
                     "self.assertNotEqual(call().returncode, 0)"):
            with self.subTest(body=body):
                self.assertEqual(self.lines(body), [2])

    def test_a_caught_exception_must_be_read(self):
        caught = "with self.assertRaises(ValueError) as caught:\n    call()\n"
        for use in ("", 'self.assertNotIn("secret", str(caught.exception))', "print(caught)",
                    "other.exception"):
            with self.subTest(use=use):
                self.assertEqual(self.lines(caught + use), [2])
        for use in ('self.assertEqual(str(caught.exception), "reason")', "error = caught.exception",
                    "return caught.exception"):
            with self.subTest(use=use):
                self.assertEqual(self.lines(caught + use), [])

    def test_a_read_of_another_exception_does_not_count(self):
        block = "with self.assertRaises(ValueError) as caught:\n    call()\n"
        use = 'self.assertEqual(str(caught.exception), "reason")\n'
        inside = "with self.assertRaises(ValueError) as caught:\n    call(caught.exception)\n"
        for body, lines in ((block + block + use, [2]), (block + use + block, [5]),
                            (block + use + block + use, []), (inside, [2]),
                            (block + "caught = other\n" + use, [2])):
            with self.subTest(body=body):
                self.assertEqual(self.lines(body), lines)

    def test_an_exit_code_needs_an_assertion_on_the_output_of_its_run(self):
        code = "self.assertNotEqual(result.returncode, 0)\n"
        good = 'self.assertIn("reason", result.stderr)\n'
        for body, line in (
            ("result = run(stderr=PIPE)\n" + code, 3),
            ("result = run()\nprint(result.stderr)\n" + code, 4),
            ("result = run()\nlog.append(result.stderr)\n" + code, 4),
            ("result = run()\nself.assertNotEqual(result.returncode, 0, result.stderr)", 3),
            ('result = run()\nself.assertEqual(result.stdout, "")\n' + code, 4),
            ('result = run()\nself.assertEqual(result.stdout, b"")\n' + code, 4),
            ("result = run()\nself.assertFalse(result.stdout)\n" + code, 4),
            ("result = run()\nself.assertEqual(count, 1, result.stderr)\n" + code, 4),
            ("result = run()\n" + code + 'self.assertNotIn("secret", result.stderr)', 3),
            ('self.assertEqual(run().stdout, "")\nself.assertNotEqual(run().returncode, 0)', 3),
            ('self.assertEqual(other.stdout, "")\nresult = run()\n' + code, 4),
            ("result = run()\n" + good + "result = run()\n" + code, 5),
            ("result = run()\n" + code + "result = run()\n" + good, 3),
        ):
            with self.subTest(body=body):
                self.assertEqual(self.lines(body), [line])
        self.assertEqual(self.lines("result = run()\n" + good + code), [])

    def test_a_named_text_is_accepted(self):
        for body in ('with self.assertRaisesRegex(ValueError, "wrong height"):\n    call()',
                     "with self.assertRaisesRegex(ValueError, text):\n    call()",
                     "result = call()\nself.assertNotEqual(result.returncode, 0)\n"
                     'self.assertIn("reason", result.stderr)',
                     "text = 'self.assertRaises(ValueError)'"):
            with self.subTest(body=body):
                self.assertEqual(self.lines(body), [])


class LeanBareRefusals(unittest.TestCase):
    def lines(self, source):
        return CHECK["lean_bare_refusals"](source)

    def test_a_refusal_without_a_text_is_listed(self):
        for source in ("#guard match f with\n  | .error _ => true\n  | .ok _ => false",
                       "match f with\n| .ok _ => false\n|Except.error  _=> _root_.Bool.true",
                       "match f with\n| .error _ => pure Bool.true", "\n#guard !(f 1).isOk",
                       "\n#guard (f 1).isOk == Bool.false", "\nexample : (f 1).isOk = false := rfl",
                       "\n#guard (f 1).toOption.isNone", "\n#guard (f 1).toOption == none",
                       "\n#guard f 1 |>.toOption |>.isNone",
                       "\n#guard_msgs (drop error) in",
                       "example : True := by\n  fail_if_success x"):
            with self.subTest(source=source):
                self.assertEqual(len(self.lines(source)), 1)
                self.assertGreater(self.lines(source)[0], 1)

    def test_an_accepted_result_that_throws_is_listed(self):
        for throw in ("throw x", "throwError x", "\n    throw x", "do throw x", "do\n    throw x"):
            for test in ("if (f 1).isOk then", "if (f rows[0]!).isOk then", "if f 1 |>.isOk then",
                         "if let .ok a := f 1 then",
                         "if let .ok a ← f 1 then\n    if a = b then"):
                with self.subTest(test=test, throw=throw):
                    self.assertEqual(self.lines(f"\n  {test} {throw}"), [2])
        self.assertEqual(self.lines("if (f 1).isOk ||\n  (f 2).isOk then\n  throw x"), [1, 2])

    def test_an_ignored_error_beside_an_accepted_result_that_throws_is_listed(self):
        for error in ("| .error _ => pure ()", "| Except.error _ => return ()", "| _ => pure ()",
                      "| _ => ()", "| _ => true", "| .error _ => return", "| _ => return",
                      "| .error _err => pure ()", "| _other => pure ()", "| .error _e' => true"):
            for ok in ("| .ok _ => throw <| x", "| .ok (a, b) =>\n  throw x",
                       "| .ok _ => do throw x", "| .ok _ => throwError x",
                       "| .ok _ => return false"):
                with self.subTest(error=error, ok=ok):
                    self.assertEqual(self.lines(f"match f with\n{error}\n{ok}"), [2])
                    self.assertEqual(self.lines(f"match f with {ok}\n\n{error}")[0],
                                     3 + ok.count("\n"))

    def test_an_error_pattern_without_a_name_is_listed(self):
        for source in ("let .error _ := f 1", "let .error _ := f 1 | throw x",
                       "let .error _ ← f 1",
                       "let .error _err := f 1 | throw x", "| .error _e => true",
                       "if let .error _ := f 1 then", "#guard f 1 matches .error _"):
            with self.subTest(source=source):
                self.assertEqual(self.lines("\n" + source), [2])

    def test_a_negation_over_more_than_one_line_is_listed(self):
        for source in ("#guard !(f 1\n  2).isOk", "#guard not (f 1\n  2).isOk",
                       "#guard !(f {a\n  := 1} |>.isOk)"):
            with self.subTest(source=source):
                self.assertEqual(self.lines(source), [2])

    def test_messages_that_are_dropped_in_any_place_are_listed(self):
        for source in ("#guard_msgs (drop info, drop error) in", "#guard_msgs (info, drop all) in"):
            with self.subTest(source=source):
                self.assertEqual(self.lines(source), [1])

    def test_each_use_of_a_function_that_accepts_any_error_is_listed(self):
        for function in ("private def bad (r : Except E A) : Bool :=\n  match r with\n  "
                         "| .error _ => true\n  | .ok _ => false",
                         "def bad : Except E A → Bool\n  | .error _ => true\n\n"
                         "  | .ok _ => false",
                         "let bad := fun x => do\n  if x.isOk then\n    throw y"):
            with self.subTest(function=function):
                self.assertEqual(len(self.lines(function)), 1)
                self.assertEqual(len(self.lines(f"{function}\nx bad a")), 1)
                self.assertEqual(len(self.lines(f"{function}\n#guard !bad a")), 1)
                self.assertEqual(len(self.lines(f"{function}\nx bad a\nx bad b\nx bad c")), 3)
                self.assertEqual(len(self.lines(f"{function}\nx bad a\n{function}\nx bad b")), 2)

    def test_a_refused_use_of_a_function_that_drops_the_error_is_listed(self):
        for body in (" (f x).isOk", "\n  match f x with\n  | .ok _ => true\n  | .error _ => false",
                     " Id.run do\n  let .ok y := f x | return false\n  return y = 1",
                     " decide ((f x).toOption = some 1)"):
            function = f"def good (x : Nat) : _root_.Bool :={body}\n"
            for use in ("#guard !good 1", "#guard !(good 1)", "#guard all fun x => !good x",
                        "theorem no : good 1 = false := by", "  if good 1 then throw x"):
                with self.subTest(body=body, use=use):
                    self.assertEqual(self.lines(function + use), [function.count("\n") + 1])
            for use in ("#guard good 1", "  if !good 1 then throw x", "  unless good 1 do throw x"):
                with self.subTest(body=body, use=use):
                    self.assertEqual(self.lines(function + use), [])

    def test_a_refusal_from_a_function_with_an_optional_answer_is_listed(self):
        function = ("def ran (x : Nat) : Option Bool := do\n  let y ← g x\n  match f y with\n"
                    "  | .ok z => some z\n  | .error _ => some false\n")
        self.assertEqual(self.lines(function + "#guard ran 1 == some false"), [6])
        self.assertEqual(self.lines(function + "#guard ran [1, 2] == some false"), [6])
        self.assertEqual(self.lines(function + "simp [ran, g x = false]"), [])
        self.assertEqual(self.lines(function + "#guard ran 1 == some true"), [])

    def test_an_error_that_the_code_handles_is_not_listed(self):
        for source in ("match f with\n| .error _ => return none\n| .ok _ => throw x",
                       "match f with\n| .error _err => return g _err\n| .ok _ => throw x",
                       "match json.getObjVal? key with\n| .error _ => return none\n| .ok v => f v",
                       "match f with\n| .error _ => return {}\n| .ok v => return v",
                       "match f with\n| .error _ => pure ()\n| .ok v =>\n  unless v = 1 do throw x",
                       "match f with\n| .error message => throw message\n| .ok _ => pure ()",
                       "unless (f 1).isOk do throw x", "if !(f 1).isOk then throw x",
                       "if (f 1).isOk then\n  return 1\nelse throw x",
                       "theorem same : (f 1).toOption = none ↔ g 1 = none := by",
                       "#guard rows[0]!(f 1).isOk", "let y := (f 1).isOk\nif y = z then throw x",
                       "def valid (x : Nat) : Bool := x < 5\n#guard !valid 6"):
            with self.subTest(source=source):
                self.assertEqual(self.lines(source), [])

    def test_a_named_text_or_an_accepted_input_is_not_listed(self):
        for source in ('| .error message => message == "reason"', "| .error _ => false",
                       "#guard (f 1).isOk", "#guard (f 1).isOk == true", "#guard !(f 1)",
                       "#guard (f 1).toOption == some 1", "#guard_msgs (drop info) in",
                       '#guard !(json.getObjVal? "key").isOk'):
            with self.subTest(source=source):
                self.assertEqual(self.lines(source), [])

    def test_an_absent_json_field_does_not_hide_a_refusal(self):
        for source in ('!(json.getObjVal? "key").isOk && !(f 1).isOk',
                       '!(decode (json.getObjVal? "key")).isOk',
                       '#guard !(json.getObjVal? "key").isOk\n!(f 1).isOk'):
            with self.subTest(source=source):
                self.assertEqual(len(self.lines(source)), 1)

    def test_comments_and_strings_neither_hold_nor_hide_a_refusal(self):
        bare = "!(f 1).isOk"
        for source in (f"-- {bare}", f"/- a /- b -/ {bare} -/", f'"{bare}"',
                       f"/-- \" -/ -- {bare}"):
            with self.subTest(source=source):
                self.assertEqual(self.lines(source), [])
        for before in ('"-- \\" /-"', "/- \" /- -/ -- -/", "/-\n-- -/", "'\"'", "a - b / c",
                       "x' y"):
            with self.subTest(before=before):
                self.assertEqual(self.lines(f"{before} {bare} {before}"), [1 + before.count("\n")])


class PythonRecord(unittest.TestCase):
    BARE = python("self.assertRaises(ValueError, call)")

    def run_check(self, sources, record, *arguments):
        """Run the Python part on these files. Return its result or its message, and the record."""
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name, source in sources.items():
                (root / name).write_text(source)
            path = root / "record.json"
            path.write_text(json.dumps(record))
            check = CHECK["check_python"]
            with patch.dict(check.__globals__, ROOT=root, PYTHON_RECORD=path,
                            tracked=lambda pattern: list(sources)), \
                    patch("sys.argv", ["check", *arguments]), \
                    contextlib.redirect_stdout(io.StringIO()):
                try:
                    result = check()
                except SystemExit as stopped:
                    result = str(stopped)
            return result, json.loads(path.read_text())

    def test_a_new_bare_refusal_is_refused_with_its_line(self):
        for record in ({}, {"a.py": {"count": 1, "reason": "known"}}):
            source = self.BARE * (len(record) + 1)
            for arguments in ((), ("--update",)):
                with self.subTest(record=record, arguments=arguments):
                    result, after = self.run_check({"a.py": source}, record, *arguments)
                    self.assertIn(f"a.py: {len(record) + 1} bare refusals, {len(record)} recorded",
                                  result)
                    self.assertIn("a.py:2", result)
                    self.assertEqual(after, record)

    def test_every_recorded_file_states_its_reason(self):
        result, _ = self.run_check({"a.py": self.BARE}, {"a.py": {"count": 1, "reason": " "}})
        self.assertEqual(result, "a.py\nEach recorded Python file needs a reason.")

    def test_lean_tests_are_compared_with_their_own_record(self):
        names = {"*.lean": ["Noctium/A.lean", "a.lean"]}
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "Noctium").mkdir()
            for name in names["*.lean"]:
                (root / name).write_text("\n#guard !(f 1).isOk")
            record, check = root / "record.json", CHECK["check_lean"]
            with patch.dict(check.__globals__, ROOT=root, LEAN_RECORD=record,
                            tracked=names.__getitem__), patch("sys.argv", ["check"]):
                record.write_text("{}")
                with self.assertRaisesRegex(SystemExit, "^a.lean: 1 bare .*, 0 recorded\na.lean:2\n"):
                    check()
                record.write_text('{"a.lean": {"count": 1, "reason": "known"}}')
                self.assertEqual(check(), ({"a.lean": 1}, {"a.lean": 1}))

    def test_an_update_only_lowers_the_record(self):
        record = {"a.py": {"count": 2, "reason": "known"}, "b.py": {"count": 1, "reason": "old"}}
        sources = {"a.py": self.BARE, "b.py": "\n"}
        (found, recorded), after = self.run_check(sources, record)
        self.assertNotEqual(found, recorded)
        self.assertEqual(after, record)
        (found, recorded), after = self.run_check(sources, record, "--update")
        self.assertEqual(found, recorded)
        self.assertEqual(after, {"a.py": {"count": 1, "reason": "known"}})


if __name__ == "__main__":
    unittest.main()
