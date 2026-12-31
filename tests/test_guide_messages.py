"""Check the messages that authors from Solidity and new authors get."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from test_guide_examples import FENCE, REFUSED, check, linked_repository, shell

ROOT = Path(__file__).resolve().parents[1]


class SolidityMessages(unittest.TestCase):
    def test_contract_operators(self):
        allowed = {
            'a @= b': 'a == b',
            'a @=== b': 'a == b',
            'a @+ b': 'add(a, b)',
            'a @* b': 'mul(a, b)',
            'a @&& b': 'andThen(a, b)',
            'a @|| b': 'orElse(a, b)',
            '@!a': 'boolNot(a)',
            'a @+= b': 'let updated := add(a, b)',
            'a@++': 'let updated := add(a, 1)',
            'a > b @? x : y': 'select(a > b, x, y)',
            'x@[y]': 'read x[y] as r',
            '@require(a == b, "text")': 'assert a == b, "text"',
            '@revert': 'assert false, "reverted"',
            '@if (a) { }': 'if a then { } else { }',
            'a@;': 'let r := a',
            '@// comment': '-- comment',
            'amount @+ 1': 'add(amount, 1)',
            'a@!=b': 'a != b',
            'a@!= b': 'a != b',
        }
        division = ("Noctium has no division or remainder operator. Supply q and r as inputs, "
                    "check r < b and add(mul(q, b), r) == a, and require r == 0 for exact division.")
        chain = "Comparisons do not chain. Group each comparison with parentheses or boolAnd."
        joined = "Put a space before '!='. A name can end in '!'."
        caller = ("In an entry, use readCaller as (present, isContract, caller, user). "
                  "Check present first, then use caller if isContract or user otherwise.")
        for marked, message in [
            ('a @= b', 'Use == to compare two values.'),
            ('a @=== b', 'Use == to compare two values.'),
            ('a == @-1', 'Numbers of this type are never negative.'),
            ('a == b @== c', chain),
            ('a < b @== c', chain),
            ('a @+ b', "Use add instead of '+'."),
            ('a @* b', "Use mul instead of '*'."),
            ('a @/ b', division),
            ('a @% b', division),
            ('a @&& b', "Use andThen instead of '&&'."),
            ('a @|| b', "Use orElse instead of '||'."),
            ('@!a', "Use boolNot instead of '!'."),
            ('a @+= b', 'Bind the sum to a new name.'),
            ('a@++', 'Bind the sum to a new name.'),
            ('a > b @? x : y', "Use select for two evaluated values instead of '?'."),
            ('a @** b', 'Noctium has no powers. Repeat mul for a fixed exponent.'),
            ('a @& b', 'Noctium has no bit operations.'),
            ('x@[y]', 'Read a map into a local name first.'),
            ('@"text" == "text"', 'Text literals only name an assertion.'),
            ('@require(a == b, "text")', "Unexpected 'require'."),
            ('@revert', 'Fail an assertion to stop the call.'),
            ('@msg.sender', caller),
            ('@if (a) { }', 'A conditional block needs then and else.'),
            ('a@;', 'Omit the trailing semicolon.'),
            ('@// comment', "Start a line comment with '--'."),
            ('a @!= b', '!= compares UInt 8 with Bytes32. Byte strings have no scalar cast.'),
            ('h @- h', 'Byte strings have no arithmetic.'),
            ('a@--b', "'--' starts a comment. Put a space before a comment."),
            ('flag @!= a', '!= needs matching types, not Bool and UInt 8. Cast one operand to the other type.'),
            ('h @!= a', '!= compares Bytes32 with UInt 8. Byte strings have no scalar cast.'),
            ('amount @+ 1', "Use add instead of '+'."),
            ('a < b @!= c', chain),
            ('a - b == c @== a', chain),
            ('a == b @== true', chain),
            ('a == b @!= false', chain),
            ('(a - b) == (b - c) @== a', chain),
            ('a == b @== c - a', chain),
            ('boolNot(a == b @== c)', chain),
            ('(a == b) == (b == c) @== true', chain),
            ('a@!=b', joined),
            ('a@!= b', joined),
            ('a - b@!=c', joined),
            ('a@!=b - c', joined),
            ('a - b @+ c', "Use add instead of '+'."),
            ('a @+ b - c', "Use add instead of '+'."),
        ]:
            with self.subTest(marked=marked):
                kind = "Bool" if marked in ("a @&& b", "a @|| b", "@!a", "@if (a) { }") else "UInt 8"
                statement = marked.startswith(("@require", "@revert", "@if", "@//")) or marked in ("a @+= b", "a@++")
                line = "    " + ("" if statement else "let r := ") + marked
                source = f"""import Noctium
open scoped Noctium
noctium_circuit request where
  public flag : Bool
  public amount : UInt 8
  public a : {kind}
  public b : {"Bytes32" if marked == "a @!= b" else kind}
  public c : UInt 8
  public h : Bytes32
  public y : UInt 8
  {"public x : UInt 8" if "[" not in marked else ""}
end
noctium_contract Demo where
  {"map x : UInt 8 => UInt 8" if "[" in marked else ""}
  entry runDemo uses request where
"""
                end = "\n  end\nend\n"
                status, output = check(source + line.replace("@", "") + end)
                self.assertEqual(status, 1, output)
                site = f"Example.lean:{len(source.splitlines()) + 1}:{line.index('@')}"
                proposal = allowed.get(marked)
                help_line = f"help: {proposal}\n" if proposal else ""
                self.assertEqual(output, f"{site}: error: {message}\n" + help_line)
                if marked == "@msg.sender":
                    fixed = caller.split("use ", 1)[1].split(".", 1)[0] + '\n    assert present, "caller required"'
                elif proposal:
                    fixed = proposal if statement or proposal.startswith(("let ", "read")) else "let r := " + proposal
                else:
                    continue
                status, output = check(source + "    " + fixed + end, "compile")
                self.assertEqual(status, 0, output)

    def test_division_inputs(self):
        status, output = check("""import Noctium
open scoped Noctium
open Noctium

noctium_circuit divide where
  public a : UInt 8
  public b : UInt 8
  public q : UInt 8
  public r : UInt 8
  assert r < b, "bad remainder"
  assert add(mul(q, b), r) == a, "bad quotient"
end

noctium_contract Division where
  entry verify uses divide where
  end
end

private def verifyDivision (a q r : Nat) :=
  divide.run {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "no hash"}
    [("a", .uint 255 a), ("b", .uint 255 5), ("q", .uint 255 q), ("r", .uint 255 r)]

#guard match verifyDivision 15 3 0 with | .ok _ => Bool.true | _ => Bool.false
#guard match verifyDivision 17 3 2 with | .ok _ => Bool.true | _ => Bool.false
#guard match verifyDivision 17 2 2 with | .error "circuit constraint failed" => Bool.true | _ => Bool.false
#guard match verifyDivision 17 2 7 with | .error "circuit constraint failed" => Bool.true | _ => Bool.false
""", "compile")
        self.assertEqual(status, 0, output)


class NewcomerMessages(unittest.TestCase):
    contract = FENCE.findall((ROOT / "docs/guide/checks.md").read_text())[0][1]

    def test_guarded_map_writes(self):
        source = self.contract.replace("  constructor()", "  tree limits : UInt 8 => UInt 8 => UInt 16\n  constructor()")
        source = source.replace("insert balances[account] := amount", "member balances[account] as claimed\n    ACTION")
        for action, hint in [
            ("when claimed insert limits[account] := emptyMap", "insertDefault"),
            ("when claimed insert limits[account][account] := amount", "if condition then"),
        ]:
            with self.subTest(action=action):
                status, output = check(source.replace("ACTION", action))
                self.assertEqual(status, 1, output)
                self.assertIn(hint, output)
        status, output = check(source.replace("ACTION", "when boolNot(claimed) insertDefault limits[account]\n    if claimed then {\n      insert limits[account][account] := amount\n    } else {\n    }"))
        self.assertEqual(status, 0, output)

    def test_guard_reference(self):
        guards = (ROOT / "docs/language/guards.md").read_text()
        self.assertIn("when fresh insertDefault limits[owner]", guards)
        self.assertIn("if enabled then { insert limits[owner][spender] := amount }", guards)

    def test_call_reference(self):
        contracts = (ROOT / "docs/language/contracts.md").read_text()
        self.assertIn("private circuit inputs", contracts)
        self.assertIn("replays `claimContractCall` only in a [pair test](../guide/pairs.md)", contracts)

    def test_first_message(self):
        cases = [
            ("output amount : UInt 16", "output amount : UInt 8", "Expected UInt 8, found UIntRange 511", "cast(UInt 8, value)"),
            ("reserve := 100", "reserve := true", "Expected UInt 16, found Bool", "Supply a UInt 16"),
            ("account : UInt 8", "account : UInt 16", "Expected UInt 8, found UInt 16", "cast(UInt 8, value)"),
            ("disclose(add(base, bonus))", "add(base, bonus)", "undisclosed private parameter 'base'", "use disclose(...)"),
            ("amount > 0", "amout > 0", "unknown Noctium value 'amout'", "Did you mean 'amount'?"),
            ("insert balances", "insert balnces", "'balnces'", "Did you mean 'balances'?"),
            ("reserve : UInt 16", "reserve : Uint 16", "Unknown sized type 'Uint 16'", "Did you mean 'UInt 16'?"),
            ("reserve := 100", "reserve := 70000", "unsigned constant exceeds its type", "widen its type"),
            ("  end\nend\n", "  end\n", "Unclosed block.", "Add 'end'"),
            ("  end\n  entry", "  entry", "Unclosed constructor.", "Add 'end'"),
            ('assert amount <= left, "reserve too low"', 'require(amount <= 50, "too much")',
             "Unexpected 'require'", 'assert amount <= 50, "too much"'),
            ("open scoped Noctium", "", "unexpected identifier", "open scoped Noctium"),
        ]
        for original, mistake, message, help_text in cases:
            with self.subTest(mistake=mistake):
                self.assertEqual(self.contract.count(original), 1)
                status, output = check(self.contract.replace(original, mistake))
                self.assertEqual(status, 1, output)
                lines = output.splitlines()
                self.assertIn(message, lines[0], output)
                self.assertIn(help_text, "\n".join(lines[:2]), output)
                self.assertEqual(output.count(": error:"), 1, output)
                self.assertNotIn("checked ", output)

    def test_operator_messages(self):
        for old, new, expected in [
            ("assert amount <= left", "assert amount = left", "Use == to compare two values."),
            ("assert amount <= left", "assert amount == left == true", "Comparisons do not chain"),
            ("left - amount", "left--amount", "'--' starts a comment"),
            ("left - amount", "9--2", "'--' starts a comment"),
        ]:
            with self.subTest(new=new):
                self.assertEqual(self.contract.count(old), 1)
                status, output = check(self.contract.replace(old, new))
                self.assertEqual(status, 1, output)
                self.assertIn(expected, output)
        status, output = check(self.contract.replace("left - amount", "left --amount"))
        self.assertEqual(status, 0, output)
        status, output = check(self.contract.replace("left - amount", "left - amount -- ordinary comment"))
        self.assertEqual(status, 0, output)

    def test_unknown_functions(self):
        for original, call, form in [("assert amount <= left", "eq(amount, left)", "a == b"),
                                     ("write reserve := left - amount", "sub(left, amount)", "a - b")]:
            with self.subTest(call=call):
                self.assertEqual(self.contract.count(original), 1)
                changed = f"{original.rsplit(' ', 3)[0]} {call}"
                status, output = check(self.contract.replace(original, changed))
                self.assertEqual(status, 1, output)
                self.assertIn(f"Unknown function '{call.split('(')[0]}'.\nhelp: Write {form}.", output)
                self.assertEqual(output.count(": error:"), 1, output)

    def test_words_in_assertion_text_are_data(self):
        status, output = check(self.contract.replace("empty claim", "require(x == Uint 16)"))
        self.assertEqual(status, 0, output)
        self.assertIn("checked 1 circuit(s), 1 contract(s)", output)

    def test_failed_contract_has_no_compile_summary(self):
        source = self.contract.replace("reserve := 100", "reserve := true")
        status, output = check(source, "compile")
        self.assertEqual(status, 1, output)
        self.assertIn("Expected UInt 16, found Bool", output.splitlines()[0])
        self.assertEqual(output.count(": error:"), 1, output)
        self.assertNotIn("emitted ", output)

    def test_declared_name(self):
        source = self.contract.replace("noctium_circuit", "noctium_uint_type Coins := UInt 8\nnoctium_circuit")
        status, output = check(source.replace("base : UInt 8", "base : Cois"))
        self.assertEqual(status, 1, output)
        self.assertIn("Unknown type 'Cois'.", output.splitlines()[0])
        self.assertEqual(output.splitlines()[1:], ["help: Did you mean 'Coins'?"])

    def test_offline_replay_and_circuit_size_have_distinct_limits(self):
        guide = (ROOT / "docs/guide/testing.md").read_text()
        self.assertIn("Offline replay uses the published default ledger parameters", guide)
        self.assertIn("`noctium cost build/token-guide` reports circuit size in rows and `k`", guide)
        self.assertNotIn("replay and cost checks before a local deployment use those defaults", guide)

    def test_allowance(self):
        blocks = dict(FENCE.findall((ROOT / "docs/guide/allowance.md").read_text()))
        with linked_repository("allowance-") as work:
            (work / "Contract.lean").write_text(blocks["lean allowance"])
            (work / "Tests.lean").write_text(blocks["lean allowance tests"])
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS unit allowance", output)
            self.assertIn("Allowance.approve compiled replay: 3 accepted, 0 refused", output)
            self.assertIn("Allowance.spend compiled replay: 2 accepted, 2 refused", output)
            self.assertIn("PASS compiled circuit replay (7 calls)", output)

    def test_deadline(self):
        guide = (ROOT / "docs/guide/testing.md").read_text()
        effects = (ROOT / "docs/language/effects.md").read_text().split("## Time\n")[1].split("## ")[0]
        self.assertIn("(../guide/testing.md#test-a-deadline)", effects)
        self.assertIn("## Test a deadline\n", guide)
        blocks = dict(FENCE.findall(guide))
        with linked_repository("deadline-") as work:
            (work / "Contract.lean").write_text(blocks["lean deadline"])
            (work / "Tests.lean").write_text(blocks["lean deadline tests"])
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS unit reject early date", output)
            self.assertIn("PASS unit deadline", output)
            self.assertIn("PASS native constructor replay (1 refused)", output)
            self.assertIn("Deadline.claim compiled replay: 1 accepted, 1 refused", output)

    def test_conflicting_assertions(self):
        guide = (ROOT / "docs/guide/checks.md").read_text()
        extra = 'assert amount == 0, "zero only"'
        self.assertIn(extra, guide)
        message = "unexpected refusal: zero only (expected acceptance)"
        self.assertIn(message, guide)
        rule = 'assert amount > 0, "empty claim"'
        tests = FENCE.findall((ROOT / "docs/guide/testing.md").read_text())[0][1]
        with linked_repository("conflict-") as work:
            (work / "Contract.lean").write_text(self.contract.replace(rule, rule + "\n    " + extra))
            (work / "Tests.lean").write_text(tests)
            result = shell("noctium check Contract.lean", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn(message, output)
            (work / "Contract.lean").write_text(self.contract)
            result = shell("noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_project_proof_report(self):
        guide = (ROOT / "docs/guide/proof.md").read_text()
        command = ".lake/build/bin/noctium report MyProject --output report.json"
        self.assertIn("audit.md#check-a-project-from-source", guide)
        audit = (ROOT / "docs/guide/audit.md").read_text()
        self.assertIn(command, audit)
        messages = ("Token.debit source rule proved: none registered",
                    "Proof.Token.Accounting.debitMoves (module Proof): not registered",
                    "Proof.Token.Accounting.debitMoves depends on")
        for message in messages:
            self.assertIn(message, audit)
        parent = ROOT / "build/experiments"
        parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as directory:
            project = Path(directory) / "MyProject"
            subprocess.run([command.split()[0], "new", project], cwd=ROOT, check=True)
            brief = project / "Brief.json"
            brief.write_text(json.dumps(dict.fromkeys(json.loads(brief.read_text()), "Local test")))
            for name in ("Contract.lean", "Tests.lean"):
                (project / name).write_bytes((ROOT / "examples/Token" / name).read_bytes())
            proof = dict(FENCE.findall(guide))["lean token"]
            (project / "Proof.lean").write_text(proof)
            report = Path(directory) / "report.json"
            args = [*command.split()[:2], project, "--output", report]
            result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            for message in messages:
                self.assertIn(message, output)
            data = json.loads(report.read_text())
            name = "Proof.Token.Accounting.debitMoves"
            self.assertIn(name, data["theoremAxioms"])
            row = data["theoremStatements"][name]
            self.assertEqual(row["registration"], "not registered")
            self.assertIn("@LE.le", row["statement"])
            self.assertIn("  " + row["statement"].replace("\n", "\n  "), output)

    def test_subtraction_above_its_check(self):
        tests = FENCE.findall((ROOT / "docs/guide/testing.md").read_text())[0][1]
        with linked_repository("underflow-") as work:
            rule = '    assert amount <= left, "reserve too low"\n'
            write = "    write reserve := left - amount\n"
            self.assertIn(rule, self.contract)
            self.assertIn(write, self.contract)
            moved = self.contract.replace(rule, "").replace(write, write + rule)
            (work / "Contract.lean").write_text(moved)
            (work / "Tests.lean").write_text(tests)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("FAIL unit six claims", output)
            message = "Subtraction below zero. Write 'assert b <= a' above a - b."
            self.assertIn(message, output)
            self.assertIn(message, (ROOT / "docs/guide/checks.md").read_text())

    def test_oversized_private_input(self):
        tests = FENCE.findall((ROOT / "docs/guide/testing.md").read_text())[0][1]
        with linked_repository("oversized-") as work:
            (work / "Contract.lean").write_text(self.contract)
            (work / "Tests.lean").write_text(tests.replace("claim 7 9 3", "claim 7 300 3"))
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("FAIL ", result.stdout + result.stderr)
            failures = [line for line in output.splitlines() if line.startswith("FAIL ")]
            self.assertEqual(failures, ["FAIL unit six claims: call input 2 'base': use a UInt from 0 through 255."], output)
            self.assertIn("claim(account=7)", output)

    def test_compiler_messages(self):
        result = subprocess.run(["lake", "env", "lean", "tests/CompilerMessages.lean"],
                                cwd=ROOT, capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("PASS own function named sub", result.stdout)


if __name__ == "__main__":
    unittest.main()
