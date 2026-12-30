#!/usr/bin/env python3
"""Run the token guide in order, then check the retained language regression cases.

Build the compiler first with `lake build`. A `lean` block must pass `noctium
check`. A `lean reject` block must fail, and its output must
start with the lines in the `text` block that follows. The lines of a `console`
block run in order in one scratch folder. Each `noctium` line must fail with the
quoted text, and each other line must succeed. On the first proof page, both
files are written where the page says and every `sh` block runs as written.
"""

import json
import os
import re
import runpy
import shutil
import subprocess
import tempfile
import unittest
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REFUSED = runpy.run_path(str(ROOT / "tests/refused.py"))["refused"]
CASES = ROOT / "tests/guide-cases"
NOCTIUM = ROOT / ".lake/build/bin/noctium"
FENCE = re.compile(r"^```([^\n]*)\n(.*?)^```$", re.MULTILINE | re.DOTALL)


def blocks():
    """Yield the page name, line number, info string and body of each fence."""
    for page in sorted(CASES.glob("*.md")):
        text = page.read_text()
        for match in FENCE.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            yield page.name, line, match[1].strip(), match[2]


def noctium(*arguments):
    """Run the built compiler from the repository root."""
    return subprocess.run(
        [NOCTIUM, *arguments], cwd=ROOT, capture_output=True, text=True, check=False
    )


def check(source, command="check"):
    """Check source as Example.lean and return the exit status and output."""
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="guide-", dir=scratch) as work:
        path = Path(work, "Example.lean").relative_to(ROOT)
        (ROOT / path).write_text(source)
        extra = ["--output", str(path.parent / "out")] if command == "compile" else []
        result = noctium(command, str(path), *extra)
    output = (result.stdout + result.stderr).replace(str(path), "Example.lean")
    module = f"build.experiments.«{path.parent.name}».Example"
    if result.returncode and not REFUSED(result):
        raise AssertionError(output)
    return result.returncode, output.replace(module, "Example")


@contextmanager
def linked_repository(prefix, *left_out):
    """Yield a scratch folder with links to the repository, without the named items."""
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=prefix, dir=scratch) as work:
        for item in ROOT.iterdir():
            if item.name not in {".git", "build", *left_out}:
                Path(work, item.name).symlink_to(item)
        yield Path(work)


def shell(commands, work, home=None):
    """Run shell lines in the scratch folder with the built compiler as `noctium`."""
    environment = {key: value for key, value in os.environ.items() if key != "LEAN_PATH"}
    environment["PATH"] = f"{NOCTIUM.parent}:{environment['PATH']}"
    prefix = []
    if home:
        temporary = home / "linked-temp"
        if not temporary.is_symlink():
            (home / "temporary").mkdir(exist_ok=True)
            temporary.symlink_to(home / "temporary", target_is_directory=True)
        environment = {"HOME": str(home), "PATH": f"{home}/noctium-macos-arm64/bin:/usr/bin:/bin", "TMPDIR": str(temporary)}
        common = subprocess.check_output(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                                         cwd=ROOT, text=True).strip()
        policy = (f'(version 1)(allow default)(deny file-read* file-write* (subpath "{ROOT}") '
                  f'(subpath "{Path(common).parent}"))(deny process-exec (regex #"/python[0-9.]*$"))')
        prefix = ["/usr/bin/sandbox-exec", "-p", policy]
        if os.environ.get("NOCTIUM_TRIAL"):
            environment["PATH"] += ":/usr/local/bin"
            if "LEDGER_PORT" in os.environ:
                environment["LEDGER_PORT"] = os.environ["LEDGER_PORT"]
            commands = r'''noctium() {
  echo "STEP $*"
  TIMEFORMAT='seconds %3R'
  local status=0
  { time command noctium "$@"; } 2>&1 || status=$?
  du -sk .
  return "$status"
}
''' + commands
    return subprocess.run(
        [*prefix, "bash", "-euo", "pipefail", "-c", commands],
        cwd=work,
        env=environment,
        capture_output=True,
        text=True,
        check=False,
    )


def prove(contract, proof, commands):
    """Run the first proof page in a copy of the repository without other examples."""
    with linked_repository("proof-", "examples", "proofs") as work:
        for path, source in (
            ("examples/SharedPrice.lean", contract),
            ("proofs/SharedPriceProof.lean", proof),
        ):
            (work / path).parent.mkdir()
            (work / path).write_text(source)
        return shell(commands, work)


def transcript(body):
    """Return each command of a console block with the lines quoted below it."""
    before, *entries = re.split(r"^\$ ", body, flags=re.MULTILINE)
    if before or not entries:
        raise ValueError("a console block must start with a command")
    return [(lines[0], lines[1:]) for lines in map(str.splitlines, entries)]


class InstalledScratch(unittest.TestCase):
    def test_project_commands_resolve_temporary_paths_before_use(self):
        resolved = r"\brealpathSync\s*\(\s*(?:os\s*\.\s*)?tmpdir\s*\(\s*\)\s*\)"
        for path in (ROOT / "scripts").glob("project-*"):
            if path.suffix in {".ts", ".mjs", ".js"}:
                with self.subTest(script=path.name):
                    source = re.sub(resolved, "", path.read_text())
                    self.assertNotRegex(source, r"\btmpdir\s*(?:\(|as\b)")

    def test_installed_host_resolves_linked_tmpdir(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            folder = root / "actual"
            folder.mkdir()
            link = root / "linked"
            link.symlink_to(folder, target_is_directory=True)
            node = root / "libexec/node"
            node.parent.mkdir()
            shutil.copy2(shutil.which("node"), node)
            (root / "SHA256SUMS").write_text("")
            script = root / "scripts/project-host.ts"
            script.parent.mkdir()
            shutil.copy2(ROOT / "scripts/project-host.ts", script)
            result = subprocess.check_output(
                [node, "--input-type=module", "-e",
                 'import {scratch, release} from "./scripts/project-host.ts"; console.log(release, scratch)'],
                cwd=root, env={**os.environ, "TMPDIR": str(link)}, text=True)
            self.assertEqual(result.strip(), f"true {folder}")


PARAMETER_COMMANDS = ("noctium parameters fetch", "noctium parameters check",
                      "noctium parameters import /path/to/parameters")


class TokenGuide(unittest.TestCase):
    tested_apart = {"emergency-stop"}
    pages = {
        "README": ["sh"],
        "first": ["lean", "sh"],
        "state": ["lean", "sh"],
        "privacy": ["lean", "sh"],
        "checks": ["lean", "sh", "sh"],
        "testing": ["lean", "sh", "lean insert", "sh reject", "lean replace", "sh", "lean deadline", "lean deadline tests",
                    "lean wallet"],
        "pairs": ["lean pair", "lean pair tests"],
        "owner": ["sh", "lean", "lean tests", "sh", "sh", "sh", "json", "sh"],
        "ballot": ["lean ballot"],
        "allowance": ["lean allowance", "lean allowance tests"],
        "proof": ["lean import", "lean append", "sh", "lean token", "lean first state",
                  "lean lamp", "text", "lean lamp proof", "lean switch", "text", "lean switch state", "lean switch circuit",
                  "lean switch proof", "lean switch look", "text", "text"],
        "calls": ["lean", "sh"],
        "localnet": ["sh", "sh"],
        "audit": ["json", "sh"],
        "cheat-sheet": [],
        "from-solidity": [],
        "from-compact": [],
        "limits": [],
    }

    def test_owned_sources(self):
        fences = dict(FENCE.findall((ROOT / "docs/guide/owner.md").read_text()))
        self.assertEqual(fences["lean"], (ROOT / "examples/Owned/Contract.lean").read_text())
        self.assertEqual(fences["lean tests"], (ROOT / "examples/Owned/Tests.lean").read_text())

    def test_pair_sources(self):
        fences = dict(FENCE.findall((ROOT / "docs/guide/pairs.md").read_text()))
        self.assertEqual(fences["lean pair"], (ROOT / "tests/PairVault/Contract.lean").read_text())
        self.assertEqual(fences["lean pair tests"], (ROOT / "tests/PairVault/Tests.lean").read_text())

    def test_token_proof(self):
        fences = dict(FENCE.findall((ROOT / "docs/guide/proof.md").read_text()))
        self.assertEqual(fences["lean token"], (ROOT / "examples/Token/Proof.lean").read_text())
        self.assertIn(fences["lean first state"], (ROOT / "tests/FirstState.lean").read_text())

    def test_cell_proof_paths(self):
        text = (ROOT / "docs/guide/proof.md").read_text()
        checks = re.findall(r"`python3 (scripts/check-unrun-lean.py --jobs 1 [^`]+)`", text)
        self.assertEqual(len(checks), 2)
        for check in checks:
            subprocess.run(["python3", "-B", *check.split(), "--list"], cwd=ROOT, check=True)

    def test_cell_proof(self):
        text = (ROOT / "docs/guide/proof.md").read_text()
        fences = dict(FENCE.findall(text))
        for name, path in {"lamp": "examples/CellProof/Contract.lean", "lamp proof": "proofs/CellLamp.lean",
                           "switch": "tests/CellSwitch/Contract.lean",
                           "switch state": "tests/CellSwitch/State.lean",
                           "switch circuit": "tests/CellSwitch/SwitchOn.lean",
                           "switch proof": "tests/CellSwitch/Proof.lean",
                           "switch look": "tests/CellSwitch/Look.lean"}.items():
            self.assertEqual(fences[f"lean {name}"], (ROOT / path).read_text())
        gate = "".join((ROOT / f"tests/CellGate/{name}.lean").read_text() for name in ("Contract", "Proof"))
        for shown in re.findall(r"^(?:assert|let|\(\(H).*$", text, re.MULTILINE):
            self.assertIn(shown, gate)
        commands = re.findall(r"^python3 (scripts/proofs/write-circuit-bytes.py .*)$", text, re.MULTILINE)
        self.assertEqual(len(commands), 3)
        commands.append("scripts/proofs/write-circuit-bytes.py tests/CellUnsubscribe/Contract.lean unsubscribe")
        for command in commands:
            subprocess.run(["python3", "-B", *command.split(), "--check"], cwd=ROOT, check=True)

    def test_walkthrough(self):
        guide = ROOT / "docs/guide"
        release = os.environ.get("NOCTIUM_RELEASE")
        trial = os.environ.get("NOCTIUM_TRIAL")
        if trial:
            self.assertTrue(release)
        with tempfile.TemporaryDirectory() as folder:
            home = Path(folder).resolve()
            work = home / "work"
            work.mkdir()
            if release:
                installed = home / "noctium-macos-arm64"
                if trial:
                    subprocess.run(["cp", "-cR", str(Path(release).resolve()), installed], check=True)
                    subprocess.run(["du", "-sk", installed], check=True)
                else:
                    installed.symlink_to(Path(release).resolve())
                if trial:
                    for cmd in (f"cat {ROOT}/lean-toolchain", "/usr/bin/python3 -V"):
                        denied = shell(cmd, work, home)
                        self.assertEqual(denied.returncode, 1)
                        self.assertIn("Operation not permitted", denied.stderr)
                    print("PASS denied checkout and Python", flush=True)
            else:
                if not NOCTIUM.is_file():
                    raise RuntimeError("build the compiler with `lake build` first")
                subprocess.run(["lake", "build", "Noctium.Verification.Payout"], cwd=ROOT, check=True)
                for item in (".lake", "examples", "scripts", "runtime", "lean-toolchain", "lakefile.lean",
                             "lake-manifest.json", "Noctium", "Noctium.lean", "NoctiumMain.lean", "profiles"):
                    (work / item).symlink_to(ROOT / item)

            def project(name):
                folder = home / "work" / name
                if not release:
                    for item in folder.parent.iterdir():
                        if item.is_symlink():
                            (folder / item.name).symlink_to(item.resolve())
                return folder

            for name, expected in self.pages.items():
                page = (guide / f"{name}.md").read_text()
                fences = FENCE.findall(page)
                self.assertEqual([kind for kind, _ in fences], expected, name)
                self.assertEqual(page.count("```"), 2 * len(fences), name)
                self.assertNotRegex(page, r"(?m)^\s*~~~")
                for link in re.findall(r"\]\(([^)#]+)", page):
                    if not link.startswith("https://"):
                        self.assertTrue((guide / link).is_file(), link)
                path = work / {"calls": "Registered.lean", "testing": "Tests.lean"}.get(name, "Contract.lean")
                for index, (kind, body) in enumerate(fences):
                    if kind in ("lean ballot", "lean deadline", "lean deadline tests", "lean allowance", "lean allowance tests",
                                "lean pair", "lean pair tests", "lean wallet"):
                        continue
                    if name == "owner" and index >= 4:
                        continue
                    if name == "localnet" and index:
                        self.assertIn("noctium node start", body)
                        continue
                    if name in ("localnet", "audit") and not trial:
                        continue
                    if kind == "text" or kind.startswith(("lean token", "lean first state", "lean lamp", "lean switch")):
                        continue
                    if kind == "json":
                        (work / "Brief.json").write_text(body)
                    elif kind == "lean tests":
                        (work / "Tests.lean").write_text(body)
                    elif kind == "lean":
                        path.write_text(body)
                        if name == "first":
                            first = body.splitlines()[3:]
                    elif kind in ("lean insert", "lean replace"):
                        anchor = "def tests : List Test := [\n"
                        previous = anchor if kind == "lean insert" else anchor + fences[2][1]
                        self.assertEqual(path.read_text().count(previous), 1)
                        path.write_text(path.read_text().replace(previous, anchor + body))
                    elif kind == "lean import":
                        path.write_text(body + path.read_text())
                    elif kind == "lean append":
                        path.write_text(path.read_text() + "\n" + body)
                    else:
                        result = shell(body, work, home if release else None)
                        output = result.stdout + result.stderr
                        if trial:
                            print(output, flush=True)
                        if kind == "sh reject":
                            self.assertTrue(REFUSED(result), output)
                            self.assertIn("FAIL unit last token: expected an empty reserve", result.stdout + result.stderr)
                            self.assertIn("1 passed, 1 failed", output)
                            self.assertNotIn("PASS compiled circuit replay", output)
                            continue
                        self.assertEqual(result.returncode, 0, f"{name}: {body}\n{output}")
                        if name == "owner" and index == 0:
                            faucet = work
                            work = project("Owned")
                            path = work / "Contract.lean"
                        if name == "owner" and index == 3:
                            self.assertIn("checked 2 circuit(s), 1 contract(s)", output)
                            for case in ("mint and transfer", "wrong spender", "insufficient balance",
                                         "self transfer", "supply overflow", "stranger mint",
                                         "largest and zero transfer", "third account"):
                                self.assertIn(f"PASS unit {case}", output)
                            self.assertIn("8 passed, 0 failed", output)
                            self.assertIn("PASS compiled circuit replay (19 calls)", output)
                            self.assertIn("Mine.mint compiled replay: 9 accepted, 2 refused", output)
                            self.assertIn("Mine.transfer compiled replay: 5 accepted, 3 refused", output)
                            work = faucet
                        elif "noctium check" in body:
                            count = 2 if name == "calls" else 1
                            self.assertIn(f"checked {count} circuit(s), {count} contract(s)", output)
                        if name == "privacy":
                            self.assertIn("Token.claim", output)
                            self.assertIn("insert balances[account] := amount", output)
                            self.assertIn("depends on private: base, bonus", output)
                        if name == "testing" and index == 1:
                            self.assertRegex(output, r"Token\.claim rows=\d+ k=\d+")
                            self.assertIn("PASS unit six claims", result.stdout + result.stderr)
                            self.assertIn("PASS compiled circuit replay (5 calls)", output)
                            self.assertIn("Token.claim compiled replay: 2 accepted, 3 refused by the circuit, 1 refused before the circuit", output)
                        if name == "proof":
                            self.assertIn("proof registered: payout", output)
                            self.assertNotIn("warning:", output)
                if name == "README":
                    self.assertIn("3 passed, 0 failed", output)
                    self.assertIn("PASS compiled circuit replay (21 calls)", output)
                    work = project("Faucet")
                if name == "checks":
                    self.assertTrue((work / "build/token-guide/noctium.json").is_file())
                    self.assertEqual((work / "TokenForReview.lean").read_text(), path.read_text())
                if name == "testing":
                    rows = re.findall(r"^\| (\d+) \| (\d+) \+ (\d+) \| ([^|]+) \| (\d+) \|", page, re.M)
                    steps = re.findall(r'← (call|refuse) .*?(?:"([^"]+)" )?\(claim (\d+) (\d+) (\d+)\)\n    balances \w (\d+)', fences[0][1])
                    self.assertEqual(len(rows), 6)
                    self.assertEqual(rows, [(key, base, bonus, "Accept" if op == "call" else message, reserve)
                                            for op, message, key, base, bonus, reserve in steps])
                    self.assertIn("PASS unit six claims", result.stdout + result.stderr)
                    self.assertIn("PASS unit last token", output)
                    self.assertIn("2 passed, 0 failed", output)
                    self.assertIn("PASS compiled circuit replay (7 calls)", output)
                if trial and name == "localnet":
                    self.assertEqual(output.count("Call finalized"), 2)
                    self.assertEqual(output.count("refused locally before submission"), 4)
                    self.assertIn("ledger step 6", output)
                    self.assertIn("Recovered lost reply", output)
                if trial and name == "audit":
                    self.assertIn("Verification report matches local evidence.", output)
                    report = json.loads((work / "Review/report.json").read_text())
                    self.assertEqual(report["operations"]["Token.claim"]["compiled"], {"accepted": 4, "refused": 3, "refusedBeforeCircuit": 1})
                    self.assertEqual(report["operations"]["Token.claim"]["sourceRules"], ["payout for Token.claim.policy"])
                    self.assertIn("Token.claim source rule proved: payout for Token.claim.policy", output)
                    self.assertIn("Contract.allClaims", report["theoremAxioms"])
                    self.assertEqual(report["changedValues"]["notChecked"], [])
                    sample = report["changedValues"]["checked"]["Token.claim"]
                    self.assertEqual(sample["calls"], 4)
                    self.assertGreater(sample["refused"], 0)
                    self.assertIn(f'{sample["tried"]} different changes to 4 accepted calls, {sample["refused"]} refused', output)
                    self.assertEqual(len(report["localnetReceipt"]["additionalCalls"]), 1)
                    self.assertEqual(report["maintenanceAuthority"]["choice"], "locked")
                    self.assertIn("releaseSha256", report["packages"]["noctium"])
                if name.startswith("from-"):
                    column = re.findall(r"^\|[^|]*\| `([^`]+)` \|$", page, re.M)
                    self.assertEqual(column, [line for line in first if line and "/--" not in line], name)


class SolidityMessages(unittest.TestCase):
    def test_contract_operators(self):
        allowed = {
            'a @= b': 'a == b',
            'a @=== b': 'a == b',
            'a == b @== c': 'boolAnd(a == b, b == c)',
            'a < b @== c': 'boolAnd(a < b, b == c)',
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
            'a < b @!= c': 'boolAnd(a < b, b != c)',
        }
        division = ("Noctium has no division or remainder operator. Supply q and r as inputs, "
                    "check r < b and add(mul(q, b), r) == a, and require r == 0 for exact division.")
        caller = ("In an entry, use readCaller as (present, isContract, caller, user). "
                  "Check present first, then use caller if isContract or user otherwise.")
        for marked, message in [
            ('a @= b', 'Use == to compare two values.'),
            ('a @=== b', 'Use == to compare two values.'),
            ('a == @-1', 'Numbers of this type are never negative.'),
            ('a == b @== c', 'Comparisons do not chain.'),
            ('a < b @== c', 'Comparisons do not chain.'),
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
            ('a < b @!= c', 'Comparisons do not chain.'),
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
        self.assertIn("unknown nominal UInt type 'Cois'", output.splitlines()[0])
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

    def test_unguarded_subtraction(self):
        tests = FENCE.findall((ROOT / "docs/guide/testing.md").read_text())[0][1]
        with linked_repository("underflow-") as work:
            (work / "Contract.lean").write_text(self.contract.replace("when amount <= left write", "write"))
            (work / "Tests.lean").write_text(tests)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("PASS unit six claims", result.stdout + result.stderr)
            message = "test six claims, step 4: call 4 Token.claim: preparation failed: operation 16 push: unsigned subtraction underflow. Guard the write with `when amount <= left`."
            self.assertIn(message, output)
            self.assertIn(message, (ROOT / "docs/guide/checks.md").read_text())
            prior = '  unit "earlier" do\n    discard (call (← Token.deploy) (claim 7 9 3)),\n'
            (work / "Tests.lean").write_text(tests.replace('  unit "six claims"', prior + '  unit "six claims"'))
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn(message.replace("call 4", "call 5"), output)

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


DEADLINE_BLOCKS = dict(FENCE.findall((ROOT / "docs/guide/testing.md").read_text()))
DEADLINE_TESTS = DEADLINE_BLOCKS["lean deadline tests"]
CAPTURE = """
#eval show IO Unit from do
  for test in tests do
    let (_, rows) ← IO.ofExcept (test.check.run #[])
    let rows := rows.filter (!·.isDeployment)
    IO.println ("TRACE " ++ (Lean.Json.arr (rows.map (·.json))).compress)
"""


class ReplayTime(unittest.TestCase):
    def test_deadline_report(self):
        (ROOT / "build/experiments").mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as folder:
            project = Path(folder)
            (project / "Contract.lean").write_text(DEADLINE_BLOCKS["lean deadline"])
            (project / "Tests.lean").write_text(DEADLINE_TESTS)
            fields = json.loads((ROOT / "scripts/Brief.json").read_text())
            (project / "Brief.json").write_text(json.dumps(dict.fromkeys(fields, "Deadline test")))
            report = project / "report.json"
            result = noctium("report", project, "--output", report)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            data = json.loads(report.read_text())
            self.assertEqual(data["suite"]["calls"], 2)
            self.assertEqual(data["suite"]["refusedDeployments"], 1)
            self.assertIn("Refused deployments: 1", result.stdout)
            self.assertEqual(data["operations"]["Deadline.claim"]["compiled"], {"accepted": 1, "refused": 1, "refusedBeforeCircuit": 0})

    def test_exact_report_time(self):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as folder:
            project = Path(folder)
            (project / "Contract.lean").write_text("""import Noctium
open scoped Noctium

noctium_circuit tick where
end

noctium_contract Deadline where
  sealed cell cutoff : UInt 64
  constructor(second : UInt 64) where
    initialize cutoff := second
  end
  entry claim uses tick where
    read cutoff as limit
    blockTimeAtOrAfter(limit) as due
    assert due, "too early"
  end
end
""")
            fields = json.loads((ROOT / "scripts/Brief.json").read_text())
            (project / "Brief.json").write_text(json.dumps(dict.fromkeys(fields, "Clock")))
            for second in (2**53 + 1, 2**64 - 1):
                with self.subTest(second=second):
                    tests = DEADLINE_TESTS.split("def tests")[0] + f"""def tests : List Test := [
  unit "exact" do
    warp {second}
    discard (call (← Deadline.deploy {second}) Deadline.claim)
]
"""
                    (project / "Tests.lean").write_text(tests)
                    report = project / f"report-{second}.json"
                    result = noctium("report", project, "--output", report)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertEqual(json.loads(report.read_text())["suite"]["calls"], 1)

    def clock_case(self, body, message, success=True, contract=DEADLINE_BLOCKS["lean deadline"]):
        with linked_repository("clock-case-") as work:
            (work / "Contract.lean").write_text(contract)
            (work / "Tests.lean").write_text(DEADLINE_TESTS.split("def tests")[0] +
                                             "def tests : List Test := [\n" + body + "\n]\n")
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(result.returncode == 0 if success else REFUSED(result), output)
            self.assertIn(message, output)
            return output

    def test_property_clocks(self):
        self.clock_case("""  property "times" [1893456001, 1893456000] fun t => do
    warp t
    discard (call (← Deadline.deploy 1893456000) Deadline.claim)""", "PASS compiled circuit replay (2 calls)")
        self.clock_case("""  property "times" [some 1893456000, none] fun t => do
    if let some t := t then warp t
    discard (call (← Deadline.deploy 1893456000) Deadline.claim)""", "case 2: missing block time", False)

    def test_sequence_clocks(self):
        sequence = """  sequences "claims" (do warp 1893456000; Deadline.deploy 1893456000) {
    seed := 1
    runs := 2
    depth := 2
    calls := [fun _ => Deadline.claim]
    invariants := [("cutoff", fun s => Deadline.cutoff s == some 1893456000)]
  }"""
        self.clock_case(sequence, "4 accepted, 0 refused")
        output = self.clock_case(sequence.replace("some 1893456000", "some 1893456001"), "shortened to 1 calls", False)
        self.assertIn("PASS compiled circuit replay (1 calls)", output)

    def test_the_replay_judges_the_setup_of_a_sequence(self):
        def sequence(setup, cutoff=1893456000):
            return f"""  sequences "claims" (do {setup}) {{
    seed := 1
    runs := 1
    depth := 1
    calls := [fun _ => Deadline.claim]
    invariants := [("cutoff", fun s => Deadline.cutoff s == some {cutoff})]
  }}"""

        refused = "warp 1893456000; Deadline.refuseDeploy 0; Deadline.deploy 1893456000"
        output = self.clock_case(sequence(refused), "PASS native constructor replay (1 refused)")
        self.assertIn("PASS compiled circuit replay (1 calls)", output)
        early = ("warp 1893455999; let s ← refuse (← Deadline.deploy 1893456000) \"too early\" Deadline.claim; "
                 "warp 1893456000; return s")
        self.clock_case(sequence(early), "Deadline.claim compiled replay: 1 accepted, 1 refused by the circuit")
        output = self.clock_case(sequence(early, 1893456001), "shortened to 1 calls", False)
        self.assertIn("PASS compiled circuit replay (2 calls)", output)

    def test_changed_clock(self):
        contract = """import Noctium
open scoped Noctium

noctium_circuit choose where
  public enabled : Bool
end

noctium_contract Deadline where
  entry go uses choose where
    when enabled blockTimeBefore(100) as early
    return result : Bool := early
  end
end
"""
        body = """  unit "branch off" do
    discard (call (← Deadline.deploy) (Deadline.go false))"""
        self.clock_case(body, "NOT JUDGED: enabled", contract=contract)
        self.clock_case(body.replace("    discard", "    warp 50\n    discard"),
                        "another call that the source accepts", contract=contract)

    def test_second_constructor_assertion(self):
        contract = DEADLINE_BLOCKS["lean deadline"]
        self.clock_case('  unit "upper bound" do\n    Deadline.refuseDeploy 100000000000',
                        "PASS native constructor replay (1 refused)", contract=contract)

    def test_a_wrong_comparison_fails_at_the_deadline(self):
        body = """  unit "around the deadline" do
    let s ← Deadline.deploy 1893456000
    warp 1893455999
    let s ← refuse s "too early" Deadline.claim
    warp 1893456000
    let s ← call s Deadline.claim
    warp 1893456001
    discard (call s Deadline.claim)"""
        contract = DEADLINE_BLOCKS["lean deadline"]
        self.clock_case(body, "Deadline.claim compiled replay: 2 accepted, 1 refused by the circuit", contract=contract)
        for wrong, message in [("blockTimeAfter", "unexpected refusal: too early"),
                               ("blockTimeBefore", "expected refusal: too early"),
                               ("blockTimeAtOrBefore", "expected refusal: too early")]:
            with self.subTest(wrong=wrong):
                self.clock_case(body, message, False, contract.replace("blockTimeAtOrAfter", wrong))

    def test_boundaries(self):
        contract = (ROOT / "contracts/NativeBlockTime.lean").read_text()
        for guarded in [True, False]:
            with self.subTest(guarded=guarded), linked_repository("time-") as work:
                source = contract if guarded else contract.replace("when enabled blockTime", "blockTime")
                (work / "Contract.lean").write_text(source)
                (work / "Tests.lean").write_text("""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface NativeBlockTime

private def compareTime (cutoff : Nat) (early late : Bool) : Check Unit := do
  let s ← call (← NativeBlockTime.deploy) (NativeBlockTime.checkTime cutoff true)
  unless NativeBlockTime.checkTime.beforeDeadline s == some early &&
      NativeBlockTime.checkTime.afterDeadline s == some late &&
      NativeBlockTime.checkTime.atOrAfterDeadline s == some (!early) &&
      NativeBlockTime.checkTime.atOrBeforeDeadline s == some (!late) do
    throw "deadline mismatch"

def tests : List Test := [
  unit "edges" do
    warp 99
    compareTime 100 true false
    compareTime 99 false false
    warp 100
    compareTime 100 false false
    warp 101
    compareTime 100 false true
    warp (2 ^ 64 - 1)
    compareTime (2 ^ 64 - 1) false false
    compareTime 100 false true
]
""")
                result = shell("noctium test", work)
                output = result.stdout + result.stderr
                self.assertEqual(result.returncode, 0, output)
                self.assertIn("PASS compiled circuit replay (6 calls)", output)

    def test_source_refusals(self):
        cases = [
            ("warp 1893456000", "warp 1893455998", "cannot go backwards"),
            ("warp 1893455999", "warp (2 ^ 64)", "must fit UInt 64 seconds"),
            ("refuseDeploy 1700000000", "refuseDeploy 1700000001", "The deployment was accepted."),
            ("refuseDeploy 1700000000", "refuseDeploy (2 ^ 64)", "constructor input 1 'second': use a UInt"),
        ]
        with linked_repository("clock-") as work:
            (work / "Contract.lean").write_text(DEADLINE_BLOCKS["lean deadline"])
            for old, new, message in cases:
                with self.subTest(new=new):
                    (work / "Tests.lean").write_text(DEADLINE_TESTS.replace(old, new))
                    result = shell("noctium test", work)
                    output = result.stdout + result.stderr
                    self.assertTrue(REFUSED(result), output)
                    self.assertIn(message, output)

    def test_fresh_clock(self):
        with linked_repository("fresh-clock-") as work:
            (work / "Contract.lean").write_text(DEADLINE_BLOCKS["lean deadline"])
            previous = DEADLINE_TESTS.replace("    warp 1893455999\n", "").replace(
                "    Deadline.refuseDeploy", "    warp 1893455999\n    Deadline.refuseDeploy")
            (work / "Tests.lean").write_text(previous)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("missing block time: set the time in seconds with warp", output)

    def test_record(self):
        with linked_repository("records-") as work:
            (work / "Contract.lean").write_text(DEADLINE_BLOCKS["lean deadline"])
            evidence = '#eval Noctium.Testing.run tests "out" "runtime/target/debug/noctium-replay" (some "evidence.json")\n'
            (work / "Tests.lean").write_text(DEADLINE_TESTS + CAPTURE + evidence)
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            summary = json.loads((work / "evidence.json").read_text())
            self.assertEqual((summary["calls"], summary["refusedDeployments"]), (2, 1))
            deployment, early, due = [
                row for line in result.stdout.splitlines() if line.startswith("TRACE ")
                for row in json.loads(line[6:])
            ]
            self.assertEqual([early["blockTimeSeconds"], due["blockTimeSeconds"]], [1893455999, 1893456000])

            def replay(row):
                return subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out"],
                                      input=json.dumps([row]), capture_output=True, text=True)

            for row in (deployment, early, due):
                result = replay(row)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            for row in (early, due):
                for changed in [1893456000 if row is early else 1893455999, -1, 2**64, "100", None]:
                    with self.subTest(time=changed, refused=row["refused"]):
                        self.assertTrue(REFUSED(replay(dict(row, blockTimeSeconds=changed))))
                self.assertTrue(REFUSED(replay({k: v for k, v in row.items() if k != "blockTimeSeconds"})))
            def faults(fields, path=()):
                yield (*path, "extra"), dict(fields, extra="0")
                for key, value in fields.items():
                    here = (*path, key)
                    if here != ("constructor",) or "refusedDeployment" in fields:
                        yield (*here, "removed"), {k: v for k, v in fields.items() if k != key}
                    if isinstance(value, dict):
                        yield here, {**fields, key: "bad"}
                        for name, child in faults(value, here):
                            yield name, {**fields, key: child}
                    else:
                        other = not value if isinstance(value, bool) else "bad"
                        yield here, {**fields, key: other}

            for row in (deployment, early, due):
                for field, changed in faults(row):
                    with self.subTest(field=field, record=row):
                        self.assertTrue(REFUSED(replay(changed)), changed)
            self.assertTrue(REFUSED(replay(dict(deployment, constructor={"second": "1700000001"}))))


class GuideExamples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not NOCTIUM.is_file():
            raise RuntimeError("build the compiler with `lake build` first")
        cls.blocks = list(blocks())

    def test_every_lean_fence_has_a_known_kind(self):
        kinds = [info for _, _, info, _ in self.blocks if info.startswith("lean")]
        self.assertLessEqual(set(kinds), {"lean", "lean reject", "lean proof"})
        self.assertGreaterEqual(kinds.count("lean"), 9)
        self.assertGreaterEqual(kinds.count("lean reject"), 21)

    def test_accepted_examples_check(self):
        for page, line, info, body in self.blocks:
            if info != "lean":
                continue
            with self.subTest(page=page, line=line):
                status, output = check(body)
                self.assertEqual(status, 0, output)
                self.assertRegex(output, r"\Achecked [1-9]\d* circuit\(s\), ")

    def test_rejected_examples_print_the_quoted_text(self):
        for index, (page, line, info, body) in enumerate(self.blocks):
            if info != "lean reject":
                continue
            with self.subTest(page=page, line=line):
                following = self.blocks[index + 1 : index + 2]
                self.assertEqual([block[2] for block in following], ["text"])
                expected = following[0][3].splitlines()
                self.assertTrue(expected)
                status, output = check(body)
                self.assertEqual(status, 1, output)
                self.assertEqual(output.splitlines()[: len(expected)], expected)
                if "Unclosed block." in expected[0]:
                    status, output = check(body, "compile")
                    self.assertEqual(status, 1, output)
                    self.assertEqual(output.splitlines()[0], expected[0])

    def test_first_proof_page_runs_as_written(self):
        page = [block[2:] for block in self.blocks if block[0] == "first-proof.md"]
        [contract] = [body for info, body in page if info == "lean"]
        [proof] = [body for info, body in page if info == "lean proof"]
        commands = "".join(body for info, body in page if info == "sh")
        result = prove(contract, proof, commands)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        # A rebuild repeats warnings from the compiler's own sources. Those are not the page's.
        output = (result.stdout + result.stderr).splitlines()
        self.assertEqual(
            [line for line in output if "warning" in line and "SharedPrice" in line], []
        )
        self.assertIn(
            "\nChecked source functional proof SharedPriceProof.functional\n", result.stdout
        )

        # The page says that removing the rule breaks an example and `effects_result`.
        rule = '    assert current == seen, "counter changed"\n'
        self.assertEqual(contract.count(rule), 1)
        broken = prove(contract.replace(rule, ""), proof, commands)
        self.assertTrue(REFUSED(broken), broken.stdout + broken.stderr)
        self.assertRegex(broken.stdout, r"SharedPriceProof\.lean:\d+:\d+: error")
        self.assertNotIn("Checked source functional proof", broken.stdout)
        lines = proof.splitlines()
        errors = re.findall(r"SharedPriceProof\.lean:(\d+):\d+: error", broken.stdout)
        failed = [
            next(line for line in lines[int(at) - 1 :: -1] if re.match("example|theorem", line))
            for at in errors
        ]
        self.assertEqual(len(failed), 2, broken.stdout)
        self.assertIn("inputs 4 8", failed[0])
        self.assertTrue(failed[1].startswith("theorem effects_result"), failed[1])

    def check_console_line(self, command, quoted, result):
        if command.startswith("noctium "):
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertEqual(result.stderr.splitlines(), quoted)
        else:
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, f"setup line failed: {command}\n{output}")
            self.assertEqual(output.splitlines(), quoted)

    def test_command_errors_print_the_quoted_text(self):
        consoles = [
            (page, line, transcript(body))
            for page, line, info, body in self.blocks
            if info == "console"
        ]
        commands = [command for _, _, lines in consoles for command, _ in lines]
        self.assertGreaterEqual(sum(name.startswith("noctium ") for name in commands), 8)
        for page, line, lines in consoles:
            with linked_repository("console-") as work:
                for command, quoted in lines:
                    result = shell(command, work)
                    with self.subTest(page=page, line=line, command=command):
                        self.check_console_line(command, quoted, result)
                    if result.returncode and not command.startswith("noctium "):
                        break


if __name__ == "__main__":
    unittest.main()
