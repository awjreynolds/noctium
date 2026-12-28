#!/usr/bin/env python3
"""Refuse a new Rust, Python or Lean test that accepts any error.

`assert!(call.is_err())` passes for every reason, also when the tested check is gone. Use
`refused(call, "expected text")`. In Python, `assertRaises(ValueError)` is the same fault. Use
`assertRaisesRegex(ValueError, "expected text")`, or read the caught exception. In Lean, compare the
error in `| .error message => message == "expected text"`, or use `#guard_msgs` with the text. The
recorded numbers may only fall. `--update` lowers them. Each recorded file states
its reason.
"""

from __future__ import annotations

import ast
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "scripts/bare-refusals.json"
PYTHON_RECORD = ROOT / "scripts/bare-refusals-python.json"
LEAN_RECORD = ROOT / "scripts/bare-refusals-lean.json"
# Comments and strings go first, so that they cannot hold or hide a match.
NOISE = re.compile(r'//[^\n]*|/\*.*?\*/|r(#+)".*?"\1|"(?:\\.|[^"\\])*"|\x27"\x27', re.DOTALL)
BARE = re.compile(
    r"\.is_err\(\s*\)"
    r"|matches!\([^;]*?,\s*Err\(\s*(?:_|\.\.)\s*\)\s*\)"
    r"|assert!\(\s*![^;]*?\.is_ok\(\s*\)"
    r"|#\[should_panic\]"
    r"|\bErr\(\s*(?:_\w*|\.\.)\s*\)\s*=>\s*(?:\{\s*\}|\(\s*\))"
    r"|\bif\s+(?!!)[^;]*?\.is_ok\(\s*\)\s*\{\s*(?:\w+::)*(?:panic|unreachable|bail)!"
)
STORED_SUCCESS = re.compile(
    r"\blet\s+(\w+)\s*=\s*[^;{}]*?\.is_ok\(\s*\)\s*;"
    r"(?:(?!\blet\s+\1\b)[^{}])*?\bassert!\s*\(\s*!\s*\1\s*[,)]"
)
TAKEN_ERROR = re.compile(r"\.(?:unwrap_err\(\s*\)|expect_err\((?:[^()]|\([^()]*\))*\))\s*;")
USED_VALUE = re.compile(r"(?:\s|\"\")*(?:let\s+(?!_\s*=)|return\b|(?!_\s*=)[\w.*\[\]]+\s*=(?!=))")
IF_ACCEPTED = re.compile(r"\bif\s+let\s+Ok\s*\(")
CLAIMED_REFUSAL = re.compile(r"\brefused\w*\(|\b(?:assert\w*|panic|unreachable|bail)!")
LEAN_TRUE = r"(?:_root_\.)?(?:Bool\.)?true\b"
LEAN_FALSE = r"(?:_root_\.)?(?:Bool\.)?false\b"
LEAN_OK = r"\|\s*(?:Except)?\.ok\b[^|=]*=>\s*"
LEAN_OTHER = r"\|\s*(?:(?:Except)?\.error\s+)?_[\w']*\s*=>\s*"
LEAN_FAILS = rf"(?:(?:pure |return )?{LEAN_FALSE}|(?:do\s+)?throw)"
LEAN_PASSES = rf"(?:(?:pure |return )?(?:{LEAN_TRUE}|\(\))|return\b[ \t]*(?=[\n|)]|\Z))"
LEAN_ARM_END = r"(?:(?!\|\s*(?:(?:Except)?\.(?:ok|error)\b|_[\w']*\s*=>)).)*?"
LEAN_CONDITION = r"(?:(?!\b(?:then|do|else)\b|\n\s*\n).)*"
LEAN_THROWS = re.compile(rf"\bif\b({LEAN_CONDITION})\bthen\s+(?:do\s+)?throw", re.DOTALL)
LEAN_BARE = [re.compile(form, re.DOTALL) for form in (
    rf"(\|\s*(?:Except)?\.error\s+_[\w']*\s*=>\s*(?:pure |return )?{LEAN_TRUE})",
    rf"{LEAN_OK}{LEAN_FAILS}{LEAN_ARM_END}({LEAN_OTHER}{LEAN_PASSES})",
    rf"({LEAN_OTHER}{LEAN_PASSES}){LEAN_ARM_END}{LEAN_OK}{LEAN_FAILS}",
    r"(\.toOption\b)\)?\s*(?:\|>)?\s*(?:\.isNone\b|==?\s*none\b(?!\s*↔))",
    r"\b(let\s+(?:Except)?\.error\s+_[\w']*\s*(?::=|←))",
    r"\b(matches\s+(?:Except)?\.error\s+_[\w']*)",
    rf"\b(if\s+let\s+(?:Except)?\.ok\b){LEAN_CONDITION}\bthen\s+"
    rf"(?:if\b{LEAN_CONDITION}\bthen\s+)?(?:do\s+)?throw",
    r"(#guard_msgs\s*\([^)]*\bdrop (?:error|all)\b)",
    r"\b(fail_if_success)\b",
)]
LEAN_FUNCTION = re.compile(
    r"^( *)(?:@\[[^\]\n]*\]\s*)?(?:\w+ )*?(?:def|abbrev|let) ([\w']+)"
    r"(?=\s*[({\[]|[^\n]*→|\s*:=\s*fun\b)([^\n]*(?:\n(?:\1 [^\n]*|[ ]*(?=\n|\Z)))*)",
    re.MULTILINE)
LEAN_BOOL = re.compile(
    r".*?:\s*(?:Option\s+)?(?:_root_\.)?Bool\s*(?::=|(?=\n\s*\|))(.*)", re.DOTALL)
LEAN_DROPS = re.compile(r"\.isOk\b|\.toOption\b|\.ok\b|\.error\s+_")
LEAN_CODE = re.compile(r"""'\\?.'|"(?:\\.|[^"\\])*"|--[^\n]*|/-|[^'"/-]+|.""", re.DOTALL)
LEAN_COMMENT = re.compile(r"/-|-/|[^/-]+|.", re.DOTALL)


def bare_refusals(source: str) -> int:
    """Count the places that accept any error."""
    return len(rust_bare_refusals(source))


def rust_bare_refusals(source: str) -> list[int]:
    """List Rust refusal lines, preserving line breaks inside comments and strings."""
    code = NOISE.sub(lambda match: (" " if match[0].startswith("/") else '""')
                     + "\n" * match[0].count("\n"), source)
    dropped = [taken for taken in TAKEN_ERROR.finditer(code)
               if not USED_VALUE.match(code, statement_start(code, taken.start()))]
    places = [match.start() for match in BARE.finditer(code)] + [match.start() for match in dropped]
    places.extend(match.start() for match in STORED_SUCCESS.finditer(code))
    return sorted(code.count("\n", 0, at) + 1 for at in places + skipped_refusals(code)
                  + compared_success(code))


def compared_success(code: str) -> list[int]:
    """Find is_ok compared with an expectation that includes refusal cases."""
    places = []
    for assertion in re.finditer(r"\bassert_eq!\s*\(", code):
        args = []
        start = at = assertion.end()
        while at < len(code) and len(args) < 2:
            if code[at] in ",)":
                args.append(code[start:at].strip())
                if code[at] == ")":
                    break
                start = at + 1
            at = group_end(code, at) if code[at] in "([{" else at + 1
        if len(args) == 2 and "true" not in args and any(
                re.search(r"\.is_ok\(\s*\)$", arg) for arg in args):
            places.append(assertion.start())
    return places


def skipped_refusals(code: str) -> list[int]:
    """Count each `if let Ok(..)` without `else` whose check does not run when the call fails."""
    skipped = []
    for accepted in IF_ACCEPTED.finditer(code):
        start = group_end(code, accepted.end() - 1)
        while code[start:start + 1] not in ("", "{"):
            start = group_end(code, start) if code[start] in "([" else start + 1
        end = group_end(code, start) if start < len(code) else start
        if (CLAIMED_REFUSAL.search(code, start, end) is not None
                and not re.compile(r"\s*else\b").match(code, end)):
            skipped.append(accepted.start())
    return skipped


def statement_start(code: str, end: int) -> int:
    """Return where the Rust statement that holds this position starts."""
    depth = 0
    for at in range(end - 1, -1, -1):
        block = code[at] == "}" and re.compile(r"\s*(?!else\b)[\w*#\"]").match(code, at + 1)
        if not depth and (block or code[at] == ";"):
            return at + 1
        depth += {")": 1, "]": 1, "}": 1, "(": -1, "[": -1, "{": -1}.get(code[at], 0)
        if depth < 0:
            return at + 1
    return 0


def lean_code(source: str) -> str:
    """Return Lean source with each comment, string and character empty and each line kept."""
    kept, depth, at = [], 0, 0
    while at < len(source):
        token = (LEAN_COMMENT if depth else LEAN_CODE).match(source, at)[0]
        at += len(token)
        depth += (token == "/-") - (depth > 0 and token == "-/")
        hidden = depth or token == "-/" or token.startswith(("--", '"', "'"))
        kept.append("\n" * token.count("\n") if hidden else token)
    return "".join(kept)


def group_end(code: str, start: int, step: int = 1) -> int:
    """Return the position after the bracket that closes the one at the start."""
    opened, closed = next(pair for pair in ("()", "[]", "{}") if code[start] in pair)
    depth = 0
    for at in range(start, len(code) if step > 0 else -1, step):
        depth += {opened: 1, closed: -1}.get(code[at], 0)
        if not depth:
            return at + step
    return len(code) if step > 0 else -1


def lean_negated(code: str) -> tuple[list[range], list[range]]:
    """List what a `!` or `not` negates, first in a demand and then in the condition of an `if`."""
    demands, conditions = [], []
    for sign in re.finditer(r"(?<![\w\])?!])!(?=[(\w])|\bnot\s+(?=[(\w])", code):
        at = sign.end()
        end = group_end(code, at) if code[at] == "(" else at
        span = range(at, re.compile(r"[\w.'?]*").match(code, end).end())
        line = code[code.rfind("\n", 0, at) + 1:at]
        handled = re.search(rf"\bif\b{LEAN_CONDITION}\Z", line, re.DOTALL)
        (conditions if handled else demands).append(span)
    return demands, conditions


def lean_absent_field(code: str, at: int) -> bool:
    """Return whether the result in front of this position is only a JSON field."""
    if code[at - 1] != ")":
        return False
    text, inner = None, code[group_end(code, at - 1, -1) + 2:at - 1]
    while text != inner:
        text, inner = inner, re.sub(r"\([^()]*\)", "", inner)
    return re.fullmatch(r"\s*[\w.!\[\]]*\.getObjVal\?\s*[\w.]*\s*", inner) is not None


def lean_refused(code: str, accepts: list[str]) -> set[int]:
    """List where a test demands that `isOk`, or a function that returns it, is false."""
    demands, conditions = lean_negated(code)
    thrown = [range(*found.span(1)) for found in LEAN_THROWS.finditer(code)]
    is_false = re.compile(rf"(?:\[[^\]\n]*\]|[^\n&|=,])*==?\s*(?:some\s+)?{LEAN_FALSE}")
    names = "|".join(map(re.escape, accepts)) or r"(?!)"
    used = re.finditer(rf"\.isOk\b|(?<![\w.'])(?:{names})(?![\w'])", code)
    return {at for at, end in (use.span() for use in used)
            if is_false.match(code, end) or any(at in span for span in demands)
            or any(at in span for span in thrown) and not any(at in span for span in conditions)}


def lean_bare_refusals(source: str) -> list[int]:
    """List the lines that accept any error. The absence of a JSON field is not a refusal.

    A function of the compiler that returns an Option or a Bool has no error to name, so a test
    that demands `none` or `false` from it is not listed. A helper from another file is not seen.

    A place in a function counts once more for each further use of that function in the file. The
    first group of each form marks the place, so that two forms of one place count once.
    """
    code = lean_code(source)
    functions = list(LEAN_FUNCTION.finditer(code))
    places = {found.start(1) for form in LEAN_BARE for found in form.finditer(code)}
    accepts = [function[2] for function in functions
               if (result := LEAN_BOOL.match(function[3])) and LEAN_DROPS.search(result[1])
               and not any(function.start() <= at < function.end() for at in places)]
    places = {at for at in places | lean_refused(code, accepts) if not lean_absent_field(code, at)}
    lines = []
    for at in places:
        lines.append(at)
        holders = [function for function in functions if function.start() <= at < function.end()]
        if holders:
            lines += lean_uses(code, functions, holders[-1])[1:]
    return sorted(code.count("\n", 0, at) + 1 for at in lines)


def lean_uses(code: str, functions: list[re.Match], function: re.Match) -> list[int]:
    """List where a function is used, up to the next function with the same name."""
    end = min((other.start() for other in functions
               if other[2] == function[2] and other.start() >= function.end()), default=len(code))
    name = re.compile(rf"(?<![\w.']){re.escape(function[2])}(?![\w'])")
    return [use.start() for use in name.finditer(code, function.end(), end)]


def names_no_text(pattern: ast.expr) -> bool:
    """Return whether a constant pattern matches messages without a common word."""
    return (isinstance(pattern, ast.Constant) and isinstance(pattern.value, (str, bytes))
            and not re.search(r"[A-Za-z0-9]{3}", str(pattern.value)))


def reads(function: ast.AST, name: str, line: int, *attributes: str) -> list[ast.Attribute]:
    """List where a function uses these attributes of the value that the name has at the line.

    A use in `assertNotIn` does not count.
    """
    bound = [node.lineno for node in ast.walk(function) if isinstance(node, ast.Name)
             and isinstance(node.ctx, ast.Store) and node.id == name]
    first = max((at for at in bound if at <= line), default=0)
    last = min((at for at in bound if at > line), default=function.end_lineno)
    ignored = {id(node) for call in ast.walk(function) if is_call(call, "assertNotIn")
               for node in ast.walk(call)}
    return [node for node in ast.walk(function) if isinstance(node, ast.Attribute)
            and node.attr in attributes and isinstance(node.value, ast.Name)
            and node.value.id == name and first <= node.lineno <= last and id(node) not in ignored]


def reads_exception(function: ast.AST, block: ast.With | ast.AsyncWith, name: str) -> bool:
    """Return whether the caught exception is used after its block."""
    return any(node.lineno > block.end_lineno
               for node in reads(function, name, block.end_lineno, "exception"))


def names_output(function: ast.AST, assertion: ast.Call) -> bool:
    """Return whether an assertion names the output of the run whose exit code is tested."""
    asserted = {id(node) for call in ast.walk(function)
                if is_call(call, "assertEqual", "assertIn", "assertRegex")
                and not any(names_no_text(value) for value in call.args[:2])
                for value in call.args[:2] for node in ast.walk(value)}
    return any(id(output) in asserted for node in ast.walk(assertion)
               if isinstance(node, ast.Attribute) and node.attr == "returncode"
               and isinstance(node.value, ast.Name)
               for output in reads(function, node.value.id, assertion.lineno, "stdout", "stderr"))


def is_call(node: ast.AST, *names: str) -> bool:
    return (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
            and node.func.attr in names)


def python_bare_refusals(source: str) -> list[int]:
    """List unlabelled checks and tests accepting any exception or nonzero exit code."""
    functions = [node for node in ast.walk(ast.parse(source))
                 if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))]
    named_checks = any(function.name == "require" and len(function.args.args) >= 2
                       and function.args.args[1].arg == "reason" for function in functions)
    lines = set()
    for function in functions:
        reasons = set()
        caught = {id(item.context_expr): (block, item.optional_vars.id)
                  for block in ast.walk(function) if isinstance(block, (ast.With, ast.AsyncWith))
                  for item in block.items if isinstance(item.optional_vars, ast.Name)}
        for node in ast.walk(function):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "require":
                reason = node.args[1] if len(node.args) > 1 else next(
                    (item.value for item in node.keywords if item.arg == "reason"), None)
                if reason is None or isinstance(reason, ast.Constant) and not reason.value:
                    lines.add(node.lineno)
                elif named_checks and isinstance(reason, ast.Constant) and isinstance(reason.value, str):
                    if reason.value in reasons:
                        lines.add(node.lineno)
                    reasons.add(reason.value)
                continue
            if is_call(node, "assertRaises"):
                block = caught.get(id(node))
                bare = block is None or not reads_exception(function, *block)
            elif is_call(node, "assertRaisesRegex"):
                bare = len(node.args) > 1 and names_no_text(node.args[1])
            elif is_call(node, "assertNotEqual"):
                bare = "returncode" in ast.unparse(node) and not names_output(function, node)
            else:
                continue
            if bare:
                lines.add(node.lineno)
    return sorted(lines)


def tracked(pattern: str) -> list[str]:
    listed = subprocess.run(["git", "ls-files", "-z", pattern], cwd=ROOT, text=True, check=True,
                            capture_output=True).stdout.split("\0")
    files = [name for name in listed if name and (ROOT / name).is_file()]
    if not files:
        sys.exit(f"found no {pattern} files")
    return files


def new_refusals(found: Counter, recorded: Counter) -> list[str]:
    return [f"{name}: {found[name]} bare refusals, {recorded[name]} recorded"
            for name in sorted(found) if found[name] > recorded[name]]


def check_rust() -> tuple[Counter, Counter]:
    return check_lines("Rust", tracked("*.rs"), RECORD, rust_bare_refusals,
                       'Name the reason with refused(call, "expected text").')


def check_lines(language: str, files: list[str], record_path: Path, places_in, advice: str,
                ) -> tuple[Counter, Counter]:
    """Compare the bare refusals of these files with a record that states a reason per file."""
    lines = {name: places_in((ROOT / name).read_text()) for name in files}
    found = Counter({name: len(places) for name, places in lines.items() if places})
    record = json.loads(record_path.read_text())
    recorded = Counter({name: entry["count"] for name, entry in record.items()})
    if unexplained := [name for name, entry in record.items() if not entry["reason"].strip()]:
        sys.exit("\n".join([*unexplained, f"Each recorded {language} file needs a reason."]))
    if faults := new_refusals(found, recorded):
        places = [f"{name}:{line}" for name in sorted(found) if found[name] > recorded[name]
                  for line in lines[name]]
        sys.exit("\n".join([*faults, *places, advice]))
    if "--update" in sys.argv[1:]:
        kept = {name: {"count": found[name], "reason": record[name]["reason"]}
                for name in sorted(found)}
        record_path.write_text(json.dumps(kept, indent=1) + "\n")
        recorded = found
    return found, recorded


def check_python() -> tuple[Counter, Counter]:
    return check_lines("Python", tracked("*.py"), PYTHON_RECORD, python_bare_refusals,
                       'Give require a distinct reason and check the text with assertRaisesRegex(Error, "expected text").')


def check_lean() -> tuple[Counter, Counter]:
    tests = [name for name in tracked("*.lean") if not name.startswith("Noctium/")]
    return check_lines("Lean", tests, LEAN_RECORD, lean_bare_refusals,
                       'Name the reason with | .error message => message == "expected text".')


def main() -> None:
    for language, (found, recorded) in (("Rust", check_rust()), ("Python", check_python()),
                                           ("Lean", check_lean())):
        if found != recorded:
            sys.exit("fewer bare refusals than recorded: "
                     "run scripts/check-bare-refusals.py --update")
        print(f"{found.total()} bare {language} refusals in {len(found)} files, none new")


if __name__ == "__main__":
    main()
