from collections import Counter
from pathlib import Path
import re

source = Path("Noctium/Authoring.lean").read_text()
lower = source.split("private partial def lowerExpr ", 1)[1].split(
    'throwErrorAt stx "unsupported readable witness expression"', 1
)[0]
REFUSED = ("inverse", "typed", "commit", "outputNonce", "indexedNonce", "burnKey",
           "copyValue", "assumeFreshOpening", "tupleAt", "publicAddress", "foreignOperator")
readers = [line for path in sorted(Path("Noctium/Frontend/Surface").glob("*.lean"))
           for line in path.read_text().replace("=>\n", "=>").splitlines()
           if (form := re.search(r"=> *(?:some \(?|\(Control)?\.(\w+)", line)) and form[1] not in REFUSED]
cases = "\n".join(line for line in [*lower.splitlines(), *readers] if line.startswith("  | `"))
patterns = re.findall(r"`\(nlexpr\| (.*?)\)(?=\s*(?:=>|\||$))", cases, re.M)


if cases.count("`(nlexpr|") != len(patterns):
    raise SystemExit("unrecognized lowerExpr pattern")


def example(pattern):
    probe = 'assert(disclose(flag), "flag", x)'
    replacements = {
        "$fields,*": f"item := {probe}",
        "$steps:noctium_callback_step*": f'let temp := {probe} assert flag, "flag"',
        "$parameters:ident*": "arg",
    }
    for token, value in replacements.items():
        pattern = pattern.replace(token, value)
    return re.sub(
        r"\$\w+(?::(\w+))?(?:,\*)?",
        lambda match: {
            "num": "1", "str": '"message"', "ident": "item", "nltype": "Native", "nlorder": "<",
            "nlexpr": probe, None: probe,
        }[match[1]],
        pattern,
    )


expected = Counter(map(example, patterns))
tests = Path("tests/DisclosureReport.lean").read_text()
covered = Counter(re.findall(r"^#report_form (.+)$", tests, re.M))
if not expected or expected != covered:
    raise SystemExit(f"missing {expected - covered}, unexpected {covered - expected}")
print(f"disclosure report covers {sum(expected.values())} lowerExpr patterns")
