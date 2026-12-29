"""Read what each planted fault must cause, and compare the answer of Lean with it."""

from collections import Counter
import json
from pathlib import Path
import re

MISMATCH = "❌️ Docstring on `#guard_msgs` does not match generated message:"


def load_checks(path, faults):
    checks = {}
    for row in path.read_text().splitlines():
        key, anchor, reason = row.split("\t")
        if not anchor or not reason or key in checks:
            raise ValueError(f"invalid detector: {row}")
        checks[key] = (anchor, reason.replace(r"\n", "\n"))
    if checks.keys() != faults.keys():
        raise ValueError(f"missing or extra detectors: {checks.keys() ^ faults.keys()}")
    return checks


def load_secondary(path, faults, checks):
    secondary = {key: {} for key in faults}
    for row in path.read_text().splitlines():
        keys, anchor, reason = row.split("\t")
        for key in keys.split(","):
            if not anchor or not reason or anchor == checks[key][0] or anchor in secondary[key]:
                raise ValueError(f"invalid secondary detector: {row}")
            secondary[key][anchor] = reason.replace(r"\n", "\n")
    return secondary


def load_silent(path, faults):
    silent = dict(row.split("\t") for row in path.read_text().splitlines())
    if unknown := silent.keys() - faults.keys():
        raise ValueError(f"no such faults: {sorted(unknown)}")
    return silent


def load_library(path, faults):
    library = {}
    for row in path.read_text().splitlines():
        key, module, anchor, step, message = row.split("\t")
        found, errors = library.setdefault(key, (Path(module), []))
        if key not in faults or found != Path(module) or not step or not message or not re.match(
                r"(?:private )?theorem \S+$", anchor):
            raise ValueError(f"invalid library detector: {row}")
        errors.append((anchor, step, message.replace(r"\n", "\n")))
    return library


def location(source, anchor):
    pattern = "^" + re.escape(anchor).replace(r"\ ", r"\s+") + r"(?=\s|$)"
    matches = list(re.finditer(pattern, source, re.M))
    if len(matches) != 1:
        raise ValueError(f"expected one check named {anchor!r}, found {len(matches)}")
    return source.count("\n", 0, matches[0].start()) + 1


def diagnostics(result, path):
    errors = []
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message["severity"] == "error":
            if message["fileName"] != path:
                raise RuntimeError(line)
            data = re.sub(rf"(?m)^(error: )?(?:{re.escape(path)}:\d+:\d+|:1:1): ", r"\1", message["data"].strip())
            data = re.sub(rf"{re.escape(path)}:\d+:\d+", path, data)
            errors.append((message["pos"]["line"], data))
    return errors


def classify(result, path, source, expected, permitted=None):
    output = result.stdout + result.stderr
    if not result.returncode:
        if path.endswith("/Field.lean") and "canonical Native encoding checks passed" not in output:
            raise RuntimeError(f"{path} does not report its checks\n{output}")
        return "pass"
    if result.returncode != 1 or expected is None:
        raise RuntimeError(f"{path} fails without a fault\n{output}")
    anchor, reason = expected
    line = location(source, anchor)
    errors = diagnostics(result, path)
    if result.stderr or not errors:
        if not errors and anchor == "def main" and result.stderr.strip() == "uncaught exception: " + reason:
            return reason
        raise RuntimeError(f"{path} fails outside its checks\n{output}")
    lines = source.splitlines()
    found = False
    allowed = {line: reason}
    for site, text in (permitted or {}).items():
        number = location(source, site)
        if number in allowed:
            raise ValueError(f"duplicate detector at {path}:{number}")
        allowed[number] = text
    reported = Counter()
    actual_errors = Counter()
    for number, message in errors:
        command = lines[number - 1]
        if anchor.startswith("theorem "):
            owner = next((text for text in reversed(lines[:number]) if text and not text[0].isspace()), "")
            if not owner.startswith(anchor + " ") or not " ".join(message.split()).startswith(reason):
                raise RuntimeError(f"{path}:{number} is not {anchor} ({reason})\n{output}")
            found = True
            continue
        if (command.startswith("#guard ") and message.startswith("Expression\n")
                and message.endswith("\ndid not evaluate to `true`")):
            actual = "false"
        elif command.startswith("#guard_msgs") and message.startswith(MISMATCH):
            actual = message.removeprefix(MISMATCH).strip() or "accepted"
            if actual.startswith("error: "):
                reported[actual.removeprefix("error: ")] += 1
        elif command.startswith("run_meta ") and number in allowed:
            actual = message
        else:
            actual_errors[message] += 1
            continue
        if allowed.pop(number, None) != actual:
            raise RuntimeError(f"unexpected failure at {path}:{number}: {actual}\n{output}")
        if number == line:
            found = True
    if reported != actual_errors:
        raise RuntimeError(f"{path} has errors that no check reports\n{output}")
    if not found:
        raise RuntimeError(f"{path}: expected {anchor} ({reason})\n{output}")
    return f"{path}:{line} {anchor} ({reason})".replace("\n", " ").replace("|", "∣")


def library_stop(key, failures, library):
    if not failures:
        raise RuntimeError(f"{library[key][0]} accepts the fault")
    recorded, expected = library.get(key, (None, []))
    output = "\n".join(f"{module} stops the fault\n{result.stdout + result.stderr}"
                       for module, result in failures.items())
    if [*failures] != [recorded]:
        raise RuntimeError(output)
    result = failures[recorded]
    if result.returncode != 1 or result.stderr:
        raise RuntimeError(output)
    path = str(recorded.with_suffix(".lean"))
    lines = Path(path).read_text().splitlines()
    actual = []
    for number, message in diagnostics(result, path):
        owner = next((text for text in reversed(lines[:number]) if text and not text[0].isspace()), "")
        anchor = re.match(r"(?:private )?theorem \S+|", owner)[0]
        actual.append((anchor, lines[number - 1].strip(), re.sub(r"\?m\.\d+", "?m", message)))
    if Counter(actual) != Counter(expected):
        raise RuntimeError(output)
    anchor, _, message = expected[0]
    return f"{path} {anchor} ({message.splitlines()[0]})".replace("|", "∣")
