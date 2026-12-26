"""Record the six native SDK readbacks and compare a complete set with the current records."""
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
RUN = runpy.run_path(str(HERE.parent / "run_identity.py"))
COMPILER = RUN["IDENTITY"]
read, digest, render = RUN["read"], RUN["digest"], RUN["render"]
changed_sources, head = RUN["changed_sources"], RUN["head"]
TARGET = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
SCHEMA = 2
IDENTITY = ("commit", "compilerDigest", "targetProfile")
UNCOMMITTED = "uncommitted"
CONSTRUCTOR = "sdk-constructor-readback.json"
INSPECT = "sdk-inspect-readback.json"
CLIENT = {
    "package.json": "1239d4d885dcad42201a27ed9324f8f0f760b78700d8db9ced39a511cffe7eae",
    "node_modules/@noctium/sdk/package.json":
        "d847535b5fe9250b0fcb1954f097d7a9c653e0570e16b9ded1b213038a09d4af",
    "node_modules/@noctium/sdk/dist/index.js":
        "0d9a93b67ed8037988ae1c320c23a9a028ccb1bb4db83ee73c11c478512bde09",
    "node_modules/@noctium/sdk/dist/binding.js":
        "4820a2ac3d6c07981fc7d1e5d2e3f9db411d7204e5894b1862b1d58f5bb688cc",
}


def row_error(actual, row, text):
    """Tell a file that ends early from a row with another value."""
    return ValueError(f"incomplete run: {text}" if len(actual) < len(row) else text)


def passed(log, cases):
    """Require one passed line for each native test in the log of the run."""
    lines = log.read_text().splitlines()
    for case in cases:
        if lines.count(f"test {case} ... ok") != 1:
            raise ValueError(f"incomplete run: {log} has no passed test {case}")


def target_profile(root):
    raw = (root / TARGET).read_bytes()
    return {"name": json.loads(raw)["name"], "sha256": hashlib.sha256(raw).hexdigest()}


def identity(root):
    """Name the commit, compiler and target of this checkout."""
    compiler = (UNCOMMITTED if changed_sources(root, *COMPILER["SOURCES"])
                else COMPILER["compiler_digest"](root, "HEAD"))
    return {"commit": UNCOMMITTED if changed_sources(root) else head(root),
            "compilerDigest": compiler, "targetProfile": target_profile(root)}


def committed_identity(root):
    """Name the commit, compiler and target of this checkout. Refuse uncommitted sources."""
    commit = RUN["committed_head"](root)
    return {**identity(root), "commit": commit}


def run_identity(path, report, root):
    """Return what a committed record says about its run. Refuse a missing or malformed value."""
    missing = [key for key in IDENTITY if key not in report]
    if missing:
        raise ValueError(f"old record format: {path} does not name its {', '.join(missing)}")
    RUN["check_commit"](path, report)
    compiler = report["compilerDigest"]
    if type(compiler) is not str or not re.fullmatch("[0-9a-f]{64}", compiler):
        raise ValueError(f"no compilerDigest: {path} names {compiler}")
    target = target_profile(root)
    if report["targetProfile"] != target:
        raise ValueError(f"old target: {path} names {report['targetProfile']}, expected {target}")
    return {key: report[key] for key in IDENTITY}


def record(path, manifest, root, body):
    """Write one new record beside the rows of its run."""
    profile = json.loads(manifest.read_bytes())["targetProfile"]
    if profile != json.loads((root / TARGET).read_bytes()):
        raise ValueError(f"old target: {manifest} names {profile['name']}")
    path.parent.mkdir(exist_ok=True)
    with path.open("xb") as stream:
        stream.write(render({"schemaVersion": SCHEMA, **identity(root), **body}))


def parse(path, count, root):
    """Read one record. Refuse another format or target and a run that did not cover every value."""
    raw = read(path)
    report = json.loads(raw)
    schema = report.get("schemaVersion")
    if schema != SCHEMA or any(key not in report for key in IDENTITY):
        raise ValueError(f"old record format: {path} has version {schema}, expected {SCHEMA}")
    target = target_profile(root)
    if report["targetProfile"] != target:
        raise ValueError(f"old target: {path} names {report['targetProfile']}, expected {target}")
    if report.get("count") != count:
        raise ValueError(f"incomplete run: {path} covers {report.get('count')} of {count} values")
    if raw != render(report):
        raise ValueError(f"unexpected bytes: {path} is not in the form that the native run writes")
    return report


def retained(path, spec, root):
    """Read a committed record. It must have the reviewed digest and name its commit."""
    report = parse(path, spec["COUNT"], root)
    if digest(path) != spec["READBACK"]:
        raise ValueError(f"changed value: {path} differs from reviewed evidence")
    run_identity(path, report, root)
    return report


def same_compiler(path, report, compiler):
    if report["compilerDigest"] != compiler:
        raise ValueError(f"wrong compiler digest: {path} names {report['compilerDigest']}, "
                         f"this checkout has {compiler}")


def same_values(path, actual, expected):
    """Compare two records by field. Each names its own commit and its own constructor record."""
    RUN["same_values"](path, actual, expected, ("commit", "constructorReadbackSha256"))


def repeated(path, current, root):
    """Compare the record of a new run with the current one. Only the commit may differ."""
    run_identity(path, json.loads(read(path)), root)
    RUN["repeated"](path, current)


def linked(directory, name, report):
    """Require the inspection record, and no other, to name the constructor record beside it."""
    field = "constructorReadbackSha256"
    if (field in report) != (name == INSPECT):
        raise ValueError(f"changed value: {directory / name} has a missing or unexpected {field}")
    if name == INSPECT and report[field] != digest(directory / CONSTRUCTOR):
        raise ValueError(f"changed value: {directory / name} names another constructor record")


def inventory(directory, specs):
    """Require exactly the six named records in a directory."""
    expected = {Path(spec["RUNTIME"]).name for spec in specs}
    actual = {path.name for path in directory.glob("sdk-*-readback.json")}
    if actual != expected:
        missing = ", ".join(sorted(expected - actual)) or "none"
        unexpected = ", ".join(sorted(actual - expected)) or "none"
        raise ValueError(
            f"wrong SDK readback inventory (missing {missing}, unexpected {unexpected})")


def check_commits(reports, root):
    """Require the records of one run, made at the commit that is checked out now."""
    commits = {report["commit"] for report in reports}
    allowed = {head(root)} | ({UNCOMMITTED} if changed_sources(root) else set())
    if len(commits) != 1 or not commits <= allowed:
        raise ValueError(f"another commit: the readbacks name {', '.join(sorted(commits))}, "
                         f"this checkout is at {head(root)}")


def check(directory, specs, root, *, live):
    """Compare a complete set with the current records. This never writes."""
    inventory(directory, specs)
    compiler = identity(root)["compilerDigest"]
    reports = []
    for spec in specs:
        current, path = root / spec["RUNTIME"], directory / Path(spec["RUNTIME"]).name
        actual = parse(path, spec["COUNT"], root)
        same_compiler(path, actual, compiler)
        linked(directory, path.name, actual)
        expected = retained(current, spec, root)
        same_compiler(current, expected, compiler)
        linked(current.parent, current.name, expected)
        same_values(path, actual, expected)
        reports.append(actual)
    if live:
        check_commits(reports, root)
    return {path.name: report for path, report in
            zip((Path(spec["RUNTIME"]) for spec in specs), reports, strict=True)}
