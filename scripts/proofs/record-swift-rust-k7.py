"""Record one run of replay-swift-rust-k7.sh with its commit, compiler digest and target.

  record-swift-rust-k7.py begin RUN_DIRECTORY RECORD
  record-swift-rust-k7.py finish RUN_DIRECTORY RECORD

`begin` refuses uncommitted changes, an old compiler build and a bundle of another compiler or
target. `finish` reads the outputs of the run, and refuses when the checkout or the bundle has
changed since `begin`. It writes RECORD only after every check.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from scalar_source import SCALAR, scalar_source

CURRENT = runpy.run_path(str(ROOT / "scripts/midnight_targets.py"))["CURRENT"]
COMMITTED_COMPILER = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))[
    "committed_compiler"]
REPLAY = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
ReplayError, WRITE = REPLAY["ReplayError"], REPLAY["write_json"]
PROFILE, TARGET = CURRENT.name, CURRENT.profile_path
CORPUS = "tests/fixtures/k7-rust-swift-corpus.json"
SOURCE = f"{SCALAR.source}:{SCALAR.name}"
RUST_CASE = "packaged_swift_and_rust_verify_one_scalar_witness_statement"
ARCHIVE = "CNoctium.xcframework/macos-arm64/libnoctium_runtime.a"
PASSED = re.compile(r"Test Case '(-\[[^']+\])' passed")
ROLES = {"circuit": "circuitSha256", "plan": "planSha256",
         "witnessControl": "witnessControlSha256", "verifierKey": "verifierKeySha256"}
REJECTED = ("rustStaleReplyRejected", "hostReportedStaleReplyRejected", "crossedReplyRejected",
            "mismatchedBundleRejected", "crossedStatementRejected")
LIMITS = ("One scalar source entrypoint, one bundle and one public input corpus on macOS ARM64. "
          "Independent proof randomness changes the first two statement commitments. The run uses "
          "no node, and it does not establish full ABI equivalence or other hosts.")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def revision(record):
    """Return HEAD, refusing every local change except the record itself."""
    record = record.resolve()
    own = (str(record.relative_to(ROOT)),) if record.is_relative_to(ROOT) else ()
    return REPLAY["committed_revision"](own)


def bundle_identity(bundle, compiler_digest):
    """Measure the bundle, refusing a changed file and another compiler or target."""
    manifest = json.loads((bundle / "manifest.json").read_bytes())
    entries = {item["role"]: item for item in manifest["entries"]}
    for item in entries.values():
        if digest(bundle / item["path"]) != item["sha256"]:
            raise ReplayError(f"the bundle file {item['path']} differs from its manifest")
    if manifest["profile"] != PROFILE or entries["profile"]["sha256"] != digest(ROOT / TARGET):
        raise ReplayError(f"the bundle is not for the target {TARGET}")
    built = manifest["compiler"]["sourceDigest"]
    if built != compiler_digest:
        raise ReplayError(f"compiler {built} made the bundle, this checkout is {compiler_digest}")
    return {"bundleManifestSha256": digest(bundle / "manifest.json"),
            "sourceSha256": scalar_source(ROOT, bundle),
            **{name: entries[role]["sha256"] for role, name in ROLES.items()}}


def identity(run, record):
    """Name the commit, the compiler, the target and the input files of the run."""
    commit = revision(record)
    compiler = COMMITTED_COMPILER(ROOT)
    return {"commit": commit, "compilerDigest": compiler.digest,
            "target": {"profile": PROFILE, "sha256": digest(ROOT / TARGET)},
            "corpusSha256": digest(ROOT / CORPUS),
            "proofParametersSha256": digest(run / "fixture/srs"),
            **bundle_identity(run / "fixture/bundle", compiler.digest)}


def statement(run, measured):
    """Return the one public report of the Rust case after comparing it with the inputs."""
    log = (run / "rust.log").read_text()
    lines = [json.loads(line) for line in log.splitlines() if line.startswith("{")]
    if len(lines) != 1 or f"test {RUST_CASE} ... ok" not in log.splitlines():
        raise ReplayError(f"expected one passing {RUST_CASE} with one report")
    [report] = lines
    for name in ("bundleManifestSha256", "proofParametersSha256"):
        if report[name] != measured[name]:
            raise ReplayError(f"the Rust report names another {name}")
    intent = json.loads((run / "statement.json").read_bytes())["intent"]
    if report["swiftIntentSha256"] != intent["publicIntentSha256"]:
        raise ReplayError("the Rust report names another Swift intent")
    accepted = [name for name in REJECTED if report[name] is not True]
    if accepted:
        raise ReplayError(f"the Rust report has no refusal for {', '.join(accepted)}")
    return report


def swift_cases(run):
    """Return the Swift cases that both runs started and passed."""
    cases = []
    for mode in ("proof", "transaction"):
        passed = PASSED.findall((run / f"{mode}.log").read_text())
        if not passed:
            raise ReplayError(f"no Swift case passed in {mode}.log")
        cases += passed
    return sorted(cases)


def tool(*command):
    return subprocess.run(command, check=True, capture_output=True, text=True).stdout.strip()


def begin(run, record):
    WRITE(run / "identity.json", identity(run, record))


def finish(run, record):
    measured = identity(run, record)
    before = json.loads((run / "identity.json").read_bytes())
    changed = sorted(name for name in measured if measured[name] != before[name])
    if changed:
        raise ReplayError(f"the run began with another {', '.join(changed)}")
    WRITE(record, {
        "schemaVersion": 2, "issue": 1658, "source": SOURCE, **measured,
        "hosts": {"rust": tool("rustc", "+1.100.0", "--version"),
                  "swift": tool("swift", "--version").splitlines()[0],
                  "xcode": " ".join(tool("xcodebuild", "-version").splitlines())},
        "swiftArchiveSha256": {mode: digest(run / mode / ARCHIVE)
                               for mode in ("proof", "transaction")},
        "swiftCases": swift_cases(run), "rustCase": RUST_CASE,
        "result": statement(run, measured), "limits": LIMITS})


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("step", choices=("begin", "finish"))
    parser.add_argument("run", type=Path)
    parser.add_argument("record", type=Path)
    arguments = parser.parse_args()
    {"begin": begin, "finish": finish}[arguments.step](arguments.run, arguments.record)


if __name__ == "__main__":
    try:
        main()
    except (ReplayError, ValueError) as error:
        sys.exit(str(error))
