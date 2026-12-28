#!/usr/bin/env python3
"""Replay the recorded checks behind the 220 native rows on the current checkout.

  replay-native-220.py run [--budget SECONDS]     replay every check, resuming earlier work
  replay-native-220.py run --changed FILE ...     replay only rows affected by these files
  replay-native-220.py status                     count row states, checks and time spent
  replay-native-220.py rebind [--budget SECONDS]  replay, then record hashes for passing rows
  replay-native-220.py rebind --reviews FILE      the same, and accept the open rows of FILE
  replay-native-220.py committed [--update]       compare committed compiler output that the
                                                  checks read with fresh output, or replace it
  replay-native-220.py bundles [--update]         compare the plan, circuit and verifier key
                                                  of every test bundle with the recorded
                                                  digests, or record them

Row commands run as written. Shims for lake and cargo record every compiler output and
test outcome by the content of its inputs, so a command shared by several rows runs once
and an interrupted run resumes. Exit status 75 means the time budget ran out, and 76 that
less than --min-free disk space is left.
"""
import argparse
import contextlib
import copy
import csv
from collections import Counter, defaultdict
import functools
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from cargo_target import check_runtime_profile
from code_rules.sources import generated_binding
from midnight_targets import CURRENT
from paused_hosts import active, paused
import native_220_receipts as receipts

ROOT = Path(os.environ.get("NATIVE220_ROOT", Path(__file__).resolve().parents[1]))
STATE = Path(os.environ.get("NATIVE220_STATE", ROOT / "build/native-220"))
DOWNLOADS = STATE
COMPILER = ROOT / ".lake/build/bin/noctium"
committed_compiler = runpy.run_path(
    str(Path(__file__).with_name("compiler_identity.py")))["committed_compiler"]
PUBLISHED = runpy.run_path(str(Path(__file__).with_name("zkir") / "published_tool.py"))
LIBRARY = ROOT / ".lake/build/lib/lean"
PROFILE = CURRENT.profile_path
REVIEW_FIELDS = ("id", "commit", "reader", "success", "boundary", "requiredWork")
RECIPES = ROOT / "docs/compatibility/native-220-recipes.json"
SUITES = ROOT / "docs/compatibility/runtime-suites.json"
BUNDLE_DIGESTS = ROOT / "docs/compatibility/key-bundle-digests.json"
COMPACT_FLAGS = ["--feature-ledger-10", "--skip-zk"]
TABLE = ROOT / "docs/compatibility/native-220.json"
REJECTIONS = ROOT / "tests/lean-expected-failures.json"
MANIFEST = "runtime/Cargo.toml"
TARGET = "runtime/target"
MACHINE_VARIABLES = ("NOCTIUM_CHECKOUT", "NOCTIUM_DEFAULT_CARGO_TARGET")
STATUS = ROOT / "docs/compatibility/native-220-replay.json"
WITHDRAWALS = "scripts/code_rules/withdrawn-rows.json"
GATE = runpy.run_path(str(Path(__file__).with_name("check-native-220.py")))
OUT_OF_TIME = 75
OUT_OF_SPACE = 76
BUILD_OPTIONS = ["--manifest-path", MANIFEST, "--locked"]
LOCALNET = ["--features", "localnet"]
BUILD_BATCH = 8
LEAN_ERROR = re.compile(r"^\S+:\d+:\d+: error(?:\([\w.]+\))?: (.*)$", re.M)
COMPILER_OUTPUT = re.compile(
    r"noctium\.json|[^/]+\.(?:zkir|impact\.json|witness\.json|control\.json|specialization\.json|"
    r"observations\.json)")
RECORDER = ROOT / "scripts/record_opens.c"
NOT_RUN = "NOT RUN "
HARNESS_VALUES = ("--skip", "--test-threads", "--color", "--format", "--logfile")
TEST_LINE = re.compile(r"^test (\S+)(?: - should panic)? \.\.\. (ok|FAILED)$", re.M)


class ReplayError(Exception):
    """A check that failed or could not run."""


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def digest_json(value):
    return sha256(json.dumps(value, sort_keys=True).encode())


def digest_path(path):
    """Digest a file, or every relative path and file below a directory."""
    digest = tree_digest(path)
    if digest is None:
        raise ReplayError(f"{path} is missing or holds no file")
    return digest


def tree_digest(path):
    """Digest what a path holds, or return None when it holds no file."""
    path = Path(path)
    if path.is_file():
        return sha256(path.read_bytes())
    entries = [[str(p.relative_to(path)), sha256(p.read_bytes())]
               for p in sorted(path.rglob("*")) if p.is_file()]
    return digest_json(entries) if entries else None


def is_stored(path, digest):
    """Whether a directory still holds the output of an earlier step."""
    return digest is not None and tree_digest(path) == digest


def is_pinned(path, item, platform=sys.platform):
    """Whether an external input, and the program that a script starts, have their pinned digests."""
    if tree_digest(path) != item["sha256"]:
        return False
    if "starts" not in item:
        return True
    program = path.resolve().with_name(item["starts"]["file"])
    return program.is_file() and digest_path(program) == item["starts"]["sha256"].get(platform)


def pinned_folders(checkout):
    return (DOWNLOADS, ROOT / "build", checkout / "build/native-220", checkout / "build",
            checkout / TARGET)


def find_pinned(item, checkout):
    """Locate one pinned file in this checkout or in the one that shares its downloads."""
    bases = pinned_folders(checkout)
    return next((base / item["path"] for base in bases if is_pinned(base / item["path"], item)),
                None)


def unchanged(files):
    """Whether each repository file still has the content that a program found."""
    return all(receipts.digest_content(ROOT / name) == digest for name, digest in files.items())


def digest_files(paths):
    return digest_json([[str(p.relative_to(ROOT)), digest_path(p)] for p in sorted(set(paths))])


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    scratch = path.with_suffix(f".{os.getpid()}.tmp")
    scratch.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    scratch.replace(path)


def write_table_summary(rows):
    path = ROOT / "docs/compatibility/native-220.md"
    if not path.is_file():
        return
    counts = Counter(row["status"] for row in rows)
    GATE["write_summary"]({status: counts[status] for status in GATE["STATUSES"]}, path)


def clear_completed_withdrawals(rows, revision, path=None):
    path = path or ROOT / WITHDRAWALS
    if not path.is_file():
        return
    manifest = json.loads(path.read_bytes())
    indexed = {row["id"]: row for row in rows}
    removed = False
    for key in [*manifest["rows"], *manifest.get("domainWithdrawals", {})]:
        row = indexed.get(key)
        result = row.get("result", {}) if row else {}
        if (row and row.get("status") == "accepted" and result.get("revision") == revision
                and result.get("subjectSha256") == GATE["subject"](row)):
            group = "rows" if key in manifest["rows"] else "domainWithdrawals"
            prior = manifest[group].pop(key)
            if group == "rows":
                manifest.setdefault("resolved", {})[key] = prior
            removed = True
    for key in list(manifest.get("corrections", {})):
        row = indexed.get(key, {})
        if row.get("status") != "accepted":
            continue
        result = row.get("result") or {}
        review = result.get("acceptance") or {}
        if (result.get("revision") != revision or result.get("subjectSha256") != GATE["subject"](row)
                or review.get("commit") != revision or not review.get("reader", "").strip()):
            raise ReplayError(f"{key} needs a new reader before removing its correction")
        del manifest["corrections"][key]
        removed = True
    if removed:
        write_json(path, manifest)


def compiler_files():
    return {*(ROOT / "Noctium").rglob("*.lean"), *ROOT.glob("*.lean"),
            *(ROOT / "profiles").glob("*.json"),
            ROOT / "lean-toolchain", ROOT / "lake-manifest.json"}


def compiler_digest():
    """Bind every compiler source, the toolchain and the targets."""
    return digest_files(compiler_files())


def replay_cache_digest():
    """Invalidate local script, command and assembly caches for any possible workspace input."""
    files = {p for p in (ROOT / "runtime").rglob("*") if p.is_file()
             and "target" not in p.relative_to(ROOT).parts}
    files |= repository_reads(p for p in files if p.suffix == ".rs")
    return digest_files({p for p in files if not paused(str(p.relative_to(ROOT)))})


@functools.cache
def lean_closure(source):
    """Return a Lean file and the test or example modules it imports, including siblings."""
    pending, found = [ROOT / source], set()
    while pending:
        path = pending.pop()
        if path in found:
            continue
        found.add(path)
        for module in re.findall(r"^(?:public )?import ((?:tests|examples|proofs)\.\S+)",
                                 path.read_text(), re.M):
            pending.append(ROOT / (module.replace(".", "/") + ".lean"))
        pending += siblings(path)
    return found


def siblings(path):
    """Find modules in the same directory that a file imports by bare name."""
    names = re.findall(r"^import (\w+)$", path.read_text(), re.M)
    return [p for name in names if (p := path.parent / f"{name}.lean").is_file()]


def command_reads(command):
    """Find the files that a recorded command names, with what each of them reads in turn."""
    pending = [p for w in re.split(r"[\s=]", command) if (p := ROOT / w.strip('"')).is_file()]
    found = set()
    while pending:
        path = pending.pop()
        if path not in found:
            found.add(path)
            pending += file_reads(path)
    return found


def file_reads(path):
    """Find the repository files that a Lean file, a shell script or a program names."""
    if path.suffix == ".lean":
        return lean_closure(path.relative_to(ROOT))
    if path.suffix == ".sh":
        return shell_reads(path)
    return repository_reads([path]) if path.suffix in {".py", ".mjs"} else frozenset()


@functools.cache
def shell_reads(script):
    """Find the repository files that a shell script names, quoted or not.

    A variable stands for its literal value when the script assigns one, else for any text.
    """
    text = script.read_text()
    values = dict(re.findall(r"^\s*(\w+)=([\w./-]+)$", text, re.M))
    text = re.sub(r"\$\{?(\w+)\}?", lambda name: values.get(name[1], "*"), text)
    words = {re.sub(r"^(?:\.{1,2}/|\*/|/)+", "", w) for w in re.split(r"[\s\"'=()<>;|&,:]+", text)}
    return frozenset(p for w in words if "/" in w and not w.startswith((".", "*"))
                     for p in ROOT.glob(w) if p.is_file())


def script_reads(recipe):
    """Find the files behind a script check, including any that its recipe lists as patterns."""
    listed = {p for name in recipe.get("reads", []) for p in ROOT.glob(name) if p.is_file()}
    return command_reads(recipe["command"]) | listed


def compact_reads(part):
    """Find the harness and contracts behind one Compact observation."""
    harness = ROOT / "tests/compact" / part["compact"]
    reads = {harness, *repository_reads([harness])}
    for name in re.findall(r"[\w./-]+\.(?:compact|mjs|json)", harness.read_text()):
        reads |= {p for p in ((harness.parent / name).resolve(), ROOT / name) if p.is_file()}
    if "contract" in part:
        reads.add(harness.parent / part["contract"])
    return reads


def recipe_reads(value):
    """Find the repository files behind every input that a recipe names."""
    if isinstance(value, str):
        return command_reads(value)
    if isinstance(value, dict):
        found = compact_reads(value) if "compact" in value else set()
        found |= script_reads(value) if "reads" in value else set()
        return found.union(*map(recipe_reads, value.values()))
    return set().union(*map(recipe_reads, value)) if isinstance(value, list) else set()


def repository_reads(sources):
    """Find repository files that test code names in string literals and may read at run time."""
    return set().union(*map(literal_reads, sources))


@functools.cache
def literal_reads(source):
    pattern = r'"([^"\n]*(?:docs|tests|scripts|profiles|sdk|examples)/[^"\n]*)"'
    literals = re.findall(pattern, source.read_text(errors="replace"))
    return frozenset().union(*map(literal_files, set(literals)))


@functools.cache
def literal_files(literal):
    name = re.sub(r"\{[^}]*\}", "*", re.sub(r"^(?:\.\./)+", "", literal))
    if name.startswith("/") or " " in name:
        return frozenset()
    return frozenset(p for base in (ROOT, ROOT / "runtime") for p in base.glob(name) if p.is_file())


@functools.cache
def committed_artifacts(source):
    """Find the committed circuits and plans of the native target that a Rust test names.

    An include macro resolves its path beside the source. A path read at run time starts at the
    runtime crate or the repository root, and can name a directory. A test that includes an
    artifact which this search cannot find is an error, so that a new way to write the path
    cannot skip the comparison.
    """
    text, found = source.read_text(errors="replace"), set()
    for literal in set(re.findall(r'"([^"\n]*(?:[Ff]ixtures|zkir321)/[^"\n]*)"', text)):
        name = re.sub(r"\{[^}]*\}", "*", re.sub(r"^\{[^}]*\}/|^(?:\.\./)+|^/", "", literal))
        for base in (source.parent, source.parent.parent, ROOT, ROOT / "runtime"):
            for path in base.glob(name.rstrip("/")):
                found |= set(path.iterdir() if path.is_dir() else [path])
    found = {p for p in found if COMPILER_OUTPUT.fullmatch(p.name) or p.name == "plan.json" or generated_binding(p)}
    included = re.findall(r"include_(?:bytes|str)!\s*\(([^;]*?\.(?:zkir|impact\.json))\"", text)
    if included and not found:
        raise ReplayError(f"{source.name} includes artifacts that the replay cannot find")
    return sorted(p for p in found
                  if not {"320", "330"} & set(p.parts) and "-320." not in p.name)


def artifact_sources(target, function):
    """List the sources that can name the artifacts of one test, with the shared helpers."""
    pattern = re.compile(rf"\bfn {function}\b")
    found = [p for p in test_sources(target) if pattern.search(p.read_text())]
    if target != "--lib" and any("mod common;" in p.read_text() for p in found):
        found.append(ROOT / "runtime/tests/common/mod.rs")
    return found


def committed_origins(known):
    """Map every file that the committed recipes name to its origin.

    A recipe names one file, or a directory and its `files`. An origin is a contract `source`, a
    Lean `program` that writes the file, a `compact` contract with the `sha256` of its circuit, or
    the `reason` and `sha256` of a file without any of them.
    """
    origins = {}
    for place, origin in known.items():
        for name in origin.get("files", ["."]):
            path = ROOT / place / name
            if path in origins:
                raise ReplayError(f"two recipes name {path.relative_to(ROOT)}")
            origins[path] = origin
    return origins


def origin_sources(origins):
    """Lean files behind the committed files that have one."""
    return {origin[kind] for origin in origins.values() for kind in ("source", "program")
            if kind in origin}


def origin_output(origin):
    """Emit the current output behind a committed file."""
    if "program" in origin:
        step, output = run_generator(origin["program"])
    else:
        step, output = emit(origin["source"], origin["roles"], origin.get("bindings"))
    if not step["ok"]:
        raise ReplayError(f"{step['source']} did not compile; see {step['log']}")
    return step, output


def compact_circuit(compiler, origin):
    """Compile one circuit of a Compact contract and return its digest."""
    with tempfile.TemporaryDirectory() as output:
        result = subprocess.run([compiler, *COMPACT_FLAGS, str(ROOT / origin["compact"]), output],
                                capture_output=True, text=True, check=False)
        if result.returncode:
            raise ReplayError(f"{origin['compact']} did not compile: {result.stderr}")
        return digest_path(Path(output) / "zkir" / origin["as"])


def compare_artifacts(origins, compactc=None):
    """Compare committed files with fresh compiler output, and exceptions with their digests.

    Return the number of files compared with output, and each file that is missing or differs. It
    maps to the fresh file, or to None for an exception.
    """
    compared, stale = 0, {}
    for path, origin in origins.items():
        fresh, expected = None, origin.get("sha256")
        if "compact" in origin:
            if compactc is None:
                raise ReplayError(f"{path.relative_to(ROOT)} needs the pinned Compact compiler. "
                                  "Run python3 scripts/compact_tools.py --install")
            compared += 1
            if compact_circuit(compactc, origin) != expected:
                expected = None
        elif "reason" not in origin:
            step, output = origin_output(origin)
            fresh = output / origin.get("as", path.name)
            expected = step["files"].get(str(fresh.relative_to(output)))
            compared += 1
        if not path.is_file() or expected is None or digest_path(path) != expected:
            stale[path] = fresh
    return compared, stale


# Step results. The shims run in child processes and share this content-keyed store.

def step_path(key):
    return STATE / "steps" / f"{key}.json"


def load_step(key):
    path = step_path(key)
    return json.loads(path.read_text()) if path.is_file() else None


def record_step(key, step):
    write_json(step_path(key), step)
    return step


def note_step(key):
    journal = os.environ.get("NATIVE220_JOURNAL")
    if journal:
        with open(journal, "a") as handle:
            handle.write(key + "\n")


def run_logged(command, log, **options):
    started = time.monotonic()
    log.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, errors="replace", check=False, **options)
    log.write_text(result.stdout)
    return result.returncode, result.stdout, round(time.monotonic() - started, 1)


def shared_digest():
    return os.environ.get("NATIVE220_COMPILER") or built_compiler()


def built_compiler():
    """Bind the compiler sources and the program that was last built from them."""
    return digest_json([compiler_digest(), digest_path(COMPILER)])


@functools.cache
def library_modules(source):
    """List the library modules that a Lean file imports, directly or through others."""
    pending, found = set(lean_closure(source)), set()
    while pending:
        text = pending.pop().read_text()
        for module in re.findall(r"^import (Noctium(?:\.\S+)?)$", text, re.M):
            if module not in found:
                found.add(module)
                pending.add(ROOT / (module.replace(".", "/") + ".lean"))
    return sorted(found)


def library_digest(source):
    """Bind the compiled modules behind a Lean file. An older build gives another digest."""
    digests = []
    for module in library_modules(source):
        built = LIBRARY / (module.replace(".", "/") + ".olean.hash")
        if not built.is_file():
            raise ReplayError(f"{source} imports {module}, which is not built")
        digests.append([module, built.read_text()])
    return digest_json(digests)


@contextlib.contextmanager
def lean_command(source):
    """Build the sibling modules of a source and yield a command prefix that can import them."""
    with tempfile.TemporaryDirectory(dir=STATE, prefix="modules-") as modules:
        for module in siblings(ROOT / source):
            # Emitted source spans keep this path, so it must not depend on the checkout.
            subprocess.run([real_tool("lake"), "env", "lean", "-o",
                            f"{modules}/{module.stem}.olean", str(module.relative_to(ROOT))],
                           cwd=ROOT, check=True, capture_output=True)
        script = 'LEAN_PATH="$1:$LEAN_PATH" && shift && exec "$@"'
        yield [real_tool("lake"), "env", "sh", "-c", script, "sh", modules]


def lean_check(source):
    key = digest_json(["lean", shared_digest(), library_digest(source),
                       digest_files(lean_closure(source))])
    step = load_step(key)
    if step is None or step["code"]:
        log = STATE / "logs" / f"{key}.log"
        with lean_command(source) as command:
            code, _, seconds = run_logged([*command, "lean", source], log, cwd=ROOT)
        step = record_step(key, {"kind": "lean", "source": source, "ok": code == 0, "code": code,
                                 "seconds": seconds, "log": str(log.relative_to(STATE))})
    note_step(key)
    return step


def build_compiler(sources):
    """Build the compiler and every library module behind these Lean files."""
    modules = {"Noctium.Cli"}.union(*map(library_modules, sources))
    code, output, _ = run_logged(
        [real_tool("lake"), "build", "noctium", *(f"+{module}" for module in sorted(modules))],
        STATE / "logs/lake-build.log", cwd=ROOT)
    if code:
        raise ReplayError(f"lake build failed:\n{output[-2000:]}")
    os.environ["NATIVE220_COMPILER"] = built_compiler()


def emit(source, roles, bindings=None):
    """Compile one Lean source with the current compiler and keep the exact output bytes."""
    flags = [flag for role in sorted(roles) for flag in ("--emit", role)]
    if bindings:
        flags.extend(["--bindings", bindings])
    return emission(source, sorted(roles), [str(COMPILER), "compile", source, "--target", PROFILE,
                                            *flags, "--output"])


def run_generator(source):
    """Run a Lean program that writes fixtures into the directory it is given."""
    return emission(source, [], ["lean", "--run", source])


def emission(source, roles, arguments):
    """Keep the output of a command that takes a new directory as its last argument.

    The key binds the built compiler and library. A failure is recorded but never reused.
    """
    key = digest_json(["emit", shared_digest(), library_digest(source),
                       digest_files(lean_closure(source)), arguments[1:]])
    step = load_step(key)
    output = STATE / "emissions" / key
    if step is None or step["code"] or not is_stored(output, step["tree"]):
        fresh = output.with_name(f"{key}.{os.getpid()}.{time.monotonic_ns()}")
        log = STATE / "logs" / f"{key}.log"
        with lean_command(source) as command:
            code, _, seconds = run_logged([*command, *arguments, str(fresh)], log, cwd=ROOT)
        fresh.mkdir(parents=True, exist_ok=True)
        files = {str(p.relative_to(fresh)): sha256(p.read_bytes())
                 for p in sorted(fresh.rglob("*")) if p.is_file()}
        if output.exists():
            shutil.rmtree(output)
        fresh.replace(output)
        step = record_step(key, {
            "kind": "emit", "source": source, "roles": roles, "ok": code == 0 and bool(files),
            "code": code, "seconds": seconds, "files": files, "tree": tree_digest(output),
            "log": str(log.relative_to(STATE))})
    note_step(key)
    return step, output


def head_revision():
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True,
                          capture_output=True, check=True).stdout.strip()


def real_tool(name):
    path = os.environ.get(f"NATIVE220_{name.upper()}") or shutil.which(name)
    if not path:
        raise ReplayError(f"{name} is not on PATH")
    return path


def parse_cargo(arguments):
    """Split a cargo test command into build options, targets, filter and harness flags."""
    split = arguments.index("--") if "--" in arguments else len(arguments)
    build, flags = arguments[:split], arguments[split + 1:]
    targets, options, filters = [], [], []
    words = iter(build)
    for word in words:
        if word in ("--test", "--features", "--manifest-path"):
            value = next(words)
            (targets if word == "--test" else options).extend([word, value])
        elif word == "--lib":
            targets.append(word)
        elif word.startswith("--"):
            options.append(word)
        elif word != "test" and not word.startswith("+"):
            filters.append(word)
    if len(filters) > 1 or not targets:
        raise ReplayError(f"unsupported cargo test command {arguments}")
    return options, targets, filters + flags


def programs_for(options, targets):
    """Build test programs with cargo and return each one with the programs that it may start.

    Cargo decides at every use what is still current. A list kept here would miss a program that a
    test starts, for example after a change of the runtime was built and taken back.
    """
    log = STATE / "logs" / f"build-{digest_json([options, targets])[:16]}.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w") as errors:
        result = subprocess.run(
            [real_tool("cargo"), "+1.100.0", "test", "--no-run", "--message-format=json",
             *options, *targets], cwd=ROOT, stdout=subprocess.PIPE, stderr=errors, text=True,
            check=False)
    if result.returncode:
        raise ReplayError(f"cargo could not build {targets}; see {log}")
    programs, started = {}, {}
    for line in result.stdout.splitlines():
        message = json.loads(line)
        path = message.get("executable")
        if path and not message["profile"]["test"]:
            started[Path(path).name] = digest_path(path)
        elif path:
            target = message["target"]
            library = {"lib", "rlib"} & set(target["kind"])
            name = "--lib" if library else target["name"]
            programs[name] = {"path": path, "sha256": digest_path(path), "starts": started,
                              "sources": compiled_files(Path(path))}
    return {name: programs[name] for name in targets if name != "--test"}


def compiled_files(program):
    """Digest each repository file that the compiler lists for a program, included data too."""
    listed = re.findall(r"^(\S.*):$", program.with_name(f"{program.name}.d").read_text(), re.M)
    paths = [(ROOT / "runtime" / name.replace("\\ ", " ")).resolve() for name in listed]
    if not paths:
        raise ReplayError(f"the compiler lists no source of {program.name}")
    return {str(p.relative_to(ROOT.resolve())): digest_path(p)
            for p in paths if p.is_relative_to(ROOT.resolve())}


def input_environment():
    """Digest each variable that names a check input."""
    inputs = {}
    for name, value in sorted(os.environ.items()):
        if name in MACHINE_VARIABLES or not name.startswith("NOCTIUM_"):
            continue
        path = Path(value) if value.startswith("/") else ROOT / "runtime" / value
        inputs[name] = tree_digest(path) if value and path.exists() else value
    return inputs


def recorder():
    """Build the library that records each file a program opens, and return its path."""
    library = STATE / f"record-opens-{digest_path(RECORDER)[:16]}.{sys.platform}"
    if not library.is_file():
        fresh = library.with_suffix(f".{os.getpid()}")
        kind = ["-dynamiclib"] if sys.platform == "darwin" else ["-shared", "-fPIC", "-ldl"]
        subprocess.run(["cc", "-O1", "-o", str(fresh), str(RECORDER), *kind], check=True)
        fresh.replace(library)
    return library


def recording(log):
    """Return the variables that make a program record the files it opens in a log."""
    loader = "DYLD_INSERT_LIBRARIES" if sys.platform == "darwin" else "LD_PRELOAD"
    return {loader: str(recorder()), "NOCTIUM_OPENED_FILES": str(log)}


def opened_files(log):
    """Digest each repository file that a recorded program read.

    A file that the program wrote first is no input. The key of a test already binds its input
    variables, so files in the state directory and in a build directory named there are left out.
    """
    lines = log.read_text(errors="surrogateescape").splitlines() if log.is_file() else []
    if "start" not in lines:
        raise ReplayError(f"{log.name}: the program did not record the files it opened")
    first, root = {}, ROOT.resolve()
    for line in lines:
        kind, _, name = line.partition(" ")
        if name:
            first.setdefault(Path(os.path.realpath(name)), kind)
    private = [STATE.resolve(), target_directory().resolve(), *build_inputs(root)]
    return {str(path.relative_to(root)): None if kind == "-" else receipts.digest_content(path)
            for path, kind in sorted(first.items())
            if kind != "w" and path.is_relative_to(root)
            and not any(path.is_relative_to(place) for place in private)}


def target_directory():
    return Path(os.environ.get("CARGO_TARGET_DIR", ROOT / TARGET))


def build_inputs(root):
    """List the paths below the build directory that input variables name."""
    named = [Path(value).resolve() for name, value in os.environ.items()
             if name.startswith("NOCTIUM_") and value.startswith("/")]
    return [path for path in named if path.is_relative_to(root / "build")]


def test_sources(name):
    if name == "--lib":
        return (ROOT / "runtime/src").rglob("*.rs")
    return [ROOT / f"runtime/tests/{name}.rs"]


def exact_tests(program, chosen):
    """Resolve bare recipe names to unique test paths before passing --exact."""
    result = subprocess.run([program, "--list"], capture_output=True, text=True, timeout=60)
    listed = re.findall(r"^(\S+): test$", result.stdout, re.M)
    names = []
    for word in chosen:
        matches = [name for name in listed if name == word or
                   ("::" not in word and name.rsplit("::", 1)[-1] == word)]
        if result.returncode or len(matches) != 1 or matches[0] in names:
            raise ReplayError(f"{word} does not select one distinct test in {program}")
        names.extend(matches)
    return names


def run_program(name, arguments, options, targets):
    """Run a test program, or reuse its pass while every file that it read is unchanged."""
    program = programs_for(options, targets)[name]
    key = digest_json(["test", name, program["sha256"], program["starts"], arguments,
                       input_environment()])
    step = load_step(key)
    reused = step is not None and step["ok"] and unchanged(step["opened"])
    if not reused:
        log = STATE / "logs" / f"{key}.log"
        environment = {k: v for k, v in os.environ.items() if not k.startswith("NATIVE220_")}
        environment["CARGO_MANIFEST_DIR"] = str(ROOT / "runtime")
        environment["MIDNIGHT_PP"] = os.environ["NATIVE220_PARAMETERS"]
        opened = log.with_suffix(".opened")
        opened.unlink(missing_ok=True)
        code, output, seconds = run_logged([program["path"], *arguments], log, cwd=ROOT / "runtime",
                                           env={**environment, **recording(opened)})
        outcomes = dict(TEST_LINE.findall(output))
        passed = sum(int(n) for n in re.findall(r"^test result: ok\. (\d+) passed", output, re.M))
        step = record_step(key, {
            "kind": "test", "target": name, "arguments": arguments, "tests": outcomes,
            "ok": code == 0 and passed > 0, "code": code, "passed": passed, "seconds": seconds,
            "compiled": program["sources"], "opened": opened_files(opened),
            "log": str(log.relative_to(STATE))})
    note_step(key)
    return {**step, "reused": reused}


def cargo_test(arguments):
    """Run the selected programs. Each program and each test filter must run a test.

    Cargo itself accepts a filter that matches nothing, so a deleted test would go unnoticed.
    """
    options, targets, rest = parse_cargo(arguments)
    steps = [run_program(name, rest, options, targets) for name in targets if name != "--test"]
    filters = test_filters(rest)
    idle = [f"{s['target']}: it executed no test" + (f" for {' '.join(filters)}" if filters else "")
            for s in filter(ran_nothing, steps)]
    if len(filters) > 1 or "--exact" in rest:
        ran = {name for step in steps for name, state in step["tests"].items() if state == "ok"}
        idle += [f"{word}: this filter selected no test" for word in filters
                 if not any(word == name if "--exact" in rest else word in name for name in ran)]
        if filters and "--exact" in rest and not idle:
            idle += [f"{word}: unrequested test passed" for word in sorted(ran - set(filters))]
    for line in idle:
        print(f"{NOT_RUN}{line}", file=sys.stderr)
    return not idle and all(step["ok"] for step in steps)


def test_filters(words):
    """Return the names that select tests, without the flags of the test program."""
    words = iter(words)
    found = []
    for word in words:
        if word in HARNESS_VALUES:
            next(words)
        elif not word.startswith("-"):
            found.append(word)
    return found


def ran_nothing(step):
    """Whether a program ended well without executing a test, for example only ignored ones."""
    return step["code"] == 0 and not step["passed"] and not step["tests"]


# Command shims

def copy_tree(source, target):
    target.mkdir(parents=True, exist_ok=True)
    shutil.copytree(source, target, dirs_exist_ok=True)


def write_shim(path):
    """Write a command that hands its arguments to this script."""
    command = shlex.join([sys.executable, "-B", str(Path(__file__).resolve()), "shim", path.name])
    path.write_text(f'#!/bin/sh\nexec {command} "$@"\n')
    path.chmod(0o755)


def clear_output(path):
    """Remove what an earlier run left in a fixed output directory of a recorded command."""
    path = path.resolve()
    if path.is_dir() and any(path.iterdir()):
        if not path.is_relative_to((ROOT / "build/experiments").resolve()):
            raise ReplayError(f"{path} already holds files")
        shutil.rmtree(path)


def lake_shim(arguments):
    prefix = ["env", "lean", "--run", "NoctiumMain.lean", "compile"]
    # A caller that sets its own module path compiles generated libraries. Run that directly.
    if arguments[:5] == prefix and "LEAN_PATH" not in os.environ:
        parser = argparse.ArgumentParser()
        parser.add_argument("source")
        parser.add_argument("--target", default=PROFILE)
        parser.add_argument("--emit", action="append", default=[])
        parser.add_argument("--output", type=Path, required=True)
        options = parser.parse_args(arguments[5:])
        if options.target != PROFILE:
            raise ReplayError(f"unsupported target {options.target}")
        step, output = emit(options.source, options.emit)
        if step["ok"]:
            clear_output(options.output)
            copy_tree(output, options.output)
        return step["ok"]
    if arguments[:2] == ["env", "lean"] and len(arguments) == 3 and arguments[2].endswith(".lean"):
        return lean_check(str((Path.cwd() / arguments[2]).resolve().relative_to(ROOT.resolve())))
    return subprocess.run([real_tool("lake"), *arguments], check=False).returncode == 0


def shim(name, arguments):
    """Stand in for one command inside a recorded row check."""
    if name == "rm":
        return True  # The runner owns and removes the scratch directory.
    if name == "lake":
        result = lake_shim(arguments)
        return result if isinstance(result, bool) else result["ok"]
    if arguments[1:2] != ["test"]:
        raise ReplayError(f"unsupported cargo command {arguments}")
    return cargo_test(arguments)


# Rows and recipes

class Inventory:
    """The frozen rows, their observations and the recipes that replay named checks."""

    def __init__(self):
        self.table = json.loads(TABLE.read_bytes())
        self.recipes = json.loads(RECIPES.read_bytes())
        self.origins = committed_origins(active(self.recipes["committed"]))
        self.records = {}
        self.rows = {}
        for row in self.table["rows"]:
            name = (row.get("result") or {}).get("record")
            if not name:
                raise ReplayError(f"{row['id']} missing result record")
            if not (ROOT / name).is_file():
                raise ReplayError(f"{row['id']} missing record {name}")
            if name not in self.records:
                self.records[name] = json.loads((ROOT / name).read_bytes())
            observation = self.records[name]["observations"][row["id"]]
            planned = self.recipes.get("replayChecks", {}).get(row["id"])
            if planned is not None:
                if row["status"] == "accepted" and observation["checks"] != planned:
                    raise ReplayError(f"{row['id']} accepted checks differ from replay recipe")
                observation = {**observation, "checks": planned}
            suite = self.records[name]["suites"][observation["suite"]]
            self.rows[row["id"]] = {"row": row, "record": name, "observation": observation,
                                    "suite": suite}
        self.locations = test_locations()
        self.rejections = json.loads(REJECTIONS.read_bytes())

    def command(self, key):
        return self.recipes["commands"][key]

    def bound_files(self, key):
        entry = self.rows[key]
        return {*reviewed_files(entry["row"]), *self.records[entry["record"]]["sharedInputs"]}

    def fixtures(self, key):
        entry = self.rows[key]
        suite = entry["suite"].get("fixtures", {})
        return {name: suite[name] for name in entry["observation"].get("fixtures", [])
                if name in suite}

    def checks(self, key):
        """A row's named checks, and those that reproduce its local receipts."""
        reproduce = self.recipes["receiptChecks"]
        cited = [reproduce[n] for n in self.rows[key]["row"]["evidence"] if n in reproduce]
        return [name for name in dict.fromkeys([*self.rows[key]["observation"]["checks"], *cited])
                if not paused(name)]

    def programs(self, key):
        """Test programs that a row's command and checks run."""
        named = {target for name in self.checks(key)
                 for target, _, localnet in self.locations.get(name.split("::")[-1], [])
                 if not localnet}
        return sorted((named | set(re.findall(r"--test (\w+)", self.command(key)))) - {"--lib"})

    def recipes_for(self, key):
        """The recipe entries that a row's checks and test programs can use."""
        checks = self.checks(key)
        kinds = {"scripts": checks, "tests": checks, "targets": self.programs(key),
                 "receiptChecks": self.rows[key]["row"]["evidence"]}
        return {kind: {n: self.recipes[kind][n] for n in names if n in self.recipes[kind]}
                for kind, names in kinds.items()}

    def has_inputs(self, name):
        """Whether a recipe gives a check inputs, which a row command may leave out."""
        [target, *_], *_ = self.locations[name.split("::")[-1]]
        return name in self.recipes["tests"] or target in self.recipes["targets"]

    def committed(self, name):
        """Map each committed circuit or plan that a check reads to its recipe.

        The recipe names the Lean source, or the reason why no source emits the file.
        """
        function, known, found = name.split("::")[-1], self.origins, {}
        for target in {place[0] for place in self.locations.get(function, ())}:
            for source in artifact_sources(target, function):
                for path in committed_artifacts(source):
                    if path not in known:
                        raise ReplayError(
                            f"no recipe names the source of {path.relative_to(ROOT)}")
                    found[path] = known[path]
        return found

    def committed_recipes(self, key):
        """Recipes of the committed circuits and plans behind the checks of a row."""
        return {str(path.relative_to(ROOT)): origin for name in self.checks(key)
                for path, origin in self.committed(name).items()}

    def lean_sources(self, key):
        """Lean checks bound by a row, including programs that must be rejected."""
        row = self.rows[key]["row"]
        return sorted(name for name in set(row["result"]["files"]).union(row["evidence"])
                      if re.fullmatch(r"(?:tests|examples)/.+\.lean", name))

    def contract_sources(self, key):
        """Lean sources that a row binds or that its receipts name."""
        found = set(self.lean_sources(key))
        for name in self.rows[key]["row"]["evidence"]:
            if receipts.is_receipt(name):
                found |= set(self.recipes["receiptSources"].get(name, []))
                text = (ROOT / name).read_text()
                found |= {f for f in re.findall(r"(?:tests|examples|proofs)/[\w/.-]+\.lean", text)
                          if (ROOT / f).is_file()}
        return sorted(found)


def test_locations():
    """Map each Rust test function to its program, ignore flag and need for localnet support."""
    found = defaultdict(list)
    pattern = re.compile(r"((?:^[ \t]*#\[[^\n]*\n)+)^[ \t]*(?:async )?fn (\w+)\s*\(", re.M)
    for path in [*(ROOT / "runtime/tests").glob("*.rs"), *(ROOT / "runtime/src").rglob("*.rs")]:
        text = path.read_text()
        gated = any(part.startswith("localnet") for part in path.relative_to(ROOT).parts) or \
            'feature = "localnet"' in "".join(re.findall(r"^#!\[cfg[^\n]*", text, re.M))
        for match in pattern.finditer(text):
            if re.search(r"#\[(?:tokio::)?test\b", match[1]):
                target = path.stem if path.parent == ROOT / "runtime/tests" else "--lib"
                localnet = gated or 'feature = "localnet"' in match[1]
                found[match[2]].append((target, "#[ignore" in match[1], localnet))
    return found


def bundle_name(part):
    return f"{part['source']}#{part['assemble']}"


def bundle_digests(bundle):
    """Digest the files of a bundle that stay the same while the compiler output does."""
    entries = json.loads((bundle / "manifest.json").read_text())["entries"]
    paths = {entry["role"]: bundle / entry["path"] for entry in entries}
    return {role: digest_path(paths[role]) for role in ("plan", "circuit", "verifierKey")}


def check_bundle(part, bundle):
    """Refuse a bundle whose plan, circuit or verifier key is not the recorded one."""
    recorded = json.loads(BUNDLE_DIGESTS.read_text()).get(bundle_name(part), {})
    changed = [f"{role} was {recorded.get(role, 'never recorded')}, is {digest}"
               for role, digest in bundle_digests(bundle).items() if recorded.get(role) != digest]
    if changed:
        raise ReplayError(f"key bundle {bundle_name(part)}: {'; '.join(changed)}")


def bundle_parts(value):
    """List the recipe parts that name a key bundle."""
    if isinstance(value, list):
        return [part for item in value for part in bundle_parts(item)]
    if not isinstance(value, dict):
        return []
    return [value] if "assemble" in value else bundle_parts(list(value.values()))


def require_parameters(selected, external, found):
    """Check named parameters before compiling. Key recipes without a degree start at K9."""
    required = set()
    for recipe in selected:
        text = json.dumps(recipe)
        names = set(re.findall(r"\bK[0-9]+_SRS\b", text))
        if not names and ('"assemble":' in text or '"keys":' in text):
            names.add("K9_SRS")
        required.update(names)
    missing = sorted(required - found.keys())
    if missing:
        checkout = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
        places = dict.fromkeys(str(base / external[name]["path"]) for name in missing
                               for base in pinned_folders(checkout))
        raise ReplayError(f"missing pinned parameters {', '.join(missing)}. Searched:\n" +
                          "\n".join(places))


class Runner:
    """Replays rows inside one scratch directory and reports what each needs."""

    def __init__(self, inventory, scratch, selected=()):
        self.inventory = inventory
        self.scratch = scratch
        self.prebuilt = set()
        self.external = self.find_external()
        require_parameters(selected, inventory.recipes["external"], self.external)
        self.runtime = replay_cache_digest()
        build_compiler({s for key in inventory.rows for s in inventory.contract_sources(key)}
                       | origin_sources(inventory.origins))
        self.compiler = os.environ["NATIVE220_COMPILER"]
        self.environment = self.shim_environment()
        os.environ.update({k: v for k, v in self.environment.items() if k.startswith("NATIVE220_")})

    def find_external(self):
        """Locate pinned files that the repository does not hold."""
        checkout = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
        found = {}
        for base in (DOWNLOADS, ROOT / "build", checkout / "build"):
            with contextlib.suppress(OSError, ValueError):
                program, _ = PUBLISHED["published_program"](base / "published" / PUBLISHED["PROGRAM"])
                found["ZKIR_V4"] = str(program)
                break
        for name, item in self.inventory.recipes["external"].items():
            if path := find_pinned(item, checkout):
                found[name] = str(path)
        return found

    def prebuild(self, rows):
        """Build the next few missing test programs together, which uses every build job."""
        needed = []
        for key in rows:
            needed += [t for t in self.inventory.programs(key) if t not in needed]
        missing = [t for t in needed if t not in self.prebuilt][:BUILD_BATCH]
        if missing and missing[0] in self.inventory.programs(rows[0]):
            self.prebuilt.update(missing)
            targets = [w for t in missing for w in ("--test", t)]
            # A program that does not build is reported by the row that needs it.
            with contextlib.suppress(ReplayError):
                programs_for(BUILD_OPTIONS, targets)

    def shim_environment(self):
        shims = self.scratch / "shims"
        for directory in (shims, self.scratch / "tmp"):
            directory.mkdir()
        for name in ("lake", "cargo", "rm", "mktemp"):
            write_shim(shims / name)
        found = subprocess.run(["bash", "-c", "command -v lake cargo rm mktemp"], env={
            **os.environ, "PATH": f"{shims}:{os.environ['PATH']}"}, capture_output=True, text=True,
            check=True).stdout.split()
        if {str(Path(path).parent) for path in found} != {str(shims)}:
            raise ReplayError(f"recorded commands would bypass the runner: {found}")
        return {**os.environ, "NATIVE220_ROOT": str(ROOT), "NATIVE220_STATE": str(STATE),
                "NATIVE220_PARAMETERS": self.parameters(), "MIDNIGHT_PARAM_SOURCE": "file:///unavailable/",
                "NATIVE220_LAKE": real_tool("lake"), "NATIVE220_CARGO": real_tool("cargo"),
                "NATIVE220_MKTEMP": real_tool("mktemp"),
                "NATIVE220_COMPILER": self.compiler,
                "NATIVE220_JOURNAL": str(self.scratch / "journal"),
                "TMPDIR": str(self.scratch / "tmp"), "PATH": f"{shims}:{os.environ['PATH']}",
                **self.external}

    def shell(self, key, command, inputs=None):
        """Run one recorded command and return its steps, with a log of its own for each key.

        A repository script passes its inputs and runs with the real tools and its own cleanup.
        """
        name = f"command-{key}"
        journal, log = self.scratch / name, STATE / "logs" / f"{name}.log"
        journal.write_text("")
        base = self.environment if inputs is None else {**os.environ, **self.external, **inputs}
        code, _, seconds = run_logged(
            ["bash", "-o", "pipefail", "-c", command], log, cwd=ROOT,
            env={**base, "NATIVE220_JOURNAL": str(journal)})
        steps = list(dict.fromkeys(journal.read_text().split()))
        return {"command": command, "ok": code == 0, "seconds": seconds, "steps": steps,
                "log": str(log.relative_to(STATE))}

    def script(self, name):
        """Run a named check that is a repository script, bound to the files it names."""
        recipe = self.inventory.recipes["scripts"][name]
        command = recipe["command"]
        inputs = {k: self.value(v, k) for k, v in recipe.get("env", {}).items()}
        key = digest_json(["script", command, self.compiler, self.runtime,
                           digest_files(script_reads(recipe)),
                           {k: digest_path(v) if v.startswith("/") else v
                            for k, v in inputs.items()}])
        step = load_step(key)
        if step is None or not step["ok"]:
            step = record_step(key, {"kind": "script", **self.shell(key, command, inputs)})
        return key

    def value(self, item, slot):
        """Resolve one recipe input to a path or literal."""
        if isinstance(item, str):
            return item
        if "external" in item:
            if item["external"] not in self.external:
                raise ReplayError(f"missing pinned input {item['external']}")
            return self.external[item["external"]]
        if "manifestOf" in item:
            return digest_path(self.part(item["manifestOf"]) / "manifest.json")
        if "manifestsOf" in item:
            return json.dumps({name: digest_path(self.part(part) / "manifest.json")
                               for name, part in item["manifestsOf"].items()})
        if "sha256Of" in item:
            return self.inventory.recipes["external"][item["sha256Of"]]["sha256"]
        target = self.scratch / "inputs" / slot
        if target.exists():
            shutil.rmtree(target)
        target.mkdir(parents=True)
        for place, part in item["tree"].items():
            source = self.part(part)
            destination = target / place
            if source.is_dir():
                copy_tree(source, destination)
            else:
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, destination)
        return str(target / item["select"]) if "select" in item else str(target)

    def part(self, part):
        if "emit" in part:
            step, output = emit(part["emit"], part.get("roles", []))
            if not step["ok"]:
                raise ReplayError(f"{part['emit']} did not compile; see {step['log']}")
            return output
        if "compact" in part:
            return self.oracle(part)
        if "external" in part:
            return Path(self.value(part, ""))
        if "script" in part:
            return self.generated(part["script"])
        if "assemble" in part:
            bundle = self.assembled(part)
            check_bundle(part, bundle)
            return bundle
        if "keys" in part:
            return self.native_keys(part["keys"], part["circuit"])
        content = self.scratch / "literal.json"
        content.write_text(json.dumps(part["json"]))
        return content

    def native_keys(self, emission, circuit):
        """Generate keys for one emitted circuit with the published ZKIR compiler."""
        step, output = emit(emission["emit"], emission["roles"])
        tool = self.value({"external": "ZKIR_V4"}, "")
        parameters = self.parameters()
        key = digest_json(["keys", step["files"][f"{circuit}.zkir"], digest_path(tool)])
        keys, done = STATE / "emissions" / key, load_step(key)
        files = [str(keys / f"{circuit}.{suffix}") for suffix in ("prover", "verifier")]
        # Entrypoints with equal circuits share a directory but keep their own file names.
        if done is None or not done["ok"] or not is_stored(keys, done["tree"]) \
                or not all(map(os.path.isfile, files)):
            keys.mkdir(parents=True, exist_ok=True)
            log = STATE / "logs" / f"{key}.log"
            code, _, seconds = run_logged(
                [tool, "compile", str(output / f"{circuit}.zkir"), *files], log, cwd=ROOT,
                env={**self.environment, "MIDNIGHT_PP": parameters})
            done = record_step(key, {"kind": "keys", "ok": code == 0, "seconds": seconds,
                                     "tree": tree_digest(keys),
                                     "log": str(log.relative_to(STATE))})
        note_step(key)
        if not done["ok"]:
            raise ReplayError(f"key generation for {circuit} failed; see {done['log']}")
        return keys

    def parameters(self):
        """Gather the pinned proof parameters under the names that the ZKIR compiler expects."""
        directory = self.scratch / "parameters"
        if not directory.is_dir():
            directory.mkdir()
            for name, path in self.external.items():
                if size := re.fullmatch(r"K(\d+)_SRS", name):
                    (directory / f"bls_midnight_2p{size[1]}").symlink_to(path)
        return str(directory)

    def assembled(self, part):
        """Build a proof bundle for one entrypoint from current output. The bundler makes the keys."""
        entry = part["assemble"]
        names = {"source": part["source"], "profile": "target.json"}
        toolchain = "tests/fixtures/caller-artifact/native-zkir.json"
        try:
            compiler = committed_compiler(ROOT, part["source"], PROFILE, toolchain, *part.get("contracts", ()))
        except SystemExit as error:
            raise ReplayError(str(error)) from error
        _, output = emit(part["source"], part["roles"])
        files = {
            "source": ROOT / part["source"], "circuit": output / f"{entry}.zkir",
            "plan": output / f"{entry}.impact.json", "metadata": output / "noctium.json",
            "abi": compiler.header, "profile": ROOT / PROFILE, "toolchain": ROOT / toolchain}
        if part.get("witness"):
            files |= {"witnessBinding": output / f"{entry}.witness.json",
                      "witnessControl": output / f"{entry}.witness.control.json"}
        key = digest_json(["assemble", self.runtime, compiler.digest, names,
                           {k: digest_path(p) for k, p in files.items()}])
        bundle, step = STATE / "emissions" / key / "bundle", load_step(key)
        if step is None or not step["ok"] or not is_stored(bundle, step["tree"]):
            if bundle.exists():
                shutil.rmtree(bundle)
            bundle.parent.mkdir(parents=True, exist_ok=True)
            recipe = bundle.parent / "recipe.json"
            write_json(recipe, {
                "schemaVersion": 2, "compilerDigest": compiler.digest,
                "files": [{"role": role, "name": names.get(role, path.name), "input": str(path)}
                          for role, path in files.items()]})
            log = STATE / "logs" / f"{key}.log"
            code, _, seconds = run_logged(
                [real_tool("cargo"), "+1.100.0", "run", "--quiet", "--locked", "--manifest-path",
                 MANIFEST, "--bin",
                 "noctium-bundle", "--", "assemble", str(recipe), str(bundle)], log, cwd=ROOT,
                env={**self.environment, "MIDNIGHT_PP": self.parameters()})
            step = record_step(key, {
                "kind": "assemble", "ok": code == 0, "seconds": seconds,
                "tree": digest_path(bundle) if code == 0 else None,
                "log": str(log.relative_to(STATE))})
        note_step(key)
        if not step["ok"]:
            raise ReplayError(f"bundle for {entry} failed; see {step['log']}")
        return bundle

    def generated(self, command):
        """Run a repository script that fills an empty directory with check inputs."""
        key = digest_json(["generated", command, self.compiler, self.runtime,
                           digest_files(command_reads(command))])
        output, step = STATE / "emissions" / key, load_step(key)
        if step is None or not step["ok"] or not is_stored(output, step["tree"]):
            if output.exists():
                shutil.rmtree(output)
            output.parent.mkdir(parents=True, exist_ok=True)
            result = self.shell(key, command.format(output=output), {})
            step = record_step(key, {"kind": "generated", **result, "tree": tree_digest(output)})
        note_step(key)
        if not step["ok"]:
            raise ReplayError(f"{command} failed; see {step['log']}")
        return output

    def stage_contract(self, harness, contract, names):
        """Place a harness beside its compiled Compact contract, as its import paths expect."""
        stage = self.scratch / "stage" / harness.stem
        modules = stage / "node_modules/@midnightntwrk"
        modules.mkdir(parents=True, exist_ok=True)
        (modules / "compact-runtime-v2").symlink_to(names["runtime"])
        names["generated"] = str(stage / "compact")
        subprocess.run([names["compactc"], *COMPACT_FLAGS, str(harness.parent / contract),
                        names["generated"]], check=True, capture_output=True)
        names["version"] = subprocess.run([names["compactc"], "--version"], check=True,
                                          capture_output=True, text=True).stdout.strip()
        return Path(shutil.copy(harness, stage))

    def oracle(self, part):
        """Regenerate a reference observation with the pinned Compact compiler."""
        harness = ROOT / "tests/compact" / part["compact"]
        arguments = part.get("arguments", ["{compactc}", "{runtime}"])
        key = digest_json(["compact", digest_files(compact_reads(part)), arguments,
                           part.get("contract"), COMPACT_FLAGS,
                           *(self.inventory.recipes["external"][name]
                             for name in ("COMPACTC", "COMPACT_RUNTIME"))])
        output = STATE / "emissions" / key / "compact.json"
        step = load_step(key)
        if step is None or not step["ok"] or not output.is_file():
            output.parent.mkdir(parents=True, exist_ok=True)
            names = {"compactc": self.value({"external": "COMPACTC"}, ""),
                     "runtime": self.value({"external": "COMPACT_RUNTIME"}, ""),
                     "output": str(output)}
            started = time.monotonic()
            if "contract" in part:
                harness = self.stage_contract(harness, part["contract"], names)
            command = ["node", str(harness), *(a.format(**names) for a in arguments)]
            result = subprocess.run(
                command, cwd=ROOT, capture_output=True, text=True, check=False,
                env={**os.environ, "NOCTIUM_COMPACT_RUNTIME_DIR": names["runtime"]})
            if "{output}" not in arguments:
                output.write_text(report(result.stdout))
            log = STATE / "logs" / f"{key}.log"
            log.parent.mkdir(parents=True, exist_ok=True)
            log.write_text(result.stderr)
            ok = result.returncode == 0 and output.is_file()
            step = record_step(key, {
                "kind": "compact", "source": part["compact"], "ok": ok,
                "seconds": round(time.monotonic() - started, 1),
                "sha256": digest_path(output) if ok else None, "log": str(log.relative_to(STATE))})
        note_step(key)
        if not step["ok"]:
            raise ReplayError(f"{part['compact']} failed; see {step['log']}")
        return output

    def committed_inputs(self, name):
        """Require current committed circuits and plans behind a test. Return their count."""
        compared, stale = compare_artifacts(self.inventory.committed(name),
                                            self.external.get("COMPACTC"))
        if stale:
            names = ", ".join(str(path.relative_to(ROOT)) for path in sorted(stale))
            raise ReplayError(f"{name} reads files that differ from the current compiler "
                              f"output: {names}")
        return compared

    def named_test(self, name):
        """Run one named Rust test with the inputs its recipe gives."""
        function = name.split("::")[-1]
        places = self.inventory.locations.get(function, [])
        if len(places) != 1:
            raise ReplayError(f"{name} names {len(places)} tests")
        target, ignored, localnet = places[0]
        self.committed_inputs(name)
        recipe = self.inventory.recipes["tests"].get(name) or \
            self.inventory.recipes["targets"].get(target, {})
        if ignored and not recipe:
            raise ReplayError(f"{name} needs a recipe")
        journal = self.scratch / "journal"
        journal.write_text("")
        inputs = {k: self.value(v, k) for k, v in recipe.get("env", {}).items()}
        build = [*BUILD_OPTIONS, *(LOCALNET if localnet else [])]
        targets = ["--lib"] if target == "--lib" else ["--test", target]
        saved = {k: os.environ.get(k) for k in inputs}
        os.environ.update(inputs)
        try:
            program = programs_for(build, targets)[target]["path"]
            [selected] = exact_tests(program, [name])
            step = run_program(target, [selected, *(["--ignored"] if ignored else []), "--exact"],
                               build, targets)
            if step["tests"] != {selected: "ok"}:
                step = {**step, "ok": False}
        finally:
            for key, old in saved.items():
                if old is None:
                    del os.environ[key]
                else:
                    os.environ[key] = old
        return journal.read_text().split(), step


def report(text):
    """Return a harness's JSON, without any summary line that it prints first."""
    lines = text.splitlines(keepends=True)
    return lines[-1] if len(lines) > 1 and lines[-1].startswith("{") else text


def named_outcomes(steps):
    """Collect passing test functions from a set of steps."""
    passed = set()
    for key in steps:
        step = load_step(key)
        passed |= {name for name, state in step.get("tests", {}).items()
                   if state == "ok"}
    return passed


def receipt_programs(name, log):
    if name == "transitive_language_version":
        lines = log.splitlines()
        return [] if all(marker in lines for marker in (
            "Compact language version checks passed", "Source API requirement checks passed")) else None
    starts = list(re.finditer(r"^[ \t]+Running (\w+).* \((\S+)\)$", log, re.M))
    if not starts or "test result:" in log[:starts[0].start()]:
        return None
    swift = [start for start in starts if start[1] == "Swift"]
    if name == "packaged_swift_snapshot_pages" and not swift:
        return None
    if swift and (len(swift) != 1 or not re.search(
            r"^[ \t]*Executed 3 tests, with 0 failures\b", log[:swift[0].start()], re.M)):
        return None
    for index, start in enumerate(starts):
        if start[1] == "Swift":
            continue
        end = starts[index + 1].start() if index + 1 < len(starts) else len(log)
        output = log[start.end():end]
        tests = TEST_LINE.findall(output)
        summaries = re.findall(r"^test result: (.*)$", output, re.M)
        if (not tests or any(result != "ok" for _, result in tests) or len(summaries) != 1
                or not re.fullmatch(rf"ok\. {len(tests)} passed(?:; 0 failed; .*)?", summaries[0])):
            return None
    return [start[2] for start in starts]


class RowReplay:
    """Evaluates every kind of recorded evidence for one row."""

    def __init__(self, runner):
        self.runner = runner
        self.inventory = runner.inventory

    def command(self, key):
        command = self.inventory.command(key)
        memo = digest_json(["command", command, self.runner.compiler, self.runner.runtime,
                            digest_files(command_reads(command))])
        step = load_step(memo)
        if step is None or not step["ok"]:
            step = record_step(memo, {"kind": "command", **self.runner.shell(memo, command)})
        return memo, step

    def named_check(self, name, passed):
        if name in self.inventory.recipes["scripts"]:
            step = self.runner.script(name)
            result = load_step(step)
            if result["ok"] and name in self.inventory.recipes["receiptChecks"].values():
                return [step], receipt_programs(name, (STATE / result["log"]).read_text()) is not None
            return [step], result["ok"]
        matches = [test for test in passed if test == name or test.rsplit("::", 1)[-1] == name]
        if len(matches) == 1 and not self.inventory.has_inputs(name):
            self.runner.committed_inputs(name)
            return [], True
        steps, step = self.runner.named_test(name)
        return steps, step["ok"]

    def replay(self, key):
        """Return the outcome of each check; an exception in one check fails only that check."""
        memo, command = self.command(key)
        steps, failures = [memo, *command["steps"]], []
        if not command["ok"]:
            idle = [line.removeprefix(NOT_RUN) for line in
                    (STATE / command["log"]).read_text(errors="replace").splitlines()
                    if line.startswith(NOT_RUN)]
            failures.append({"check": "row command", "log": command["log"],
                             **({"notRun": idle} if idle else {})})
        passed = named_outcomes(command["steps"])
        for name in self.inventory.checks(key):
            try:
                more, ok = self.named_check(name, passed)
                steps += more
                if not ok:
                    failures.append({"check": name, "log": load_step(more[-1])["log"]})
            except ReplayError as error:
                failures.append({"check": name, "error": str(error)})
        journal = self.runner.scratch / "journal"
        journal.write_text("")
        fixtures, emitted, failed = self.emissions(key)
        failures += failed
        for source in self.inventory.lean_sources(key):
            step = lean_check(source)
            if not lean_outcome(step, self.inventory.rejections.get(source)):
                failures.append({"check": f"lean {source}", "log": step["log"]})
        steps += journal.read_text().split()
        return {"id": key, "ok": not failures, "failures": failures,
                "steps": list(dict.fromkeys(steps)), "reads": step_reads(steps),
                "fixtures": fixtures,
                "receipts": self.receipts(key, emitted)}

    def emissions(self, key):
        """Compile recorded fixtures with their roles, and every cited source with all roles."""
        fixtures, emitted, failures = {}, {}, []
        for name, fixture in self.inventory.fixtures(key).items():
            if "source" not in fixture or "emit" not in fixture:
                continue
            step, _ = emit(fixture["source"], fixture["emit"])
            fixtures[name] = step["files"]
            lost = [f for f in fixture["artifacts"]
                    if COMPILER_OUTPUT.fullmatch(f) and f not in step["files"]]
            if lost:
                failures.append({"check": f"emit {fixture['source']}", "error": f"lost {lost}"})
            emitted |= {digest: [fixture["source"], file] for file, digest in step["files"].items()}
            if not step["ok"]:
                failures.append({"check": f"emit {fixture['source']}", "log": step["log"]})
        for source in self.inventory.contract_sources(key):
            # Rejected programs and helper modules emit nothing. Their Lean checks still count.
            # A plan names its standalone circuit only when that role is emitted as well.
            for roles in ([], ["ledger"], ["ledger", "witness"]):
                step, _ = emit(source, roles)
                emitted |= {digest: [source, file] for file, digest in step["files"].items()}
        return fixtures, emitted, failures

    def receipts(self, key, emitted):
        cited = [name for name in self.inventory.rows[key]["row"]["evidence"]
                 if receipts.is_receipt(name)]
        results = {}
        for name in cited:
            match = receipts.compare(name, receipts.load(ROOT, name), emitted,
                                     self.inventory.recipes["receiptChecks"].get(name))
            if name in receipts.LIVE_RECIPES or name == receipts.COIN_RECORD:
                match = receipts.check_execution(ROOT, name, match, runner=self.runner)
            results[name] = match
        return results


def step_reads(steps):
    """Collect the repository files that the test programs of these steps contain or opened."""
    found = {}
    for step in map(load_step, steps):
        if step["kind"] == "test":
            found |= {name: digest for name, digest in step["compiled"].items()
                      if not name.startswith("runtime/src/")} | step["opened"]
    return found


def lean_outcome(step, rejection):
    """Accept a clean check, or exactly the errors listed for a program the compiler must reject."""
    if rejection is None:
        return step["ok"]
    found = LEAN_ERROR.findall((STATE / step["log"]).read_text())
    expected = rejection["errors"]
    return step["code"] == 1 and len(found) == len(expected) and all(
        text in line for text, line in zip(expected, found, strict=True))


def row_path(key):
    return STATE / "rows" / f"{key}.json"


def shared_files():
    """Files that every row depends on through the compiler or the runtime library."""
    runtime = ROOT / "runtime"
    return compiler_files() | set((runtime / "src").rglob("*.rs")) | set(runtime.glob("*.*"))


def row_reads(inventory, key):
    """Repository files that can change a row, apart from those that its tests read."""
    entry = inventory.rows[key]
    programs = {ROOT / f"runtime/tests/{target}.rs" for target in inventory.programs(key)}
    lean = {p for source in inventory.contract_sources(key) for p in lean_closure(source)}
    recipes = inventory.recipes_for(key)
    found = programs | lean | recipe_reads(recipes)
    found |= {BUNDLE_DIGESTS} if bundle_parts(recipes) else set()
    if any(receipts.is_receipt(name) for name in entry["row"]["evidence"]):
        found.add(ROOT / "docs/compatibility/native-live-recipes.json")
    found |= command_reads(inventory.command(key))
    for file, origin in inventory.committed_recipes(key).items():
        found |= {ROOT / file} | (lean_closure(origin["source"]) if "source" in origin else set())
        found |= {ROOT / origin["compact"]} if "compact" in origin else set()
    return {str(p.relative_to(ROOT)) for p in found} | inventory.bound_files(key) | \
        set(entry["row"]["evidence"])


def row_inputs(inventory, key, shared):
    """Digest everything that a stored row outcome depends on."""
    files = digest_files(ROOT / name for name in row_reads(inventory, key))
    fixtures = {n: [f.get("source"), f.get("emit"), sorted(f.get("artifacts", ()))]
                for n, f in inventory.fixtures(key).items()}
    bindings = {}
    evidence = set(inventory.rows[key]["row"]["evidence"])
    if receipts.COIN_RECORD in evidence:
        from localnet10.coin_citations import INPUTS
        bindings[receipts.COIN_RECORD] = receipts.digest_content(ROOT / INPUTS)
    for name in evidence & receipts.LIVE_RECIPES.keys():
        proof = ROOT / "build/evidence-refresh/checked" / receipts.live_execution.digest(name)
        bindings[name] = receipts.digest_content(proof)
        program = receipts.load(ROOT, name).get("program", {}).get("path")
        if program:
            binary = ROOT / "build/native-220/target" / program
            if binary.resolve().is_relative_to((ROOT / "build/native-220/target").resolve()):
                bindings[program] = receipts.digest_content(binary)
    return digest_json([shared, files, bindings, inventory.command(key), inventory.recipes_for(key),
                        inventory.checks(key), fixtures, inventory.committed_recipes(key)])


def select_rows(inventory, arguments):
    if arguments.rows:
        unknown = set(arguments.rows) - inventory.rows.keys()
        if unknown:
            raise ReplayError(f"unknown rows {sorted(unknown)}")
        return arguments.rows
    if arguments.changed is not None:
        changed = set(arguments.changed)
        if changed & {str(p.relative_to(ROOT)) for p in shared_files()}:
            return list(inventory.rows)
        return [k for k in inventory.rows if changed & row_reads(inventory, k)
                or changed & set((row_outcome(k) or {}).get("reads", changed))]
    return list(inventory.rows)


def shared_inputs():
    runner = [digest_path(module) for module in (__file__, receipts.__file__)]
    return digest_json([runner, BUILD_OPTIONS, compiler_digest(), replay_cache_digest(),
                        digest_path(REJECTIONS), json.loads(RECIPES.read_bytes())["external"]])


def row_outcome(key):
    path = row_path(key)
    return json.loads(path.read_text()) if path.is_file() else None


def is_current(outcome, inputs):
    """Whether a stored outcome is of these inputs and of the files that its tests read."""
    return outcome is not None and outcome["inputs"] == inputs and unchanged(outcome["reads"])


def require_bound_files(inventory, rows):
    """Stop before the first check when a rebind could not digest a file that a row names."""
    missing = defaultdict(list)
    for key in rows:
        entry = inventory.rows[key]
        names = inventory.bound_files(key)
        names |= {f["source"] for f in inventory.fixtures(key).values() if "source" in f}
        for name in entry["row"]["evidence"]:
            if name in inventory.recipes["receiptChecks"] and (ROOT / name).is_file():
                names |= set(receipts.load(ROOT, name).get("sourceSha256", ()))
        for name in names | set(entry["row"]["evidence"]):
            if not (ROOT / name).is_file():
                missing[name].append(key)
    if missing:
        listed = "\n".join(f"  {n}: {', '.join(keys)}" for n, keys in sorted(missing.items()))
        raise ReplayError(f"rows name files that do not exist:\n{listed}")


def skip_completed(outcome, inputs, row):
    return (not (receipts.LIVE_RECIPES.keys() | {receipts.COIN_RECORD}) & set(row["evidence"])
            and is_current(outcome, inputs) and outcome["ok"])


def run(arguments):
    """Replay the selected rows until they are done or the budget runs out."""
    inventory = Inventory()
    rows = select_rows(inventory, arguments)
    require_bound_files(inventory, rows)
    started = time.monotonic()
    shared = shared_inputs()
    with tempfile.TemporaryDirectory(dir=STATE, prefix="scratch-") as scratch:
        selected = [(inventory.command(key), inventory.recipes_for(key)) for key in rows]
        evaluator = RowReplay(Runner(inventory, Path(scratch), selected))
        for index, key in enumerate(rows):
            earlier, inputs = row_outcome(key), row_inputs(inventory, key, shared)
            if skip_completed(earlier, inputs, inventory.rows[key]["row"]):
                continue
            if arguments.budget and time.monotonic() - started > arguments.budget:
                print(f"budget spent before {key}, {index} of {len(rows)} rows visited", flush=True)
                return OUT_OF_TIME
            free = shutil.disk_usage(ROOT).free >> 30
            if free < arguments.min_free:
                print(f"{free} GiB free before {key}, {index} of {len(rows)} rows visited")
                return OUT_OF_SPACE
            evaluator.runner.prebuild(rows[index:])
            outcome = evaluator.replay(key)
            write_json(row_path(key), {**outcome, "inputs": inputs})
            print(f"{'passed' if outcome['ok'] else 'FAILED'} {key}", flush=True)
            for failure in outcome["failures"]:
                print(f"    {json.dumps(failure)}", flush=True)
    failed = [k for k in rows if not row_outcome(k)["ok"]]
    print(f"{len(rows) - len(failed)} of {len(rows)} rows passed")
    return 1 if failed else 0


def row_state(outcome):
    """Classify one replayed row and list what a stale row still needs."""
    failed = [f"fix the failing check: {f['check']}" for f in outcome["failures"]]
    live = any(r["live"] for r in outcome["receipts"].values())
    runs = [f"repeat the {'live' if r['live'] else 'local'} run in {name}: {r['state']}"
              for name, r in outcome["receipts"].items() if not receipts.holds(r)]
    state = receipts.IDENTICAL if live else receipts.REPLAYED
    if failed or runs:
        state = receipts.FAILED if failed else receipts.STALE
    needs = failed + runs
    entry = {"state": state, "steps": len(outcome["steps"]), "receipts": outcome["receipts"]}
    return {**entry, "needs": needs} if needs else entry


def block_dependents(inventory, states):
    """A row stays open while any behaviour it depends on is open."""
    graph = {k: e["row"]["dependencies"] for k, e in inventory.rows.items()}
    for key in TopologicalSorter(graph).static_order():
        blocked = [d for d in graph[key] if not is_accepted(states[d])]
        if blocked:
            states[key]["blockedBy"] = sorted(blocked)


def has_passed(state):
    return state["state"] in (receipts.REPLAYED, receipts.IDENTICAL)


def is_accepted(state):
    return has_passed(state) and not {"blockedBy", "awaitsReader"} & state.keys()


def needs_reader(row):
    return row["status"] != "accepted" or row["result"]["subjectSha256"] != GATE["subject"](row)


def load_reviews(file, inventory, revision):
    """Read the decisions of readers who compared open rows with the replayed commit."""
    with Path(file).open(newline="") as lines:
        table = csv.DictReader(lines, delimiter="\t", quoting=csv.QUOTE_NONE)
        if tuple(table.fieldnames or ()) != REVIEW_FIELDS:
            raise ReplayError(f"{file} must have the columns {', '.join(REVIEW_FIELDS)}")
        entries = list(table)
    reviews = {}
    for entry in entries:
        key = entry["id"]
        if key not in inventory.rows or key in reviews:
            raise ReplayError(f"{file}: unknown or repeated row {key}")
        if not needs_reader(inventory.rows[key]["row"]):
            raise ReplayError(f"{file}: {key} is not open")
        if None in entry or not all((entry[field] or "").strip() for field in REVIEW_FIELDS):
            raise ReplayError(f"{file}: {key} needs a text in each of the "
                              f"{len(REVIEW_FIELDS)} columns")
        if entry["commit"] != revision:
            raise ReplayError(f"{file}: {key} was read at {entry['commit']}, not at {revision}")
        reviews[key] = {field: entry[field] for field in REVIEW_FIELDS[1:]}
    return reviews


def await_readers(inventory, states, reviews):
    """Keep an open row open until a reader says how its criteria are shown."""
    for key, entry in inventory.rows.items():
        if has_passed(states[key]) and needs_reader(entry["row"]) and key not in reviews:
            states[key]["awaitsReader"] = True


def all_states(inventory, reviews=()):
    shared = shared_inputs()
    outcomes = {key: row_outcome(key) for key in inventory.rows}
    unvisited = [k for k, o in outcomes.items()
                 if not is_current(o, row_inputs(inventory, k, shared))]
    if unvisited:
        raise ReplayError(f"{len(unvisited)} rows have no result for this checkout, "
                          f"starting with {unvisited[0]}. Use run first.")
    states = {key: row_state(outcome) for key, outcome in outcomes.items()}
    for key, entry in inventory.rows.items():
        if entry["row"].get("status") == "paused":
            states[key] = {"state": "paused", "steps": states[key]["steps"], "receipts": {}}
    await_readers(inventory, states, reviews)
    block_dependents(inventory, states)
    return outcomes, states


def status(_):
    """Print row states, stale reasons and the distinct work behind them."""
    outcomes, states = all_states(Inventory())
    for key, state in states.items():
        for need in state.get("needs", []):
            print(f"{key}: {need}")
        if "blockedBy" in state:
            print(f"{key}: waits for {', '.join(state['blockedBy'])}")
        if "awaitsReader" in state:
            print(f"{key}: passes and waits for a reader")
    work = defaultdict(lambda: [0, 0.0])
    for step in {s for o in outcomes.values() for s in o["steps"]}:
        entry = load_step(step)
        work[entry["kind"]][0] += 1
        work[entry["kind"]][1] += entry["seconds"]
    print(json.dumps({"states": Counter(s["state"] for s in states.values()),
                      "accepted": sum(map(is_accepted, states.values())),
                      "steps": {k: {"count": n, "seconds": round(t)}
                                for k, (n, t) in sorted(work.items())}}, indent=1))
    return 0


def fixture_files():
    """List every tracked file that is named like compiler output."""
    listed = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, text=True, check=True,
                            capture_output=True).stdout.split("\0")
    return {ROOT / name for name in listed
            if not paused(name) and (COMPILER_OUTPUT.fullmatch(Path(name).name) or generated_binding(ROOT / name))}


def committed(arguments):
    """Compare or update the committed compiler output, whether or not a check reads it.

    A file that no recipe covers fails the comparison, and so does a changed exception.
    """
    recipes = json.loads(RECIPES.read_bytes())
    origins = committed_origins(active(recipes["committed"]))
    build_compiler(origin_sources(origins))
    checkout = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT))
    compared, stale = compare_artifacts(origins,
                                        find_pinned(recipes["external"]["COMPACTC"], checkout))
    if not compared:
        raise ReplayError("no committed circuit or plan was compared")
    updated = {p: fresh for p, fresh in stale.items() if arguments.update and fresh}
    for path, fresh in sorted(updated.items()):
        path.write_bytes(fresh.read_bytes())
        print(f"updated: {path.relative_to(ROOT)}")
    failed = {p: "differs" if p.is_file() else "missing" for p in stale.keys() - updated.keys()}
    failed |= dict.fromkeys(fixture_files() - origins.keys(), "no recipe")
    for path, problem in sorted(failed.items()):
        print(f"{problem}: {path.relative_to(ROOT)}")
    print(f"{compared} committed files compared with current output, {len(origins) - compared} "
          f"exceptions checked by digest, {len(stale)} differed, {len(failed)} to correct")
    return 1 if failed else 0


def bundles(arguments):
    """Compare or record the digests of every key bundle that the test lists name."""
    inputs = [json.loads(path.read_bytes()) for path in (RECIPES, SUITES)]
    parts = bundle_parts(inputs)
    selected = [recipe for data in inputs for group in ("tests", "targets", "suites")
                for recipe in data.get(group, {}).values() if bundle_parts(recipe)]
    recorded = json.loads(BUNDLE_DIGESTS.read_text())
    with tempfile.TemporaryDirectory(dir=STATE, prefix="scratch-") as scratch:
        runner = Runner(Inventory(), Path(scratch), selected)
        current = {bundle_name(part): bundle_digests(runner.assembled(part)) for part in parts}
    if not current:
        raise ReplayError("no recipe names a key bundle")
    changed = sorted(name for name in recorded.keys() | current.keys()
                     if recorded.get(name) != current.get(name))
    for name in changed:
        print(f"{name}: was {recorded.get(name)}, is {current.get(name)}")
    if arguments.update:
        write_json(BUNDLE_DIGESTS, dict(sorted(current.items())))
    print(f"{len(current)} key bundles built, {len(changed)} differ from the recorded digests")
    return 1 if changed and not arguments.update else 0


def committed_revision(records=()):
    """Return HEAD, refusing changes that the replay would not have in common with it.

    `records` names files that the caller itself writes as results.
    """
    check_runtime_profile()
    listing = subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, text=True,
                             capture_output=True, check=True).stdout.splitlines()
    changed = [line[3:] for line in listing if line[3:] not in records]
    if changed:
        raise ReplayError(f"commit or remove local changes first: {changed[:3]}")
    return head_revision()


def refresh_receipts(inventory, states):
    """Record current source digests in local receipts that a passing named check reproduces."""
    for name in active(inventory.recipes["receiptChecks"]):
        cited = [key for key, e in inventory.rows.items() if name in e["row"]["evidence"]]
        if not cited:
            continue
        receipt = receipts.load(ROOT, name)
        if "sourceSha256" in receipt and all(has_passed(states[key]) for key in cited):
            receipt["sourceSha256"] = {f: digest_path(ROOT / f) for f in receipt["sourceSha256"]}
            write_json(ROOT / name, receipt)


def reviewed_files(row):
    """List the files that a review names for a row, with the current target profile.

    These are its evidence, its path and what its earlier result lists. The replay itself lists
    the test files.
    """
    named = dict.fromkeys([*row["evidence"], *re.split(r" -> | \+ |, ", row["path"])])
    kept = [f for f in row["result"]["files"]
            if not paused(f) and (f in named or not f.startswith(("runtime/tests/", "profiles/")))]
    return list(dict.fromkeys([*kept, *named, PROFILE]))


def bind_row(row, state, revision, reads, review=None, outcome=None):
    """Record current hashes for an accepted row. Any other row keeps its earlier result.

    `reads` maps each file that the tests of the row contain or opened to its digest.
    `review` is the decision that accepts an open row. `outcome` is the recorded observation. When
    it replaces an older outcome, the review and resolution of that older outcome go with it.
    """
    if state["state"] == "paused":
        return
    row["status"] = "accepted" if is_accepted(state) else "needs evidence"
    if is_accepted(state):
        row["result"]["subjectSha256"] = GATE["subject"](row)
        row["result"]["revision"] = revision
        row["result"]["files"] = {f: digest_path(ROOT / f) for f in reviewed_files(row)}
        row["result"]["testFiles"] = dict(sorted(reads.items()))
        if review:
            row["result"]["acceptance"] = review
            texts = {field: outcome[field] for field in ("positive", "negative")}
            if any(row["result"].get(field) != text for field, text in texts.items()):
                row["result"] |= {**texts, "review": f"Read by {review['reader']}.",
                                  "resolution": review["requiredWork"]}


def bind_observations(inventory, states):
    """Record in each observation whether its row is accepted, and the text digest if it is.

    It names the rows whose text changed, because their reviewed outcome is older than the text.
    """
    changed = []
    for key, entry in inventory.rows.items():
        subject = GATE["subject"](entry["row"])
        if is_accepted(states[key]) and entry["observation"]["subjectSha256"] != subject:
            entry["observation"]["subjectSha256"] = subject
            changed.append(key)
        if is_accepted(states[key]):
            entry["observation"]["checks"] = [name for name in entry["observation"]["checks"]
                                                if not paused(name)]
            inventory.records[entry["record"]]["observations"][key] = entry["observation"]
        inventory.records[entry["record"]]["observations"][key]["passed"] = is_accepted(states[key])
    if changed:
        print(f"{len(changed)} rows have a new text. Read their outcomes: {', '.join(changed)}")


def own_cargo_target():
    """Build tests in this state directory.

    Cargo names a program by its path in the workspace, so in a shared target directory it can
    take the program of another checkout for a current one.
    """
    check_runtime_profile()
    os.environ["CARGO_TARGET_DIR"] = str(STATE / "target")


def fresh_state(revision):
    """Give a rebind a state directory that only a rebind of the same revision can continue."""
    global STATE
    rebinds = STATE / "rebind"
    for earlier in rebinds.glob("*"):
        if earlier.name != revision:
            shutil.rmtree(earlier)
    STATE = rebinds / revision
    STATE.mkdir(parents=True, exist_ok=True)
    own_cargo_target()


def check_reviewed_replay(inventory, states, outcomes, reviews, revision):
    candidate = copy.deepcopy(inventory)
    bind_observations(candidate, states)
    for name, record in candidate.records.items():
        write_json(ROOT / name, record)
    for key, entry in candidate.rows.items():
        if is_accepted(states[key]):
            row = entry["row"]
            bind_row(row, states[key], revision, outcomes[key]["reads"], reviews.get(key), entry["observation"])
            GATE["check_result"](row)
            GATE["check_replayed"](row, states[key], revision)


def row_blockers(inventory, states, outcomes, pending, missing):
    graph = {key: entry["row"]["dependencies"] for key, entry in inventory.rows.items()}
    blockers = {}
    for key in TopologicalSorter(graph).static_order():
        entry = inventory.rows[key]
        row = entry["row"]
        state = states[key]
        if state["state"] == "paused":
            blockers[key] = ["paused"]
            continue
        paths = {"docs/compatibility/native-220.json", "docs/compatibility/native-220-replay.json",
                 entry["record"], *reviewed_files(row), *outcomes[key]["reads"],
                 *inventory.records[entry["record"]]["sharedInputs"]}
        reasons = set(missing) | {"pending: " + name for name in paths & pending.keys()}
        reasons.update(state.get("needs", []))
        if state.get("awaitsReader"):
            reasons.add("awaits reader")
        if not has_passed(state):
            reasons.add(state["state"])
        for dependency in graph[key]:
            reasons.update(blockers[dependency])
        if reasons:
            state["blockedBy"] = sorted(set(state.get("blockedBy", [])) | reasons)
        blockers[key] = sorted(reasons)
    return {"rows": blockers, "onlyR10": sum(items == ["R10"] for items in blockers.values())}


def record_blockers(path, inventory, states, outcomes, revision):
    import pending_evidence as evidence
    refresh = runpy.run_path(str(ROOT / "scripts/refresh-evidence.py"))
    graph = evidence.read(ROOT / evidence.GRAPH)
    missing = refresh["open_checks"](graph, refresh["dependency_order"](graph))["R12"]
    pending = evidence.pending(evidence.read(ROOT / evidence.LIST)["pending"])
    table = row_blockers(inventory, states, outcomes, pending, missing)
    write_json(path, {"revision": revision, "inventory": digest_path(ROOT / evidence.LIST), **table})
    print(f"Native rows blocked only by R10: {table['onlyR10']}")


def rebind(arguments):
    """Replay every row, then record current hashes for the rows whose evidence holds.

    The replay starts from an empty state directory, so it reuses no result of another run.
    It records the results even when a row fails, and then returns 1.
    An open row or a changed criterion needs a line in `--reviews` and a passing replay.
    """
    revision = committed_revision()
    reviews = load_reviews(arguments.reviews, Inventory(), revision) if arguments.reviews else {}
    fresh_state(revision)
    if (result := run(arguments)) in (OUT_OF_TIME, OUT_OF_SPACE):
        return result
    inventory = Inventory()
    outcomes, states = all_states(inventory, reviews)
    for name, record in inventory.records.items():
        record["revision"] = revision
        record["profileSha256"] = digest_path(ROOT / PROFILE)
        record["sharedInputs"] = {f: digest_path(ROOT / f) for f in record["sharedInputs"]}
    for key, entry in inventory.rows.items():
        for name, files in outcomes[key]["fixtures"].items():
            fixture = entry["suite"]["fixtures"][name]
            fixture |= {"sourceSha256": digest_path(ROOT / fixture["source"]),
                        "artifacts": files}
    refresh_receipts(inventory, states)
    if blockers := getattr(arguments, "blockers", None):
        check_reviewed_replay(inventory, states, outcomes, reviews, revision)
        record_blockers(Path(blockers), inventory, states, outcomes, revision)
    bind_observations(inventory, states)
    for name, record in inventory.records.items():
        write_json(ROOT / name, record)
    for key, entry in inventory.rows.items():
        bind_row(entry["row"], states[key], revision, outcomes[key]["reads"], reviews.get(key),
                 entry["observation"])
    write_json(TABLE, inventory.table)
    if "rows" in inventory.table:
        write_table_summary(inventory.table["rows"])
        clear_completed_withdrawals(inventory.table["rows"], revision)
    if STATUS.is_file():
        for key, prior in json.loads(STATUS.read_bytes())["rows"].items():
            if key in states and states[key]["state"] == prior.get("state") == "paused":
                states[key] = prior
            elif key in states and "history" in prior:
                states[key]["history"] = prior["history"]
    write_json(STATUS, {"version": 1, "revision": revision, "rows": states})
    print(json.dumps(Counter(s["state"] for s in states.values())))
    return result


def main():
    if sys.argv[1:2] == ["shim"]:
        return shim_main(sys.argv[2], sys.argv[3:])
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.set_defaults(rows=None, changed=None)
    commands = parser.add_subparsers(dest="action", required=True)
    replay = commands.add_parser("run")
    replay.add_argument("--rows", nargs="+")
    replay.add_argument("--changed", nargs="+")
    binding = commands.add_parser("rebind")
    binding.add_argument("--blockers", metavar="FILE")
    binding.add_argument("--reviews", metavar="FILE", help="tab-separated decisions on open rows")
    for command in (replay, binding):
        command.add_argument("--budget", type=int, default=0)
        command.add_argument("--min-free", type=int, default=0, metavar="GIB")
    commands.add_parser("status")
    for name in ("committed", "bundles"):
        commands.add_parser(name).add_argument("--update", action="store_true")
    arguments = parser.parse_args()
    STATE.mkdir(parents=True, exist_ok=True)
    return {"run": run, "status": status, "rebind": rebind,
            "committed": committed, "bundles": bundles}[arguments.action](arguments)


def shim_main(name, arguments):
    if name == "mktemp":
        # Recorded commands place scratch directories in the checkout. Keep them with the run.
        place = os.environ["TMPDIR"]
        flags = [a for a in arguments if a.startswith("-")]
        os.execv(real_tool("mktemp"), ["mktemp", *flags, f"{place}/check.XXXXXXXX"])
    try:
        return 0 if shim(name, arguments) else 1
    except (ReplayError, OSError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ReplayError as error:
        sys.exit(str(error))
