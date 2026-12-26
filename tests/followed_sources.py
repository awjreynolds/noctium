"""Find the source files that a replay program uses, without running it.

The follower does not look inside the PROOF_CHECKS. They check the proof evidence of the
operation, and a run uses only their verdict.

NOT_USED lists the files that a followed program names and that the run of a host does not use:
- The review record holds signatures that a person adds after the run. No report can bind it.
- For Node, check-replay-package.py and replay-typescript-rust-k7.py name the proof edition and
  the Chrome files in functions for their own commands.
- The iPhone run loads the Android program with the others and never calls it.
"""
import ast
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
CODE = ("runtime/", "scripts/", "sdk/")
FOLDERS = (ROOT, ROOT / "scripts/proofs", ROOT / "sdk/typescript/test")
REPLAY = "scripts/proofs/replay-sdk-host-conformance.py"
EDITION = "scripts/proofs/check-sdk-scalar-edition.py"
REVIEW = "sdk/typescript/test/scalar_review.py"
PROOF_CHECKS = {EDITION, REVIEW, "scripts/proofs/check-sdk-supplement.py",
                "sdk/typescript/test/check-scalar-profile.py"}
NOT_USED = {
    **dict.fromkeys(("rust", "cpp", "browser", "swift-macos", "swift-ios-simulator",
                     "android-emulator", "android-device"), {REVIEW}),
    "node": {REVIEW, EDITION, "sdk/web/tests/proof-replay.py", "sdk/web/tests/chrome_profile.py"},
    "swift-ios-device": {
        REVIEW, "scripts/proofs/native_k7_android.py",
        "runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json"},
}
SHELL_FILE = re.compile(r'^\s*(?:source|\.)\s+"?(?:\$\w+/)?([^"\s]+)', re.MULTILINE)
RUST_FILE = re.compile(r'(?:#\[path\s*=\s*|include_(?:str|bytes)!\(\s*)"([^"]+)"')


def functions(tree):
    return {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}


def reached(defined, entries):
    """The named functions and every function of the same file that they name."""
    waiting, found = [name for name in entries if name in defined], set()
    while waiting:
        name = waiting.pop()
        if name not in found:
            found.add(name)
            waiting += [part.id for part in ast.walk(defined[name])
                        if isinstance(part, ast.Name) and part.id in defined]
    return found


def source_list(node):
    """A list of digested files names them, but does not use them."""
    return isinstance(node, ast.Assign) and any(
        isinstance(target, ast.Name) and target.id.endswith("_SOURCE") for target in node.targets)


def own_start(node):
    """The code of a file that another program does not run when it loads the file."""
    return (isinstance(node, ast.FunctionDef) and node.name == "main"
            or isinstance(node, ast.If) and "__name__" in ast.unparse(node.test))


def literals(node):
    """Name imported modules and strings. In a function only names of programs count."""
    for part in ast.walk(node):
        if isinstance(part, ast.Import):
            yield from (row.name.replace(".", "/") + ".py" for row in part.names)
        elif isinstance(part, ast.ImportFrom) and part.module and not part.level:
            yield part.module.replace(".", "/") + ".py"
        elif isinstance(part, ast.Constant) and type(part.value) is str:
            if part.value.endswith(".py") or not isinstance(node, ast.FunctionDef):
                yield part.value


def located(name, folders):
    """Return the path of a named source file of this repository, or None."""
    if not 0 < len(name) < 200 or "\n" in name:
        return None
    for folder in folders:
        if (folder / name).is_file():
            path = str((folder / name).resolve().relative_to(ROOT))
            return path if path.startswith(CODE) else None
    return None


def used_files(name, entries=None):
    """Return the files that one file uses. With entries, only those functions of it run."""
    path = ROOT / name
    if path.suffix == ".rs":
        return {located(row, [path.parent]) for row in RUST_FILE.findall(path.read_text())} - {None}
    if path.suffix == ".sh":
        rows = SHELL_FILE.findall(path.read_text())
        return {located(row, [path.parent, ROOT]) for row in rows} - {None}
    if path.suffix != ".py":
        return set()
    tree = ast.parse(path.read_text())
    defined = functions(tree)
    runs = defined.keys() if entries is None else reached(defined, entries)
    code = [node for node in tree.body if not source_list(node)
            and (node.name in runs if isinstance(node, ast.FunctionDef) else True)
            and (entries is not None or not own_start(node))]
    names = {row for node in code for row in literals(node)}
    return {located(row, [path.parent, *FOLDERS]) for row in names} - {None}


def follow(starts):
    """Follow every import, load and compiled file. Do not look inside a proof check.

    The functions that run one host count only when host_files names that host.
    """
    waiting, found = list(starts), set()
    while waiting:
        name = waiting.pop()
        if name not in found:
            found.add(name)
            if name not in PROOF_CHECKS:
                waiting += used_files(name, {"main"} if name == REPLAY else None)
    return found


def bound(check, host):
    return *check["COMMON_SOURCE"], *check["HOST_SOURCE"][host]


def host_programs(check, host):
    """Return the Rust tests and examples and the package script that a host report binds."""
    listed = [ROOT / name for name in bound(check, host)
              if name.startswith(("runtime/tests", "runtime/examples"))]
    packages = {f"{name}/package.sh" for name in bound(check, host)
                if (ROOT / name / "package.sh").is_file()}
    files = {file for path in listed for file in (path.rglob("*.rs") if path.is_dir() else [path])}
    return packages | {str(file.relative_to(ROOT)) for file in files if file.suffix == ".rs"}


def host_files(check, host):
    """Return every file that the conformance run of one host uses.

    The browser run reads the summary that localnet.py wrote.
    """
    runner = runpy.run_path(str(ROOT / REPLAY))["RUNNERS"][host].__name__
    starts = used_files(REPLAY, {"main", runner}) | host_programs(check, host) | {REPLAY}
    return follow(starts | ({"sdk/typescript/test/localnet.py"} if host == "browser" else set()))


def unbound(check, host, used):
    """Return the used files that no source entry of the host covers."""
    entries = bound(check, host)
    return {name for name in used
            if not any(name == path or name.startswith(path + "/") for path in entries)}
