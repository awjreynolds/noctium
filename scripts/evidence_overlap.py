import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import threading
import time

from cargo_target import use_checkout_target

SANDBOX = Path("/usr/bin/sandbox-exec")
TOOL_PROGRAM = Path(__file__).with_name("evidence_tool.py")
SHARED = {"cargo": str(use_checkout_target(".", {})), "native-220": "build/native-220"}
CODE = (".py", ".sh", ".mjs", ".js", ".ts", ".mts", ".rs", ".lean")
WORDS = re.compile(r"[\w.-]+")
SCHEDULER = {"evidence-steps.sh", "refresh-evidence.py", "evidence_hosted.py", "evidence_overlap.py",
             "evidence_pins.py", "evidence_start.py", "evidence_touch.py"}
CALLED = re.compile(r"[\w.-]+\.(?:py|sh|mjs|js|mts|ts|rs|lean)\b")
IMPORTED = re.compile(r"^\s*(?:from|import) ([\w., ]+)", re.M)
MODULE = re.compile(r"\b(?:proofs|contracts|tests|examples|Noctium)(?:\.\w+)*\.(\w+)")
TOOL = re.compile(r"\b(proof|replay) ([\w-]+)")
UNCHANGED = ("Noctium", "examples", "proofs", "profiles", "runtime/src", "runtime/examples")
RECORD_PINS = "scripts/record-pins"
RUST_PIN = re.compile(r'include_str!\("(?:\.\./)*scripts/record-pins/[\w.-]+"\)')
LEDGER_SLOTS = 2
UNMEASURED = 600


def heavy_slots(free, gib=1024 ** 3):
    return 5 if free >= 70 * gib else int(free >= 60 * gib)


def seconds(node):
    found = re.findall(r"(?<![\w.])(\d+(?:\.\d+)?)(?:\.\.(\d+))?", str(node.get("seconds", "")))
    if node.get("not_run"):
        return 0
    return sum(float(high or low) for low, high in found) or (5 if node.get("light") else UNMEASURED)


def remaining(graph, order):
    chain = {}
    for name in reversed(order):
        after = [chain[other] for other in chain if name in graph[other]["after"]]
        chain[name] = seconds(graph[name]) + max(after, default=0)
    return chain


def commands(driver):
    return dict(re.findall(r"^  (R[\w-]+)\)(.*?);;", driver, re.M | re.S))


class Reads:
    def __init__(self, root, graph, driver, files):
        self.root, self.graph, self.commands = root, graph, commands(driver)
        self.files = {f: (root / f).read_text(errors="replace") for f in files
                      if f.endswith(CODE) and Path(f).name not in SCHEDULER and (root / f).is_file()}
        self.named = {}
        for file in self.files:
            self.named.setdefault(Path(file).name, set()).add(file)
        self.outputs = {}
        for name, node in graph.items():
            for output in node["outputs"]:
                self.outputs.setdefault(Path(output).name, set()).add(name)
        self.pins = {Path(output).name for node in graph.values() for output in node["outputs"]
                     if Path(output).parent == Path(RECORD_PINS)}
        self.rust = [f for f in self.files if f.endswith(".rs")]
        self.calls, self.uses = {}, {}

    def names(self, text):
        names = set(CALLED.findall(text))
        for line in IMPORTED.findall(text):
            names |= {f"{word}.py" for word in WORDS.findall(line.replace(".", " "))}
        return names | {f"{name}.lean" for name in MODULE.findall(text)}

    def called(self, text):
        names = self.names(text)
        return set().union(*(self.named[name] for name in names & self.named.keys()))

    def command_text(self, name):
        text = self.commands.get(name, "")
        for tool, called in TOOL.findall(text):
            text += "\nreplay-native-220.py" if tool == "replay" else f"\n{called}.py"
        return text

    def commanded(self, name):
        return self.called(self.command_text(name))

    def depths(self, name):
        """Return each file that a step names, directly or through another file, with its distance."""
        waiting, found, depth = self.commanded(name), {}, 0
        while waiting:
            found.update(dict.fromkeys(waiting, depth))
            for file in waiting - self.calls.keys():
                self.calls[file] = {other for other in self.called(self.files[file])
                                    if not file.endswith((".lean", ".rs"))
                                    or Path(other).suffix == Path(file).suffix}
            waiting = set().union(*(self.calls[file] for file in waiting)) - found.keys()
            depth += 1
        return found

    def closure(self, name):
        return set(self.depths(name))

    def used(self, file):
        if file not in self.uses:
            text = self.files[file]
            self.uses[file] = set(WORDS.findall(text)) & self.outputs.keys()
            if file.endswith(".rs"):
                text = RUST_PIN.sub("", text)
            if RECORD_PINS in text:
                self.uses[file] |= self.pins
        return self.uses[file]

    def compiled(self, file, named):
        parts = Path(file).parts
        if parts[:2] == ("runtime", "tests"):
            return Path(parts[2]).stem in {"common", *named}
        return "tests" not in parts or "--lib" in named

    def owners(self, name):
        text, files = self.commands.get(name, ""), self.closure(name)
        if "cargo" in self.graph[name].get("overlap", ()):
            texts = [text, *(self.files[f] for f in files if not f.endswith((".lean", ".rs")))]
            named = set().union(*(WORDS.findall(t) for t in texts))
            files = files.union(f for f in self.rust if self.compiled(f, named))
        words = (set(WORDS.findall(text)) & self.outputs.keys()).union(*(self.used(f) for f in files))
        return set().union(*(self.outputs[word] for word in words)) - {name}


def writes(node):
    return bool(node["outputs"]) and not node.get("compares")


class Overlap:
    def __init__(self, graph, owners, sandboxed=None):
        self.graph = graph
        self.owners = owners
        self.sandboxed = SANDBOX.is_file() if sandboxed is None else sandboxed
        self.ancestors = {}
        self.known = {}

    def before(self, name):
        if name not in self.ancestors:
            parents = self.graph[name]["after"]
            self.ancestors[name] = set(parents).union(*(self.before(p) for p in parents))
        return self.ancestors[name]

    def shares(self, name):
        node = self.graph[name]
        return self.sandboxed and "overlap" in node and not node.get("exclusive")

    def apart(self, one, two):
        pair = (one, two)
        if pair not in self.known:
            self.known[pair] = self.reason(one, two)
        return self.known[pair]

    def reason(self, one, two):
        first, second = self.graph[one], self.graph[two]
        for name in (one, two):
            if not self.shares(name):
                return f"{name} runs alone"
        if one in self.before(two) or two in self.before(one):
            return "ordered"
        if first.get("port") and first.get("port") == second.get("port"):
            return f"port {first['port']}"
        if shared := set(first["overlap"]) & set(second["overlap"]) & SHARED.keys():
            return f"both use {', '.join(sorted(shared))}"
        if set(first["outputs"]) & set(second["outputs"]):
            return "both own an output"
        for name, other in ((one, two), (two, one)):
            if writes(self.graph[other]):
                if "tree" in self.graph[name]["overlap"]:
                    return f"{name} needs a clean tree and {other} writes"
                if other in self.owners(name):
                    return f"{name} names an output of {other}"
        return ""

    def profile(self, name, root):
        node, unread, unwritten = self.graph[name], set(), set()
        for other, step in self.graph.items():
            if other != name or node.get("compares"):
                unwritten.update(step["outputs"])
            if other != name and writes(step) and not self.apart(name, other):
                unread.update(step["outputs"])
        folders = [*UNCHANGED, *(path for tag, path in SHARED.items() if tag not in node["overlap"])]
        root = root.resolve()

        def rule(action, kind, paths):
            names = " ".join(f"({kind} {json.dumps(str(root / path))})" for path in sorted(paths))
            return f"(deny {action} {names})" if names else ""
        return "\n".join(["(version 1)", "(allow default)", rule("file-read-data", "literal", unread),
                          rule("file-write*", "literal", unwritten), rule("file-write*", "subpath", folders)])


def tools(folder, root, graph, lock):
    folder.mkdir()
    programs = {name: path for name in ("git", "lake") if (path := shutil.which(name))}
    for name in programs:
        (folder / name).symlink_to(TOOL_PROGRAM)
    outputs = sorted(p for node in graph.values() if writes(node) for p in node["outputs"])
    (folder / "settings.json").write_text(json.dumps(
        dict(programs=programs, root=str(root.resolve()), outputs=outputs, lock=str(lock))))


class Board:
    def __init__(self, overlap=None):
        self.lock = threading.RLock()
        self.overlap = overlap
        self.running, self.crossed, self.faults = {}, {}, {}
        self.proof_steps = {}
        self.writer_passes = {}
        self.hosted = {}
        self.native_review = None
        self.head = None

    def start(self, name, node, head):
        with self.lock:
            if not self.running:
                self.head = head
            self.crossed[name] = set(self.running)
            for other in self.running:
                self.crossed[other].add(name)
            self.running[name] = node
            self.faults.pop(name, None)

    def stop(self, name):
        with self.lock:
            self.running.pop(name, None)

    def allowed(self, *skipped):
        return {path for name, node in self.running.items() if name not in skipped
                for path in node["outputs"] + node.get("prepare", [])}

    def judge(self, name, head, updates, log):
        if head != self.head:
            return "HEAD changed during step"
        if foreign := sorted(updates - self.allowed()):
            for other in self.running:
                self.faults.setdefault(other, f"undeclared changes {foreign[:3]} while "
                                              f"{', '.join(sorted(self.running))} ran")
        if name in self.faults:
            return self.faults[name]
        writers = sorted(n for n in self.crossed[name] if writes(self.overlap.graph[n])) if self.overlap else []
        if writers and log.is_file():
            return f"read the Git tree while {', '.join(writers)} wrote, see {log}"
        return ""


def fits(name, node, running, capacity, overlap):
    if not node.get("light") and sum(not n.get("light") for n in running.values()) >= capacity:
        return False
    if node.get("port") and sum(bool(n.get("port")) for n in running.values()) >= LEDGER_SLOTS:
        return False
    return not any(overlap.apart(name, other) for other in running)


class Quiet:
    def __init__(self, slots):
        self.slots, self.flag, self.owner = slots, slots / "QUIET", None

    def busy(self):
        for path in self.slots.glob("slot-*"):
            with path.open("a") as handle:
                try:
                    fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    return True
        return False

    def __enter__(self):
        if os.environ.get("NOCTIUM_REFRESH_QUIET") and self.slots.is_dir():
            try:
                handle = self.flag.open("x")
            except FileExistsError:
                pass
            else:
                self.owner = handle
            try:
                if self.owner:
                    try:
                        self.owner.write(str(Path.cwd().resolve()) + "\n")
                        self.owner.flush()
                    except OSError as error:
                        raise RuntimeError(f"cannot write QUIET owner at {self.flag}: {error}") from error
                while self.busy():
                    time.sleep(1)
            except BaseException:
                self.release()
                raise

    def release(self):
        if self.owner:
            with self.owner as handle:
                self.owner = None
                try:
                    if os.path.samefile(handle.fileno(), self.flag):
                        self.flag.unlink()
                except FileNotFoundError:
                    pass

    def __exit__(self, *_):
        self.release()
