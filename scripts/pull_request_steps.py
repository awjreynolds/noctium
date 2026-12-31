"""Read from the workflow files what a pull request runs, and execute nothing.

The tables below are the whole vocabulary. Each key, action, shell, folder, variable, installation,
command and path pattern is compared with them. `Reading.unknown` names everything else.
"""
import glob
import json
import re
import shlex
import subprocess
from functools import lru_cache
from typing import NamedTuple

WORKFLOWS = ".github/workflows"
QUERY = """
walk = lambda do |node|
  own = node.is_a?(Psych::Nodes::Mapping) ? node.children.each_slice(2).map { |key, _| key.respond_to?(:value) ? key.value : "?" } : []
  own.select { |key| own.count(key) > 1 || key == "<<" }.uniq + (node.children || []).flat_map(&walk)
end
puts JSON.generate(ARGV.to_h { |file|
  text = File.read(file)
  stream = YAML.parse_stream(text)
  [file, [YAML.safe_load(text, aliases: true), walk.call(stream) + (stream.children.size > 1 ? ["---"] : [])]]
})
"""
HOSTED_ONLY = ("concurrency", "name", "permissions", "timeout-minutes")
WORKFLOW_KEYS = {"name", "true", "permissions", "concurrency", "jobs"}
EVENTS = {"pull_request", "push", "workflow_dispatch", "schedule"}
JOB_KEYS = {"name", "if", "env", "runs-on", "timeout-minutes", "steps"}
RUN_KEYS = {"name", "if", "run", "shell", "env", "working-directory"}
USES_KEYS = {"uses", "with"}
PERMISSIONS = ({"contents": "read"}, {"contents": "read", "actions": "read"})
TOKEN = {"GH_TOKEN": "${{ github.token }}"}
COMPUTER = "ubuntu-24.04"
LAST_JOB = {
    "if": "${{ always() }}", "runs-on": COMPUTER,
    "steps": [{"env": {"RESULTS": "${{ join(needs.*.result, ' ') }}"}, "run": '[ "$RESULTS" = "success success success success" ]'}],
}
SHELLS = {None: ("-e",), "bash": ("-eo", "pipefail")}
FOLDERS = {".", "runtime"}
VARIABLES = {"UV_LOCKED", "RUSTUP_TOOLCHAIN"}
CONDITIONS = {
    "github.event_name == 'pull_request'": True,
    "github.event_name == 'workflow_dispatch'": False,
    "github.ref == 'refs/heads/main' || github.event_name == 'pull_request'": True,
    "github.ref == 'refs/heads/main'": False,
    "${{ !cancelled() }}": True,
}
ACTIONS = {
    "actions/checkout": [{"persist-credentials": False}, {"persist-credentials": False, "fetch-depth": 0}],
    "actions/setup-node": [{"node-version": "24", "package-manager-cache": False}],
    "actions/upload-pages-artifact": [{"path": "build/noctium-site"}],
    "leanprover/lean-action": [{"auto-config": False, "build": False, "test": False, "lint": False,
                                "use-mathlib-cache": False, "use-github-cache": False}],
}
PROBES = {
    "Node 24": "node --version | grep '^v24[.]'",
    "uv 0.14.0": "uv --version | grep '^uv 0[.]14[.]0'",
    "Rust 1.100.0": "rustup run 1.100.0 rustc --version | grep '1[.]100[.]0 '",
    "Clippy": "cargo clippy --version",
    "Pandoc 3.9.0.2": "pandoc --version | grep -x 'pandoc 3.9.0.2'",
}
PANDOC = "https://github.com/jgm/pandoc/releases/download/3.9.0.2/pandoc-3.9.0.2-linux-amd64.tar.gz"
INSTALLATIONS = (
    ("uv 0.14.0", ".", ("pipx install uv==0.14.0",)),
    ("Rust 1.100.0", ".", ("rustup toolchain install 1.100.0 --profile minimal --no-self-update",)),
    ("Clippy", "runtime", ("rustup component add clippy",)),
    ("Pandoc 3.9.0.2", "${{ runner.temp }}", (
        f"curl --fail --silent --show-error --location --retry 3 {PANDOC} -o pandoc.tar.gz",
        "echo 'a69abfababda8a56969a254b09f9553a7be89ddec00d4e0fe9fd585d71a67508  pandoc.tar.gz' | sha256sum -c",
        "tar -xzf pandoc.tar.gz pandoc-3.9.0.2/bin/pandoc",
        'echo "$RUNNER_TEMP/pandoc-3.9.0.2/bin" >> "$GITHUB_PATH"')),
)
COMMANDS = (
    r"python3(\.12)?( -B)?( -m unittest)? (tests|sdk|scripts)/\S+\.py( .*)?",
    r"python3 -m py_compile \./\$file",
    r"uv run --project scripts/code_rules( --locked)? python -B( -m unittest)? tests/\S+\.py",
    r"uv run --project scripts/code_rules scripts/check-code-rules\.py \$@",
    r"node( --test)?( (tests|scripts|sdk)/\S+\.(mjs|ts))+",
    r"npm ci --prefix (scripts/preview|sdk/typescript) --ignore-scripts --no-audit --no-fund",
    r"cargo clippy --locked --workspace --all-features --lib --bins",
    r"cargo \+1\.100\.0 check --locked --workspace --all-features --all-targets",
    r"tests/example-tests\.sh",
    r"sh examples/CheckIn/build\.sh",
    r"tests/installed-paths\.sh",
    r"bash -n \./\$file",
    r"git (diff|cat-file) .*",
    r"read -r -d  file",
    r"set -- --base HEAD\^1",
    r"\[ \$GITHUB_EVENT_NAME !?= pull_request \]",
)
SETUP = ("set -- ", "[ ")
OPENING, CLOSING = {"if", "then", "while", "do", "IFS="}, {"fi", "done", "esac"}
UNREADABLE = r"\$\{\{.*?\}\}|\$\(|`|\$\{?(?:GITHUB|RUNNER)_(?!EVENT_NAME\b)\w+"
SEGMENT = r"(?:\*\*|(?:[\w.-]|\*(?!\*))+)"


class Step(NamedTuple):
    job: str
    name: str
    blocks: tuple
    folder: str
    shell: tuple
    env: dict
    needs: tuple


class Command(NamedTuple):
    label: str
    mark: str
    step: Step
    text: str
    after: tuple = ()

    @property
    def key(self):
        return self.mark, self.step.folder, self.step.shell, tuple(sorted(self.step.env.items()))


def matches(name, pattern):
    form = re.escape(pattern).replace(r"\*\*/", "(?:.*/)?").replace(r"\*\*", ".*").replace(r"\*", "[^/]*")
    return re.fullmatch(form, name) is not None


@lru_cache(None)
def blocks(text):
    """Split a shell text into its top level commands. `bash -n` reads and never executes."""
    waiting, found = [], []
    for line in text.splitlines():
        if not waiting and (not line.strip() or line.lstrip().startswith("#")):
            continue
        waiting.append(line)
        block = "\n".join(waiting)
        if not line.endswith("\\") and not subprocess.run(
                ["bash", "-n", "-c", block], capture_output=True, check=False, env={"PATH": "/usr/bin:/bin"}).returncode:
            found.append(block)
            waiting = []
    if waiting:
        raise ValueError(f"the shell text {waiting[0]!r}")
    return tuple(found)


def programs(block):
    """Return each command that a block starts, as its words without quotes."""
    text = "\n".join(line for line in block.replace("\\\n", " ").splitlines() if not line.lstrip().startswith("#"))
    lexer = shlex.shlex(text, posix=True, punctuation_chars=";&|()<>\n")
    lexer.whitespace, lexer.whitespace_split, lexer.commenters = " \t", True, ""
    found, words, place = [], [], "start"
    for token in [*lexer, "\n"]:
        if token and not token.strip(";&|()<>\n"):
            sign = token.strip("\n")
            if sign not in {"", ";", ";;", "|", "||", "&&", ")"}:
                raise ValueError(f"the shell sign {sign!r}")
            if words and sign != ")":
                found.append(" ".join(words))
            words, place = [], "start"
        elif place == "start" and token in OPENING:
            continue
        elif place == "start" and token in {"for", "case"} | CLOSING:
            place = "skip"
        elif place != "skip":
            words.append(token)
            place = "words"
    return found


def unread(block):
    """Return what in a block is outside the vocabulary."""
    found = re.findall(UNREADABLE, block)
    try:
        started = programs(block)
    except ValueError as error:
        return [*found, str(error)]
    return found + [f"the command {line!r}" for line in started
                    if not any(re.fullmatch(form, line, re.DOTALL) for form in COMMANDS)]


class Reading:
    """What the workflow files run for a pull request, and what in them is outside the vocabulary."""

    def __init__(self, documents, changed):
        self.unknown, self.every, self.actions, self.filters, self.started = [], [], [], {}, set()
        for file, (document, repeated) in documents.items():
            name = file.rsplit("/", 1)[-1]
            for key in repeated:
                self.note(name, f"the repeated or merged key {key!r}")
            try:
                events = document["true"]
                self.keys(name, events, EVENTS)
                if "pull_request" in events:
                    self.workflow(name, document, events, changed)
            except (AttributeError, KeyError, TypeError) as error:
                self.note(name, f"its form ({type(error).__name__}: {error})")
        self.steps = [step for step in self.every if step.job.split(":")[0] in self.started]

    def note(self, where, what):
        self.unknown.append(f"{where}: {what}")

    def keys(self, where, item, known, required=()):
        for key in item.keys() - known:
            self.note(where, f"the key {key!r}")
        for key in set(required) - item.keys():
            self.note(where, f"no key {key!r}")

    def holds(self, where, item):
        condition = item.get("if")
        if "if" in item and condition not in CONDITIONS:
            self.note(where, f"the condition {condition!r}")
        return CONDITIONS.get(condition, True)

    def workflow(self, name, document, events, changed):
        self.keys(name, document, WORKFLOW_KEYS, {"jobs"})
        if document.get("permissions", PERMISSIONS[0]) not in PERMISSIONS:
            self.note(name, f"the permissions {document['permissions']}")
        if "push" in events:
            push = events["push"] or {}
            self.keys(f"{name}:push", push, {"branches", "paths"})
            if push.get("branches") != ["main"]:
                self.note(f"{name}:push", f"the branches {push.get('branches')}")
        if self.starts(name, events["pull_request"] or {}, changed):
            self.started.add(name)
        jobs = document.get("jobs") or {}
        for key, job in jobs.items():
            if "needs" in job and CONDITIONS.get(job.get("if"), True):
                self.last(f"{name}:{key}", job, [part for part in jobs if part != key and CONDITIONS.get(jobs[part].get("if"), True)])
            elif self.holds(f"{name}:{key}", job):
                self.job(f"{name}:{key}", job, TOKEN if "actions" in document.get("permissions", ()) else None)

    def starts(self, name, rule, changed):
        """Whether a pull request with these changed files starts a workflow with this filter."""
        self.filters[name] = rule
        self.keys(f"{name}:pull_request", rule, {"paths", "paths-ignore"})
        if len(rule) > 1:
            self.note(f"{name}:pull_request", "two filters together")
        for key, forms in rule.items():
            if not isinstance(forms, list) or not forms:
                self.note(f"{name}:pull_request", f"the {key} {forms!r}")
                rule[key] = []
            for form in rule[key]:
                if not re.fullmatch(f"{SEGMENT}(/{SEGMENT})*", str(form)):
                    self.note(f"{name}:pull_request", f"the path pattern {form!r}")
        if "paths" in rule:
            return any(matches(file, str(form)) for file in changed for form in rule["paths"])
        ignored = rule.get("paths-ignore", ())
        return not changed or any(not any(matches(file, str(form)) for form in ignored) for file in changed)

    def last(self, where, job, parts):
        """Read a job that runs nothing itself and passes only when every other job succeeded."""
        rest = {key: value for key, value in job.items() if key not in (*HOSTED_ONLY, "needs")}
        rest["steps"] = [{key: value for key, value in step.items() if key != "name"} for step in job.get("steps") or ()]
        if rest != LAST_JOB or job["needs"] != parts:
            self.note(where, "a job with needs that is not the last one of all parts")
        self.actions.append(f"{where} requires every part")

    def job(self, where, job, token):
        self.keys(where, job, JOB_KEYS, {"runs-on", "steps"})
        if job.get("runs-on", COMPUTER) != COMPUTER:
            self.note(where, f"the computer {job['runs-on']!r}")
        if job.get("env") != token:
            self.note(where, f"the environment {job.get('env')}, not {token}")
        needs = ()
        for number, raw in enumerate(job.get("steps") or (), 1):
            place = f"{where}: step {number}"
            if "uses" in raw:
                self.action(place, where, raw)
                needs += ("Node 24",) if raw["uses"].startswith("actions/setup-node@") else ()
            elif self.holds(place, raw):
                needs = self.run(place, where, raw, needs)

    def action(self, place, where, raw):
        self.keys(place, raw, USES_KEYS)
        name, _, version = raw["uses"].partition("@")
        inputs = json.dumps(raw.get("with"), sort_keys=True)
        shown = f"{raw['uses']} {inputs}"
        known = [json.dumps(item, sort_keys=True) for item in ACTIONS.get(name, ())]
        if inputs not in known or not re.fullmatch("[0-9a-f]{40}", version):
            self.note(place, f"the action {shown}")
        self.actions.append(f"{where} {shown}")

    def run(self, place, where, raw, needs):
        self.keys(place, raw, RUN_KEYS, {"run"})
        text, shell, env = str(raw.get("run", "")), raw.get("shell"), raw.get("env", {})
        folder = raw.get("working-directory", ".")
        if shell not in SHELLS:
            self.note(place, f"the shell {shell!r}")
        for key, value in env.items():
            if key not in VARIABLES or not isinstance(value, str) or "${{" in value:
                self.note(place, f"the variable {key}={value!r}")
        try:
            waiting = blocks(text)
        except ValueError as error:
            self.note(place, str(error))
            waiting = (text,)
        found, foreign = [], False
        while waiting:
            tool, size = next(((tool, len(lines)) for tool, at, lines in INSTALLATIONS
                               if at == folder and waiting[:len(lines)] == lines), (None, 1))
            if tool:
                needs += (tool,)
                found.append(PROBES[tool])
            else:
                foreign = True
                found.append(waiting[0])
                for what in unread(waiting[0]):
                    self.note(place, what)
            waiting = waiting[size:]
        if folder not in FOLDERS:
            if foreign:
                self.note(place, f"the folder {folder!r}")
            folder = "."
        self.every.append(Step(where, raw.get("name") or text.partition("\n")[0], tuple(found), folder,
                               SHELLS.get(shell, ("-e",)), env, needs))
        return needs


def read(root, changed):
    """Read every workflow file below a folder, for a pull request with these changed files."""
    files = sorted(str(path.relative_to(root)) for path in (root / WORKFLOWS).glob("*") if path.suffix in {".yml", ".yaml"})
    return Reading(json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e", QUERY, *files], cwd=root)), changed)


def expanded(words, root):
    """Return the test files of literal paths, braces and globs, or nothing for any other syntax."""
    files, waiting = [], words.split()
    while waiting:
        word = waiting.pop(0)
        if not re.fullmatch(r"(?:tests|sdk)/[\w./*{},-]+", word):
            return []
        if brace := re.search(r"\{([^{}]*,[^{}]*)\}", word):
            waiting[:0] = [word[:brace.start()] + part + word[brace.end():] for part in brace[1].split(",")]
        elif "{" in word or "}" in word:
            return []
        else:
            files += sorted(glob.glob(word, root_dir=root)) or [word]
    return files


def commands(steps, root):
    """Return each command of the steps once. A list of test files becomes one command for each file.

    A command waits for each package installation before it in its job.
    """
    tools = {probe: tool for tool, probe in PROBES.items()}
    found, installed = {}, {}
    for step in steps:
        setup = ""
        for block in step.blocks:
            line = " ".join(block.replace("\\\n", " ").split())
            if block in tools:
                new = [Command(tools[block], f"{step.job} {tools[block]}", step, block)]
            elif not unread(block) and all(part.startswith(SETUP) for part in programs(block)):
                setup += block + "\n"
                continue
            else:
                listed = re.fullmatch(r"([\w./ -]* (?:-m unittest|scripts/run-python-tests\.py)) (.*)", line)
                files = expanded(listed[2], root) if listed and "\n" not in block.replace("\\\n", " ") else []
                texts = {file: f"{setup}{listed[1]} {file}" for file in files} or {
                    re.sub(r"(?:python3(?:\.12)?|ruby|bash|node) (?:-B )?(?:--test )?", "", line): setup + block}
                new = [Command(label, text, step, text, installed.get(step.job, ())) for label, text in texts.items()]
            for command in new:
                found.setdefault(command.key, command)
            if line.startswith("npm ci"):
                installed[step.job] = (*installed.get(step.job, ()), new[0].key)
    return list(found.values())


def narrowed(name, before, after):
    """Return the path patterns for which a workflow starts on the base and no longer here."""
    lost = [form for form in after.get("paths-ignore", ()) if form not in before.get("paths-ignore", ())]
    if "paths" in after:
        lost += [form for form in before.get("paths", ["every other file"]) if form not in after["paths"]]
    return [f"{name} for {form}" for form in lost]


def dropped(before, after, root):
    """Return what the base runs and this change does not. A command whose file is gone does not count."""
    kept = {command.mark for command in commands(after.every, root)}
    lost = [command.label for command in commands(before.every, root) if command.mark not in kept
            and all((root / word).exists() for word in re.findall(r"[\w./-]+\.(?:py|sh|mjs|ts|rb)\b", command.label))]
    lost += [action for action in before.actions if action not in after.actions]
    for name in before.filters.keys() & after.filters.keys():
        lost += narrowed(name, before.filters[name], after.filters[name])
    lost += [what for what in before.unknown if ": the command " not in what]
    return list(dict.fromkeys(lost))
