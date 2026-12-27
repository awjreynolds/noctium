import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

OWNERS = {
    "foundation-syntax": ("R6-b", "foundation-syntax"),
    "foundation-supplement": ("R6-b", "foundation-supplement"),
    "observer": ("R6-e", "observer-policy"),
    "mint-record": ("R6-f", "operation-policy"),
    "claim-record": ("R6-f", "operation-policy"),
    "corpus": ("R6-f", "proof-corpus"),
    "sdk-boundaries": ("R6-i", "sdk-boundaries"),
    "sdk-operations": ("R8", "sdk-scalar"),
    "mint-profile-model": ("R6-g", "mint-profile"),
    "opaque-byte": ("R6-h", "opaque-witness"),
    "mint-pair": ("R6-d", "mint-history"),
    "linked-escrow": ("R6-c", "eligibility-pair"),
}
EXTRA = {"opaque-byte": ["--require-native"], "mint-pair": ["--with-native"],
         "linked-escrow": ["--with-proofs"]}
LIST = "docs/compatibility/proof-export-pins.json"


def digest(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def command_for(name, replay, work):
    args = shlex.split(replay["command"])
    if name == "linked-escrow":
        if args[-1] != "--policy-only":
            raise ValueError(name)
        args.pop()
    output = work / ("model" if name == "mint-profile-model" else "report")
    return [str(output) if arg == "{new}" else arg for arg in args] + EXTRA.get(name, [])


def environment(work, step):
    env = dict(os.environ)
    env.pop("_", None)
    env.pop("SHLVL", None)
    if env.get("NOCTIUM_RECORD_STEP") == step:
        env.pop("NOCTIUM_RECORD_STEP")
    review = work / "review-pins"
    if env.get("NOCTIUM_PIN_REVIEW") == str(review) and not review.exists():
        env.pop("NOCTIUM_PIN_REVIEW")
    env["PATH"] = env["PATH"].removeprefix(str(work / "tools") + os.pathsep)
    for key in ("NOCTIUM_REPLAY_FIXTURE", "NOCTIUM_TYPED_WITNESS_BUNDLE", "NOCTIUM_SDK_BOUNDARY_REPORT"):
        if key in env:
            env[key] = os.path.normpath(env[key])
    if env.get("CHROME") == str(work / "chrome"):
        env["CHROME"] = sha(work / "chrome")
    programs = ("bash", "python3", "lean", "lake", "leanexport", "git", "node", "cargo", "rustc")
    paths = {key: shutil.which(key, path=env["PATH"]) for key in programs}
    return digest([env, paths])


def tracked(root):
    names = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode().split("\0")
    return {root / name for name in names if name}


def stamp(path):
    info = path.stat()
    return info.st_dev, info.st_ino, info.st_mode, info.st_size, info.st_ctime_ns


def sources(files):
    return digest({str(path): stamp(path) for path in files})


def trace_paths(lines, root, work, name, existing, files):
    tools, inputs = set(), set()
    if "start" not in lines or not any(line.startswith("p ") for line in lines):
        raise ValueError("missing recorder")
    scratch = root / "build/experiments"
    home = Path.home()
    cache = Path(os.environ.get("LAKE_CACHE_DIR", root / ".lake/artifact-cache"))
    tool_dirs = (home / ".elan/toolchains", Path(sys.base_prefix), Path("/opt/homebrew/Cellar"),
                 Path("/usr/bin"), Path("/bin"), Path("/usr/lib"), Path("/usr/share/terminfo"))
    build_dirs = (root / ".lake/build", root / ".lake/config", cache)
    loaded = {Path(line[2:]).resolve() for line in lines if line.startswith("p ")}
    for line in lines - {"start"}:
        kind, sep, raw = line.partition(" ")
        if not sep or kind not in ("r", "w", "p", "x", "d", "-") or not raw.startswith("/"):
            raise ValueError("unknown trace entry")
        path = Path(os.path.normpath("/" + raw.lstrip("/")))
        if ".." in Path(raw).parts and Path(raw).resolve() != path.resolve():
            raise ValueError("ambiguous trace path")
        if path.is_relative_to(scratch) and path != scratch:
            folder = scratch / path.relative_to(scratch).parts[0]
            if (folder.name.startswith(OWNERS[name][1] + ".") and folder not in existing
                    and not folder.exists()):
                continue
        if path.as_posix() in ("/dev/null", "/dev/tty", "/dev/fd", "/dev/urandom"):
            continue
        if kind == "x" and path.resolve() not in loaded and path.parent != work / "tools":
            if path.parent not in (Path("/bin"), Path("/usr/bin")) or path.name not in {
                    "cat", "cmp", "cp", "cut", "dirname", "env", "find", "grep", "head", "ln", "mkdir",
                    "mktemp", "mv", "paste", "printf", "rm", "sed", "shasum", "sort", "tail", "tee",
                    "tr", "uname", "wc", "which", "git"}:
                raise ValueError("untraced command")
        if path in files and not path.is_symlink():
            inputs.add(path)
            continue
        real = path.resolve()
        if path in (work / "tools/settings.json", work / "tools/lake", work / "tools/git"):
            tools.add(path)
        elif path == work / "model" and name == "mint-profile-model":
            inputs.add(path)
        elif path.is_relative_to(work / "report") and name == "sdk-operations":
            inputs.add(path)
        elif name == "sdk-operations" and real == (work.parent / "R6-i.current/boundary.json").resolve():
            inputs.add(path)
        elif kind == "-" and path.is_relative_to(root) and "__pycache__" in path.parts and not path.exists():
            inputs.add(path)
        elif real.is_relative_to(root / "build/verified-params") or any(real.is_relative_to(d) for d in build_dirs):
            (tools if kind in ("x", "p") else inputs).add(path)
        elif real in (home / ".elan/settings.toml", home / ".elan/known-projects",
                      Path("/private/etc/ssl/openssl.cnf")) or any(real.is_relative_to(d) for d in tool_dirs):
            tools.add(path)
        elif path.is_dir() and (path in (root, Path("/"), Path("/opt/homebrew/bin"), scratch)
                                or any(f.is_relative_to(path) for f in files)):
            inputs.add(path)
        else:
            raise ValueError("undeclared read")
    if (work / "tools/settings.json").is_file():
        settings = work / "tools/settings.json"
        tools.add(settings)
        tools.update(Path(program) for program in json.loads(settings.read_bytes())["programs"].values())
    return tools, inputs


def inventory(paths, cutoff=None):
    found = {}
    for path in sorted(paths):
        before = stamp(path) if path.exists() else None
        if cutoff is not None and before and before[-1] > cutoff:
            raise ValueError("file changed after replay")
        if path.is_file():
            value = sha(path)
        elif path.is_dir():
            value = digest(sorted(os.listdir(path)))
        elif before is None and not path.is_symlink():
            value = None
        else:
            raise ValueError("unreadable input")
        if before != (stamp(path) if path.exists() else None):
            raise ValueError("input changed")
        found[str(path)] = [str(path.resolve()), before, value]
    return digest(found)


def approved(root, path):
    try:
        passed = json.loads(path.read_bytes())
    except (OSError, ValueError):
        passed = {}

    def skip(name, replay):
        if name not in OWNERS or not os.getenv("NOCTIUM_REFRESH_SESSION"):
            return False
        step = OWNERS[name][0]
        try:
            proof = passed[step]
            work = Path(proof["work"])
            if work.parent != path.parent.parent or work != (work.parent / (step + ".current")).resolve():
                return False
            checkpoint = json.loads((work.parent / (step + ".json")).read_bytes())
            if (checkpoint["inputs"] != proof["key"] or checkpoint["proofHead"] != proof["head"]
                    or checkpoint["sha256"] != proof["log"] or checkpoint["proofs"] != proof["checks"]
                    or checkpoint["session"] != digest(os.environ["NOCTIUM_REFRESH_SESSION"])):
                return False
            receipt = work / (name + ".proof.json")
            raw = receipt.read_bytes()
            if hashlib.sha256(raw).hexdigest() != proof["checks"][receipt.name]:
                return False
            saved = json.loads(raw)
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
            if (proof["head"] != head or saved["name"] != name or saved["step"] != step
                    or saved["replay"] != digest(replay) or saved["environment"] != environment(path.parent, "R6-j")
                    or proof["log"] != sha(work / "step.log") or saved["sources"] != sources(tracked(root))
                    or saved["tools"] != inventory(map(Path, saved["programs"]))
                    or saved["inputs"] != inventory(map(Path, saved["reads"]))):
                return False
            print(f"ok {name} skipped step={step} HEAD={head} key={proof['key']} log={proof['log']} "
                  f"tools={saved['tools']} inputs={saved['inputs']} sources={saved['sources']} "
                  f"trace={saved['trace']}", flush=True)
            return True
        except (KeyError, ValueError, TypeError, OSError, subprocess.SubprocessError):
            return False

    return skip


def record(root, work, step, name, args):
    trace = work / (name + ".opens")
    library = work / (name + ".dylib")
    env = dict(os.environ)
    try:
        if (sys.platform != "darwin" or not env.get("NOCTIUM_REFRESH_SESSION")
                or step != OWNERS[name][0] or "DYLD_INSERT_LIBRARIES" in env):
            raise ValueError("no session trace")
        replay = json.loads((root / LIST).read_bytes())["replays"][name]
        if args != command_for(name, replay, work):
            raise ValueError("different command")
        subprocess.run(["cc", "-dynamiclib", "scripts/proof_opens.c", "-o", library], check=True)
        files = tracked(root)
        before = sources(files)
        existing = set((root / "build/experiments").iterdir())
        trace.touch(exist_ok=False)
    except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError) as error:
        print(f"recheck {name}: {error}", file=sys.stderr)
        return subprocess.call(args)
    code = subprocess.call(args, env=env | {"DYLD_INSERT_LIBRARIES": str(library),
                                            "NOCTIUM_OPENED_FILES": str(trace),
                                            "NOCTIUM_PROOF_RECORDER": str(library)})
    try:
        if code:
            return code
        trace.touch(exist_ok=True)
        cutoff = trace.stat().st_ctime_ns
        with trace.open() as stream:
            lines = set(stream)
            if any(not line.endswith("\n") for line in lines):
                raise ValueError("short trace")
            lines = {line[:-1] for line in lines}
        tools, inputs = trace_paths(lines, root, work, name, existing, files)
        driver = root / args[1 if args[0] == "bash" else 2]
        if before != sources(files) or not tools or driver not in inputs:
            raise ValueError("changed checkout or missing reads")
        if "outputPinnedIn" in replay:
            model = work / "model"
            if sha(model) not in (root / replay["outputPinnedIn"]).read_text():
                raise ValueError("unmatched output")
            inputs.update((model, root / replay["outputPinnedIn"]))
        receipt = dict(step=step, name=name, replay=digest(replay), environment=environment(work, step),
                       sources=before, trace=digest(sorted(lines)), inputs=inventory(inputs, cutoff),
                       tools=inventory(tools, cutoff), reads=sorted(map(str, inputs)), programs=sorted(map(str, tools)))
        (work / (name + ".proof.json")).write_text(json.dumps(receipt))
    except (OSError, ValueError, KeyError) as error:
        print(f"recheck {name}: {error}", file=sys.stderr)
    finally:
        trace.unlink(missing_ok=True)
        library.unlink(missing_ok=True)
    return 0


if __name__ == "__main__":
    sys.exit(record(Path.cwd(), Path(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4:]))
