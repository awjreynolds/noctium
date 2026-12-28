import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

from code_rules.withdrawn_rows import main_base

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = "b71952b888f4c54958cf90e662497869383a73ec"


def quick_steps(root):
    query = 'puts JSON.generate(YAML.safe_load(File.read(ARGV[0]), aliases: true).fetch("jobs").fetch("quick").fetch("steps"))'
    steps = json.loads(subprocess.check_output(
        ["ruby", "-ryaml", "-rjson", "-e", query, ".github/workflows/ci.yml"], cwd=root))
    commands = [step for step in steps if "run" in step]
    if len(commands) != 20 or any("name" not in step for step in commands):
        raise ValueError("review the changed quick workflow before rehearsal")
    return commands


def offline(command):
    command = command.replace("uv run --project", "uv tool run --offline --from uv==0.14.0 uv run --project")
    command = command.replace("pipx install uv==0.14.0",
                              "uv tool run --offline --from uv==0.14.0 uv --version | grep -E '^uv 0[.]14[.]0 '")
    command = command.replace("rustup toolchain install 1.100.0 --profile minimal --no-self-update",
                              "rustup run 1.100.0 rustc --version | grep '^rustc 1[.]100[.]0 '")
    command = command.replace(f"git fetch --no-tags --depth=1 origin {REFERENCE}", f"git cat-file -e {REFERENCE}^{{commit}}")
    return re.sub(r"git fetch --no-tags --depth=1 origin ([a-f0-9]{40})\s+([a-f0-9]{40})",
                  r"git cat-file -e \1^{commit} && git cat-file -e \2^{commit}",
                  command.replace("\\\n", " "))


def checkout(folder):
    root = folder / "checkout"
    subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout", str(ROOT), str(root)], check=True)

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

    head = git("rev-parse", "HEAD")
    tree = git("rev-parse", "HEAD^{tree}")
    base = main_base(ROOT)
    git("update-ref", "refs/remotes/origin/main", base)
    commit = git("commit-tree", tree, "-p", base, "-p", head, "-m", "Local quick rehearsal")
    git("checkout", "--quiet", "--detach", commit)
    if git("rev-parse", "HEAD^{tree}") != tree or git("status", "--porcelain"):
        raise ValueError("rehearsal checkout differs from the source")
    return root


def environment(folder):
    tools = folder / "bin"
    tools.mkdir()
    for name, executable in (("python3", "python3.12"), ("bash", "bash"), ("uv", "uv"),
                             ("node", "node"), ("npm", "npm"), ("zsh", "zsh")):
        (tools / name).symlink_to(Path(shutil.which(executable)).absolute())
    env = {key: value for key, value in os.environ.items()
           if key in {"HOME", "TMPDIR", "LANG", "CARGO_HOME", "RUSTUP_HOME", "USER"}}
    return dict(env, PATH=f"{tools}:{env['CARGO_HOME']}/bin:/usr/bin:/bin:/usr/sbin:/sbin",
                GITHUB_EVENT_NAME="pull_request", UV_OFFLINE="1", UV_LOCKED="true",
                UV_PYTHON="3.12", CARGO_NET_OFFLINE="true", npm_config_offline="true",
                RUSTUP_TOOLCHAIN="1.100.0", PYTHONDONTWRITEBYTECODE="1")


def rehearse(logs):
    if sys.platform == "darwin":
        print("This macOS rehearsal does not cover Linux tool versions.", flush=True)
    failed = []
    (ROOT / "build/experiments").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as directory:
        folder = Path(directory)
        root = checkout(folder)
        env = environment(folder)
        for index, step in enumerate(quick_steps(root), 1):
            started = time.monotonic()
            with (logs / f"quick-{index:02}.log").open("w") as log:
                result = subprocess.run(["bash", "-eo", "pipefail", "-c", offline(step["run"])],
                                        cwd=root, env=env | step.get("env", {}),
                                        stdout=log, stderr=subprocess.STDOUT)
            if result.returncode:
                failed.append(index)
            print("FAIL" if result.returncode else "PASS", index, round(time.monotonic() - started),
                  step["name"], flush=True)
    return int(bool(failed))


def main(arguments):
    parser = argparse.ArgumentParser()
    parser.add_argument("--linux", action="store_true", help="run the same quick job in Ubuntu with Docker")
    parser.add_argument("logs", type=Path)
    args = parser.parse_args(arguments)
    logs = args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    if args.linux:
        return subprocess.call(["bash", ROOT / "scripts/rehearse-quick-linux.sh", logs])
    return rehearse(logs)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
