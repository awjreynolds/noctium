#!/usr/bin/env python3
"""Check that every pinned proof export is in one list, and rebuild the pins of that list.

  check-export-pins.py                      check the list against this checkout, without Lean
  check-export-pins.py --rebuild [NAME...]  run each replay of the list, or only the named ones

A pin is the SHA-256 digest of a Lean export. docs/compatibility/proof-export-pins.json gives each
pin a replay that builds the export again and compares it. The check without Lean fails for a digest
in scripts/proofs that the list does not mention, for a digest elsewhere in scripts, tests or sdk
whose name says that it is an export, for a listed pin that is gone, for a replay that does not
reach its pin, and for a copy with an old value. Only --rebuild can find a stale pin.

A replay names the workflow that runs its command in workflow. With rebuildIn, that workflow runs
the replay by its name after --rebuild. The foundation workflow runs by hand. Other workflows require a schedule.

A label is the name before a digest: a variable, a dictionary key or a file name. The second digest
with the same label in a file is LABEL#2.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
LIST = "docs/compatibility/proof-export-pins.json"
DIGEST = re.compile(r"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])")
NAME = re.compile(r"[A-Za-z_][\w./-]*\w")
EXPORT = re.compile(r"PROOFS|MODEL|EXPORT|PROOF_PIN|ndjson|[mM]odelSha256|[eE]xportSha256")
SOURCE = re.compile(r"\.(?:html|js|json|lean|lock|md|mjs|py|rs|sh|toml|ts|zkir)(?:#\d+)?$")
SCRIPT = re.compile(r"[\w.${}-]+\.(?:json|mjs|py|sha256|sh)\b")
CODE = {".mjs", ".py", ".sh"}


def digests(path):
    """Map each label of a file to its digest."""
    found, seen, last = {}, Counter(), ""
    for line in path.read_text(errors="replace").splitlines():
        end = 0
        for match in DIGEST.finditer(line):
            names = NAME.findall(line[end:match.start()])
            after = re.match(r"\s+([\w.-]+\.\w+)", line[match.end():])
            if after or names:
                last = after[1] if after else names[-1]
            seen[last] += 1
            found[last if seen[last] == 1 else f"{last}#{seen[last]}"] = match[0]
            end = match.end()
        names = NAME.findall(line)
        if not end and names and not line.lstrip().startswith(("#", "//")):
            last = names[-1]
    return found


def scanned(root):
    """List the files that can hold a pin, without installed packages."""
    for directory in ("proofs", "scripts", "sdk", "tests"):
        for path in sorted((root / directory).rglob("*")):
            if (path.suffix in CODE | {".json", ".sha256"} and "node_modules" not in path.parts
                    and path.is_file()):
                yield path.relative_to(root).as_posix()


def unlisted_labels(name, found, pinned, record):
    """List the labels of a file with pins that are neither a pin nor known to be something else."""
    for label in sorted(found):
        plain = label.partition("#")[0]
        # A replay reads each entry of a JSON record, so one label stands for all of them.
        if (label not in pinned and not (name.endswith(".json") and plain in pinned)
                and not SOURCE.search(label) and plain not in record["otherLabels"]):
            yield label


def unlisted(root, record):
    """Report each digest that can be a proof export and is not in the list."""
    pinned = {}
    for replay in record["replays"].values():
        for name, labels in replay["pins"].items():
            pinned.setdefault(name, set()).update(labels)
    copies = {name for names in record["copies"].values() for name in names}
    for name in scanned(root):
        found = digests(root / name)
        if not found or name in record["records"]:
            continue
        if name in pinned:
            for label in unlisted_labels(name, found, pinned[name], record):
                yield f"{name}: {label} is not in the list"
        elif name.endswith(".sha256"):
            yield f"{name}: the file is not in the list"
        elif name not in copies and (exports := sorted(filter(EXPORT.search, found))):
            yield f"{name}: {', '.join(exports)} can be a proof export and is not in the list"
        elif (name.startswith("scripts/proofs/") and Path(name).suffix in CODE
              and name not in record["filesWithoutExportPin"]):
            yield f"{name}: the file has digests and is not in the list"


def changed(root, record):
    """Report each listed pin or file that is gone and each copy with another value."""
    values = {}
    for replay in record["replays"].values():
        for name, labels in replay["pins"].items():
            found = digests(root / name) if (root / name).is_file() else {}
            for label in labels:
                values[f"{name}:{label}"] = found.get(label)
                if label not in found:
                    yield f"{name}: the listed pin {label or 'of the file'} is gone"
    for pin, names in record["copies"].items():
        if pin not in values:
            yield f"{pin}: this copied pin is not in the list"
        for name in names:
            count = (root / name).read_text().count(values.get(pin) or "no digest")
            # A file can also hold a copy of its own pin.
            if count < 1 + pin.startswith(name + ":"):
                yield f"{name}: the copy of {pin} has another value"
    for name in record["filesWithoutExportPin"] + record["records"]:
        if not (root / name).is_file() or not DIGEST.search((root / name).read_text()):
            yield f"{name}: the file has no digest, remove it from the list"
        elif name == "scripts/record-pins/private-claim-manifest.sha256":
            pins = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["claim_pins"](root)
            fixture = root / "tests/fixtures/claim-manifests/deployment.json"
            if ((root / name).read_text() != pins["nativeManifest"] or not fixture.is_file()
                    or hashlib.sha256(fixture.read_bytes()).hexdigest() != pins["nativeManifest"]):
                yield f"{name}: the manifest differs from its reviewed digest"
        elif name == "tests/deployment57-public/deployment.json":
            pins = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["claim_pins"](root)
            if hashlib.sha256((root / name).read_bytes()).hexdigest() != pins["deployment"]:
                yield f"{name}: the deployment differs from its reviewed digest"


def mentioned(text, files):
    """Name the files whose base name a text has. $stem and {stem} stand for any text."""
    for token in set(SCRIPT.findall(text)):
        parts = re.split(r"\$?\{\w*\}|\$\w+", token)
        if len(parts) == 1:
            yield from files.get(token, [])
        elif len(max(parts, key=len)) > 8:
            pattern = re.compile(".*".join(map(re.escape, parts)))
            for base in filter(pattern.fullmatch, files):
                yield from files[base]


def reached(root, text):
    """Name every script and record that a text mentions, directly or through another script."""
    files = {}
    records = (path.relative_to(root).as_posix() for path in root.glob("docs/development/*.json"))
    for name in (*scanned(root), *records):
        files.setdefault(Path(name).name, []).append(name)
    seen, texts = set(), [text]
    while texts:
        for name in mentioned(texts.pop(), files):
            if name not in seen:
                seen.add(name)
                if Path(name).suffix in CODE:
                    texts.append((root / name).read_text(errors="replace"))
    return seen


def without_comments(workflow):
    """Remove the comment lines of a workflow, so that a disabled step does not count."""
    return re.sub(r"^ *#.*\n", "", workflow, flags=re.MULTILINE)


def unreached(root, record):
    """Report each replay that does not reach a pin and each workflow that does not run a replay."""
    for title, replay in record["replays"].items():
        found = reached(root, replay["command"])
        for name in sorted(replay["pins"].keys() - found):
            yield f"{title}: the command does not reach {name}"
        if ("workflow" in replay) == ("rebuildIn" in replay):
            yield f"{title}: name its workflow in either workflow or rebuildIn"
            continue
        file = replay.get("workflow") or replay["rebuildIn"]
        workflow = without_comments((root / ".github/workflows" / file).read_text())
        if file == "foundation-source-evidence.yml":
            if not re.search(r"^on:\n  workflow_dispatch:\n(?:    .*\n|\n)*(?=\S|\Z)", workflow, re.MULTILINE):
                yield f"{title}: {file} requires manual dispatch"
        elif not re.search(r"^  schedule:\n +- cron: ", workflow, re.MULTILINE):
            yield f"{title}: {file} has no schedule"
        if "workflow" in replay:
            if replay["command"] not in workflow:
                yield f"{title}: {file} does not run {replay['command']}"
        else:
            named = re.findall(r"check-export-pins\.py --rebuild (.+)", workflow)
            if title not in " ".join(named).split():
                yield f"{title}: {file} does not name it after --rebuild"


def run_replay(root, replay, new, log):
    """Run one replay with its output in a log. Return the reason for a failure, or None."""
    command = replay["command"].replace("{new}", shlex.quote(str(new)))
    with log.open("wb") as stream:
        code = subprocess.run(["bash", "-c", "source scripts/noctium-dev-env.sh && " + command],
                              cwd=root, stdout=stream, stderr=subprocess.STDOUT,
                              check=False).returncode
    if code:
        return "\n".join(log.read_text(errors="replace").splitlines()[-15:])
    if "outputPinnedIn" in replay:
        with new.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest not in (root / replay["outputPinnedIn"]).read_text():
            return f"{replay['outputPinnedIn']} does not have the digest {digest} of this output"
    return None


def rebuild(root, record, names, passes=None):
    """Run each replay, also after a failure, and return the names that failed."""
    scratch = root / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    failed = []
    with tempfile.TemporaryDirectory(prefix="export-pins.", dir=scratch) as directory:
        for name in names:
            if passes and passes(name, record["replays"][name]):
                continue
            start = time.monotonic()
            reason = run_replay(root, record["replays"][name], Path(directory, name),
                                Path(directory, name + ".log"))
            result = "ok" if reason is None else "FAILED"
            print(f"{result} {name} {time.monotonic() - start:.0f} s", flush=True)
            if reason is not None:
                failed.append(name)
                print(reason, flush=True)
    return failed


def main():
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--rebuild", nargs="*", metavar="NAME")
    parser.add_argument("--proof-passes", type=Path)
    args = parser.parse_args()
    record = json.loads((ROOT / LIST).read_text())
    faults = [*unlisted(ROOT, record), *changed(ROOT, record), *unreached(ROOT, record)]
    if faults:
        print("\n".join(faults), file=sys.stderr)
        raise SystemExit(f"Correct the pin or {LIST}.")
    count = sum(len(labels) for replay in record["replays"].values()
                for labels in replay["pins"].values())
    print(f"{count} listed pin labels, {len(record['replays'])} replays", flush=True)
    if args.rebuild is None:
        return
    if unknown := set(args.rebuild) - record["replays"].keys():
        raise SystemExit(f"unknown replay {min(unknown)}")
    passes = None
    if args.proof_passes:
        sys.path.insert(0, str(ROOT / "scripts"))
        from proof_replay import approved
        passes = approved(ROOT, args.proof_passes)
    if failed := rebuild(ROOT, record, args.rebuild or record["replays"], passes):
        raise SystemExit(f"{len(failed)} replays failed: {', '.join(failed)}")


if __name__ == "__main__":
    main()
