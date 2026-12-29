#!/usr/bin/env python3
"""Turn a built release folder into one archive that can be checked without trusting it.

`pack` copies the folder, adds the third-party notices, release.json and a list of every file,
and writes a repeatable archive. Both release and rehearsal refuse open problems.
"""

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import notices

ROOT = Path(__file__).resolve().parents[2]
PLATFORM = "macos-arm64"
CONTENTS, LINKS, RECORD = "CONTENTS.sha256", "CONTENTS.links", "release.json"
MACHO, ELF = bytes.fromhex("cffaedfe"), b"\x7fELF"
ARM64, BUILD_VERSION = 0x0100000C, 0x32
TARGET = tuple(map(int, Path(__file__).with_name("macos-target").read_text().split(".")))
BLOCK, PRESET, THREADS = 64 << 20, 3, 4
PROGRAMS = ("bin/noctium", "libexec/node", "libexec/native_client", "libexec/noctium-bundle",
            "libexec/noctium-replay", "toolchain/bin/lean", "toolchain/bin/lake")
PARTS = ("LICENSE", "FRONT.sha256", "SHA256SUMS", "profiles/pins.json",
         "profiles/native-zkir.json", "profiles/midnight-releases.json",
         "noctium/lean-toolchain", "noctium/.lake/build/lib/lean/Noctium.olean",
         "scripts/project-parameters.ts")
TARGET_PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
SOURCES = {
    TARGET_PROFILE: TARGET_PROFILE,
    "LICENSE": "LICENSE", "noctium/lean-toolchain": "lean-toolchain",
    "noctium/lake-manifest.json": "lake-manifest.json",
    "profiles/midnight-releases.json": "midnight-releases.json",
    "profiles/noctium_native.h": "runtime/include/noctium_native.h",
    "sdk/node/project.mjs": "sdk/node/project.mjs",
    "template/Brief.json": "scripts/Brief.json",
    "template/Contract.lean": "examples/SharedPrice/Contract.lean",
    "template/Tests.lean": "examples/SharedPrice/Tests.lean",
}


class PackError(ValueError):
    """A folder that must not become a release."""


def output(*command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, check=True, capture_output=True, text=True).stdout


def files(folder):
    found = sorted(path for path in folder.rglob("*") if not path.is_dir() or path.is_symlink())
    return [path for path in found if not path.is_symlink()], [
        path for path in found if path.is_symlink()]


def program_version(content):
    """Return the processor and the lowest system version that a Mach-O header names."""
    processor, commands = struct.unpack_from("<I", content, 4)[0], struct.unpack_from(
        "<I", content, 16)[0]
    offset, system = 32, (0, 0)
    for _ in range(commands):
        command, size = struct.unpack_from("<II", content, offset)
        if command == BUILD_VERSION and struct.unpack_from("<I", content, offset + 8)[0] == 1:
            packed = struct.unpack_from("<I", content, offset + 12)[0]
            system = (packed >> 16, packed >> 8 & 0xFF)
            if packed & 0xFF:
                system += (packed & 0xFF,)
        offset += size
    return processor, system


def archive_version(path):
    listing = output("/usr/bin/otool", "-arch", "arm64", "-l", path.resolve())
    members = re.split(rf"^{re.escape(str(path.resolve()))}(?:\(.*\))?:$", listing, flags=re.M)[1:]
    if not members:
        raise PackError(f"{path} has no macOS build version")
    versions = []
    for member in members:
        found = re.findall(r"^\s*platform 1\s+minos (\d+\.\d+(?:\.\d+)?)", member, re.M)
        if not found:
            raise PackError(f"{path} has a member without a macOS build version")
        versions.extend(tuple(map(int, version.split("."))) for version in found)
    return max(versions)


def link_problems(folder, links):
    return [f"{path.relative_to(folder)} points outside the release" for path in links
            if path.readlink().is_absolute() or not path.exists()
            or not path.resolve().is_relative_to(folder.resolve())]


def inspect(folder, private):
    """Return the lowest system version, every digest and the problems of a folder."""
    digests, problems = {}, []
    plain, links = files(folder)
    for path in plain:
        name, content = path.relative_to(folder).as_posix(), path.read_bytes()
        digests[name] = hashlib.sha256(content).hexdigest()
        if any(text in content for text in private):
            problems.append(f"{name} contains a path in the builder's home directory")
        needs = (0, 0)
        if content.startswith(b"!<arch>\n"):
            needs = archive_version(path)
        elif content[:4] in (bytes.fromhex("cafebabe"), bytes.fromhex("cafebabf")):
            needs = archive_version(path)
        elif content[:4] == ELF:
            problems.append(f"{name} is a Linux program")
        elif content[:4] == MACHO:
            processor, needs = program_version(content)
            if processor != ARM64:
                problems.append(f"{name} is for another processor")
            if needs == (0, 0):
                problems.append(f"{name} has no macOS build version")
        if content[:4] != MACHO and name in PROGRAMS:
            problems.append(f"{name} is not a macOS program")
        if needs > TARGET:
            version = ".".join(map(str, needs))
            target = ".".join(map(str, TARGET))
            problems.append(f"{name} requires macOS {version}, target {target}")
    problems += link_problems(folder, links)
    problems += [f"{name} is missing" for name in (*PARTS, *PROGRAMS) if name not in digests]
    return TARGET, digests, problems


def checkout_problems(root=ROOT):
    changed = output("git", "status", "--porcelain", cwd=root)
    return ["the checkout has changes that no commit holds"] if changed else []


def source_problems(folder, commit, root=ROOT):
    """Compare the copied sources of a folder with the commit that it claims."""
    problems = []
    for profile in (folder / "profiles").glob("*-target.json"):
        if profile.name != Path(TARGET_PROFILE).name:
            problems.append(f"unexpected target profile {profile.name}")
    scripts = {f"scripts/{path.name}": f"scripts/{path.name}"
               for path in sorted((folder / "scripts").glob("*"))}
    for name, source in (SOURCES | scripts).items():
        held = subprocess.run(["git", "show", f"{commit}:{source}"], cwd=root, capture_output=True)
        path = folder / name
        if held.returncode or not path.is_file() or path.read_bytes() != held.stdout:
            problems.append(f"{name} is not the file {source} of commit {commit}")
    return problems


def release_profile():
    return output(sys.executable, "-B", ROOT / "scripts/project_pins.py", "--release").encode()


def release_pins():
    return json.loads(release_profile())["parameters"]


def profile_problems(folder):
    pins = (folder / "profiles/pins.json").read_bytes()
    problems = []
    if pins != release_profile():
        problems.append("expected the release network and six pinned parameter URLs, sizes and SHA-256 values")
    if (folder / "params").exists() or (folder / "params").is_symlink():
        problems.append("the release must not contain params/")
    releases = json.loads((folder / "profiles/midnight-releases.json").read_bytes())["releases"]
    zkir = next(item for item in releases if item["name"] == "zkir")
    built = json.loads((folder / "profiles/native-zkir.json").read_bytes())
    if built["revision"] != zkir["commit"]:
        problems.append("profiles/native-zkir.json names another ZKIR commit")
    return problems


def midnight_releases(folder, linked):
    """Return the published Midnight releases whose crates the programs contain."""
    used = {(crate.name, crate.version) for crate in linked}
    listed = json.loads((folder / "profiles/midnight-releases.json").read_bytes())["releases"]
    fields = ("name", "version", "repository", "tag", "commit")
    return [{key: item[key] for key in fields} for item in listed
            if "tag" in item and used & set(item.get("crates", {}).items())]


def record(folder, commit, system, digests, linked):
    """Describe a release: what it is, and the version and digest of each part."""
    def answer(name):
        return output(folder / name, "--version", cwd=folder).strip()

    front = re.fullmatch(r"Noctium (\S+) \(Lean (\S+)\)", answer("bin/noctium"))
    if not front:
        raise PackError("bin/noctium does not name its version")
    node = answer("libexec/node").removeprefix("v")
    rust = json.loads((folder / "profiles/native-zkir.json").read_bytes())["rust"]
    profiles = sorted(path.stem for path in (folder / "profiles").glob("*-target.json"))
    parts = [("noctium", front[1], "bin/noctium"), ("node", node, "libexec/node"),
             ("lean", front[2], "toolchain/bin/lean"), ("lake", front[2], "toolchain/bin/lake")]
    parts += [(Path(name).name, front[1], name) for name in PROGRAMS[2:5]]
    return {
        "schemaVersion": 1, "name": "noctium", "version": front[1], "platform": PLATFORM,
        "minimumSystem": ".".join(map(str, system)), "commit": commit,
        "targetProfiles": profiles, "rust": rust,
        "midnight": midnight_releases(folder, linked),
        "programs": [{"name": name, "version": version, "path": path, "sha256": digests[path]}
                     for name, version, path in parts],
        "parameters": release_pins(),
        "componentManifestSha256": digests["SHA256SUMS"],
        "crates": [crate.record() for crate in linked],
    }


def write_lists(folder, digests):
    """List every file with its digest and every link with its target."""
    links = "".join(f"./{path.relative_to(folder)} -> {os.readlink(path)}\n"
                    for path in files(folder)[1])
    (folder / LINKS).write_text(links)
    for path in files(folder)[0]:
        name = path.relative_to(folder).as_posix()
        if name not in digests:
            digests[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    rows = (f"{digest}  ./{name}\n" for name, digest in sorted(digests.items()))
    (folder / CONTENTS).write_text("".join(rows))


def write_archive(folder, archive, moment):
    """Write the archive with fixed order, owner, time and permissions."""
    if problems := link_problems(folder, files(folder)[1]):
        raise PackError("\n".join(problems))
    entries = [folder, *sorted(folder.rglob("*"))]
    for path in entries:
        if not path.is_symlink():
            path.chmod(0o755 if path.is_dir() or os.access(path, os.X_OK) else 0o644)
        os.utime(path, (moment, moment), follow_symlinks=False)
    with tempfile.NamedTemporaryFile("w", dir=folder.parent) as names:
        names.write("".join(f"{path.relative_to(folder.parent)}\n" for path in entries))
        names.flush()
        command = ["/usr/bin/tar", "-cf", "-", "--format", "ustar", "--no-recursion",
                   "--no-xattrs", "--no-mac-metadata", "--no-acls", "--no-fflags",
                   "--uid", "0", "--gid", "0", "--uname", "", "--gname", "",
                   "-C", folder.parent, "-T", names.name]
        with subprocess.Popen(command, stdout=subprocess.PIPE) as tar:
            compress(tar.stdout, archive)
        if tar.returncode:
            raise PackError(f"tar failed with {tar.returncode}")


def compress(stream, archive):
    """Write one xz stream per block. The result does not depend on the number of threads."""
    with archive.open("wb") as target, ThreadPoolExecutor(THREADS) as pool:
        waiting = deque()
        while block := stream.read(BLOCK):
            waiting.append(pool.submit(lzma.compress, block, preset=PRESET))
            if len(waiting) > THREADS:
                target.write(waiting.popleft().result())
        for item in waiting:
            target.write(item.result())


def licence_inputs():
    """Return the licence files of the Node and Rust installations that built the release."""
    node = Path(shutil.which("node") or "node").resolve().parents[1] / "LICENSE"
    system = output("rustc", "+1.100.0", "--print", "sysroot").strip()
    return node, Path(system) / "share/doc/rust"


def owner_settings(path, rehearsal):
    settings = json.loads(path.read_text())
    for field in ("releaseName", "releaseVersion", "parameterTerms", "signerFingerprint", "notarization"):
        value = settings[field]
        if rehearsal and value is None:
            continue
        if not isinstance(value, str) or not value.strip():
            raise PackError(f"owner decision missing: {field}")
    version = settings["releaseVersion"]
    if version is not None and not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise PackError("invalid release version")
    return settings


def pack(source, target, commit, *, rehearsal=False, known=(), owner=None):
    """Write the archive of a release folder and return its path and problems.

    `known` holds problems that the caller already found.
    """
    source, target = source.resolve(), target.resolve()
    moment = int(output("git", "show", "-s", "--format=%ct", commit))
    system, digests, problems = inspect(source, [os.fsencode(Path.home()) + b"/"])
    if any(problem.endswith("is missing") for problem in problems):
        raise PackError("\n".join(problems))
    node, rust = licence_inputs()
    linked, missing = notices.crates(notices.cargo_metadata(), rust / "licenses")
    pinned = {entry["sha256"] for entry in release_pins().values()}
    problems += [f"bundled proving parameter at {name}" for name, digest in digests.items()
                 if digest in pinned]
    if not rehearsal:
        problems += notices.public_problems(linked)
    linked = notices.shipped_crates(linked, [digests[name] for name in PROGRAMS[2:5]])
    problems += [*known, *source_problems(source, commit)]
    problems += profile_problems(source) + missing
    problems += notices.lean_problems(source / "toolchain", node.read_text())
    release = record(source, commit, system, digests, linked)
    release["compilerVersion"] = release["version"]
    if owner:
        release["name"] = owner["releaseName"] or release["name"]
        release["version"] = owner["releaseVersion"] or release["version"]
        release["notarization"] = owner["notarization"]
        release["signerFingerprint"] = None if rehearsal else owner["signerFingerprint"]
    if output("node", "--version").strip() != f"v{release['programs'][1]['version']}":
        problems.append("notices/node.txt would describe another Node version")
    target.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target) as work:
        suffix = "-rehearsal" if rehearsal else ""
        release["version"] += suffix
        folder = Path(work) / f"noctium-{release['version']}-{PLATFORM}"
        subprocess.run(["/bin/cp", "-cR", source, folder], check=True)
        problems += notices.write_notices(folder, node.read_text(),
                                          rust / "COPYRIGHT-library.html", linked)
        if problems:
            raise PackError("\n".join(problems))
        release["problems"] = problems
        (folder / RECORD).write_text(json.dumps(release, indent=1) + "\n")
        write_lists(folder, digests)
        archive = target / f"{folder.name}.tar.xz"
        if archive.exists():
            raise PackError(f"{archive} already exists")
        partial = Path(work) / archive.name
        write_archive(folder, partial, moment)
        partial.rename(archive)
    return archive, problems


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    command = commands.add_parser("pack")
    command.add_argument("folder", type=Path)
    command.add_argument("output", type=Path)
    command.add_argument("--rehearsal", action="store_true")
    command.add_argument("--owner", type=Path, required=True)
    options = parser.parse_args()
    try:
        archive, problems = pack(
            options.folder, options.output, output("git", "rev-parse", "HEAD").strip(),
            rehearsal=options.rehearsal, owner=owner_settings(options.owner, options.rehearsal),
            known=checkout_problems())
    except PackError as error:
        raise SystemExit(f"REFUSED\n{error}") from error
    for problem in problems:
        print(f"PROBLEM {problem}")
    print(f"{hashlib.sha256(archive.read_bytes()).hexdigest()}  {archive}")


if __name__ == "__main__":
    main()
