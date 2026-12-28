"""Collect the licence texts of everything that a Noctium release contains.

A component without a licence text is a problem. The caller decides whether a problem stops it.
"""

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
MIMALLOC = ROOT / "scripts/release/licenses/mimalloc.txt"
TARGET = "aarch64-apple-darwin"
LICENCE_FILE = re.compile(r"(licen[cs]e|notice|copying|copyright|unlicense)([-._].*)?", re.I)
CODE = {".rs", ".c", ".h", ".py", ".go", ".js", ".html"}
STANDARD_TEXTS = ("Apache-2.0", "MIT")
MIDNIGHT_ORIGIN = "https://github.com/midnightntwrk/"
LEAN_OMISSIONS = {"libuv": "libuv project contributors", "mimalloc": "Microsoft"}
NOTICES = "THIRD-PARTY-NOTICES.txt"
RULE = "=" * 78
MISSING_TERMS = "Midnight states no licence for the proving parameters in params/"


@dataclass(frozen=True)
class Crate:
    name: str
    version: str
    licence: str
    source: str
    checksum: str
    authors: str
    texts: tuple[str, ...]

    def record(self):
        return {"name": self.name, "version": self.version, "licence": self.licence,
                "source": self.source, "checksum": self.checksum}


def cargo_metadata(root=ROOT):
    """Return Cargo's resolved packages for the features that the release build uses."""
    done = subprocess.run(
        ["cargo", "+1.100.0", "metadata", "--manifest-path", root / "runtime/Cargo.toml",
         "--locked", "--offline", "--features", "localnet", "--filter-platform", TARGET,
         "--format-version", "1"], check=True, capture_output=True, text=True)
    return json.loads(done.stdout)


def linked_packages(metadata):
    """Return every package except those that only build scripts use."""
    nodes = {node["id"]: node for node in metadata["resolve"]["nodes"]}
    packages = {package["id"]: package for package in metadata["packages"]}
    root = metadata["resolve"]["root"]
    waiting, seen = [root], set()
    while waiting:
        current = waiting.pop()
        if current in seen:
            continue
        seen.add(current)
        for edge in nodes[current]["deps"]:
            if any(kind["kind"] != "build" for kind in edge["dep_kinds"]):
                waiting.append(edge["pkg"])
    chosen = [packages[name] for name in seen - {root}]
    return sorted(chosen, key=lambda item: (item["name"], item["version"], item["id"]))


def licence_files(folder):
    """Return the licence files of a package, or those of the repository that holds it."""
    def below(directory):
        return sorted(path for path in directory.rglob("*") if path.is_file()
                      and LICENCE_FILE.fullmatch(path.name) and path.suffix not in CODE)

    if found := below(folder):
        return found
    for parent in folder.parents:
        if parent.parent.parent.name != "checkouts":
            continue
        return sorted(path for path in parent.iterdir()
                      if path.is_file() and LICENCE_FILE.fullmatch(path.name))
    return []


def standard_text(package, texts):
    """Return the text of a standard licence that the package names, with its authors."""
    words = re.findall(r"[A-Za-z0-9.-]+", package["license"] or "")
    for name in STANDARD_TEXTS:
        if name in words:
            authors = ", ".join(package["authors"]) or package["repository"] or package["name"]
            return (f"{package['name']} {package['version']} carries no licence file and names "
                    f"{package['license']}.\nAuthors: {authors}\n\n"
                    + (texts / f"{name}.txt").read_text())
    return None


def checksums(lock):
    pattern = re.compile(r'name = "(.+)"\nversion = "(.+)"\nsource = "(.+)"\n'
                         r'(?:checksum = "(.+)")?')
    return {found[:3]: found[3] for found in pattern.findall(lock)}


def crates(metadata, rust_texts, root=ROOT):
    """Return each linked crate with its texts, and a problem for each crate without one."""
    pins = checksums((root / "runtime/Cargo.lock").read_text())
    found, problems = [], []
    for package in linked_packages(metadata):
        texts = [path.read_text(errors="replace")
                 for path in licence_files(Path(package["manifest_path"]).parent)]
        if not texts and (text := standard_text(package, rust_texts)):
            texts = [text]
        name, version, source = package["name"], package["version"], package["source"] or ""
        if not texts:
            problems.append(f"no licence text for the crate {name} {version}")
        found.append(Crate(name, version, package["license"] or "see its licence file", source,
                           pins.get((name, version, source), ""),
                           ", ".join(package["authors"]), tuple(texts)))
    return found, problems


def lean_problems(toolchain, node_licence):
    """Check that a text exists for each library that Lean's own list leaves out."""
    known = node_licence + MIMALLOC.read_text()
    problems = [f"no licence text for {name} in the Lean toolchain"
                for name, holder in LEAN_OMISSIONS.items() if holder not in known]
    return problems + [f"the Lean toolchain has no {name}" for name in ("LICENSE", "LICENSES")
                       if not (toolchain / name).is_file()]


def crate_section(found):
    """List the crates, then each different text once with a number."""
    numbers, texts, lines = {}, [], []
    for crate in found:
        used = []
        for text in crate.texts:
            key = hashlib.sha256(" ".join(text.split()).encode()).hexdigest()
            if key not in numbers:
                numbers[key] = len(numbers) + 1
                texts.append(f"{RULE}\nText {numbers[key]}\n{RULE}\n\n{text.strip()}\n")
            used.append(numbers[key])
        marks = ", ".join(map(str, sorted(set(used))))
        lines.append(f"{crate.name} {crate.version}\n    licence: {crate.licence}\n"
                     f"    source: {crate.source}\n    texts: {marks}")
    return "\n".join(lines), "\n".join(texts)


def write_notices(folder, node_licence, rust_notice, found, parameter_terms):
    """Write the notices of a release folder and return their problems."""
    details = folder / "notices"
    details.mkdir()
    (details / "node.txt").write_text(node_licence)
    shutil.copyfile(rust_notice, details / "rust-standard-library.html")
    listing, texts = crate_section(found)
    midnight = "\n".join(f"  {crate.name} {crate.version} ({crate.licence})" for crate in found
                         if crate.name.startswith("midnight-")
                         or MIDNIGHT_ORIGIN in crate.source)
    problems = [] if parameter_terms else [MISSING_TERMS]
    (folder / NOTICES).write_text(f"""Third-party notices for this Noctium release

Noctium itself is under the MIT licence in LICENSE. The parts below belong to others and keep
their own licences. Noctium is not a product of any of them and none of them approves it.

1. Midnight. The programs in libexec/ are built from these unmodified Midnight crates:
{midnight}
   The Apache-2.0 text and the source of each crate are in part 5.

2. Midnight proving parameters in params/, downloaded from https://srs.midnight.network.
   {parameter_terms or "Terms: not stated by the publisher."}

3. Node.js in libexec/node: notices/node.txt.

4. Lean in toolchain/ and in bin/noctium: toolchain/LICENSE and toolchain/LICENSES. bin/noctium
   contains the GNU MP library under LGPL-3.0. Noctium's source and build scripts are public, so
   it can be linked again with another version of that library. Lean's list leaves out libuv, whose
   text is in notices/node.txt, and mimalloc:

{MIMALLOC.read_text()}
5. Rust code in libexec/. The standard library: notices/rust-standard-library.html. The crates
   that the build used follow. Some of them run only while the programs are compiled:

{listing}

{texts}""")
    return problems
