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
LICENCES = MIMALLOC.parent
UPSTREAM = LICENCES / "upstream"
APACHE = LICENCES / "apache/UPSTREAM-NOTICE-AUDIT.md"
PLACEHOLDER = re.compile(r"<(?:year|copyright holders?)>", re.I)
GMP_PINS = {
    "gmp-6.3.0.tar.xz": "a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898",
    "libuv-LICENSE": "16de0c32b265cb7d46a6d3bd614f259dd4d693a5e26b3407b04aae8d73041f0c",
    "openssl-LICENSE": "7d5450cb2d142651b8afa315b5f238efc805dad827d91ba367d8516bc9d49e7a",
    "COPYINGv3": "e6037104443f9a7829b2aa7c5370d0789a7bda3ca65a0b904cdc0c2e285d9195",
    "COPYING.LESSERv3": "a853c2ffec17057872340eee242ae4d96cbf2b520ae27d903e1b2fef1a5f9d1c",
}
INCOMPLETE = {"base58", "enum_index", "enum_index_derive", "objc2", "objc2-encode", "objc2-foundation"}
REVIEWED_LOCK = "b3052a79c696cc19fde84e5ca72b2ef7b50eddbeddcb77e77b250178c013a279"
MIDNIGHT_ORIGIN = "https://github.com/midnightntwrk/"
LEAN_OMISSIONS = {"libuv": "libuv project contributors", "mimalloc": "Microsoft"}
NOTICES = "THIRD-PARTY-NOTICES.txt"
RULE = "=" * 78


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


def upstream_texts(package, texts, checksum):
    name, version = package["name"], package["version"]
    words = re.findall(r"[A-Za-z0-9.-]+", package["license"] or "")
    if not checksum:
        return []
    if "Apache-2.0" in words and checksum in APACHE.read_text():
        return [(texts / "Apache-2.0.txt").read_text()]
    index = (UPSTREAM / "SOURCES.md").read_text()
    if "MIT" not in words or f"| `{name} {version}` | `{checksum}`" not in index:
        return []
    prefix = "introspection" if name == "introspection-derive" else name
    files = sorted(UPSTREAM.glob(f"{prefix}-{version}-LICENSE.*"))
    if name not in {"base58", "enum_index", "enum_index_derive"} and not files:
        return []
    if any(hashlib.sha256(path.read_bytes()).hexdigest() not in index for path in files):
        return []
    result = [path.read_text() for path in files]
    if name in INCOMPLETE:
        declaration = f"{name} {version} declares MIT in Cargo.toml. No copyright line found in the reviewed version."
        permission = (UPSTREAM / "blake2b_simd-1.0.5-LICENSE.txt").read_text().split("\n\n", 2)[2]
        result.append(f"{declaration} See notices/SOURCES.md.\n\n{permission}")
    return result


def shipped_crates(found, programs, directory=ROOT / "build/install"):
    """Narrow the six reviewed Cargo edges only with maps for all three exact programs."""
    if hashlib.sha256((ROOT / "runtime/Cargo.lock").read_bytes()).hexdigest() != REVIEWED_LOCK:
        return found
    maps = [directory / f"{digest}.map" for digest in programs]
    if len(maps) != 3 or not all(path.is_file() for path in maps):
        return found
    used = set()
    for path in maps:
        listing = path.read_text(errors="replace")
        objects, sections, rest = listing.partition("# Sections:")
        symbols = rest.partition("# Symbols:")[2].partition("# Dead Stripped Symbols:")[0]
        if not sections or "libnoctium_runtime-" not in objects or "_main" not in symbols:
            return found
        for name in INCOMPLETE:
            stem = name.replace("-", "_")
            if f"lib{stem}-" in objects or stem in symbols:
                used.add(name)
    return [crate for crate in found if crate.name not in INCOMPLETE or crate.name in used]


def public_problems(found):
    return [f"unresolved upstream MIT copyright for {crate.name} {crate.version}"
            for crate in found if crate.name in INCOMPLETE]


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
        name, version, source = package["name"], package["version"], package["source"] or ""
        if not texts:
            texts = upstream_texts(package, rust_texts, pins.get((name, version, source)))
        if any(PLACEHOLDER.search(text) for text in texts):
            problems.append(f"placeholder copyright for {name} {version}")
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
    kit = toolchain.parent / "relink"
    binaries = (toolchain.parent / "bin/noctium", toolchain / "lib/lean/libleanshared.dylib")
    if (toolchain / "lib/libgmp.a").exists() or any(
            path.is_file() and b"___gmp" in path.read_bytes() for path in binaries):
        for name, pin in GMP_PINS.items():
            path = kit / name
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != pin:
                problems.append(f"missing or changed GMP material {name}")
        for name in ("relink.sh", "RELINK.md", "InstalledMain.lean.in", "macos-target"):
            path = kit / name
            if not path.is_file() or path.read_bytes() != (ROOT / "scripts/release" / name).read_bytes():
                problems.append(f"missing or changed GMP relink input {name}")
        for name in ("shell.o", "libNoctium.a"):
            path = kit / name
            if not path.is_file() or not path.stat().st_size:
                problems.append(f"missing GMP relink input {name}")
        for name in ("libgmp.a", "libuv.a", "libssl.a", "libcrypto.a", "lean/libLean.a",
                     "lean/libInit.a", "lean/libStd.a", "lean/libleancpp.a", "lean/libleanrt.a",
                     "lean/libLake.a", "lean/libLeanExport.a"):
            if not (toolchain / "lib" / name).is_file():
                problems.append(f"missing GMP relink library {name}")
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


def write_notices(folder, node_licence, rust_notice, found):
    """Write the notices of a release folder and return their problems."""
    details = folder / "notices"
    details.mkdir()
    (details / "node.txt").write_text(node_licence)
    shutil.copyfile(rust_notice, details / "rust-standard-library.html")
    listing, texts = crate_section(found)
    midnight = "\n".join(f"  {crate.name} {crate.version} ({crate.licence})" for crate in found
                         if crate.name.startswith("midnight-")
                         or MIDNIGHT_ORIGIN in crate.source)
    shutil.copy(UPSTREAM / "SOURCES.md", details)
    if any(crate.name.startswith("objc2") and crate.name in INCOMPLETE for crate in found):
        shutil.copy(UPSTREAM / "objc2-0.5.3-LICENSE.txt", details)
    shutil.copy(APACHE, details)
    (folder / NOTICES).write_text(f"""Third-party notices for this Noctium release

Noctium itself is under the MIT licence in LICENSE. The parts below belong to others and keep
their own licences. Noctium is not a product of any of them and none of them approves it.

1. Midnight. The programs in libexec/ are built from these unmodified Midnight crates:
{midnight}
   The Apache-2.0 text and the source of each crate are in part 5.

2. The Midnight ledger embeds ledger/static/dust/spend.verifier (Apache-2.0).
   profiles/pins.json lists six separate downloads from https://srs.midnight.network.
   The archive contains no separate proving files.

3. Node.js in libexec/node: notices/node.txt.

4. Lean in toolchain/ and in bin/noctium: toolchain/LICENSE and toolchain/LICENSES. bin/noctium
   contains the GNU MP library under LGPL-3.0, as does libleanshared.dylib. See relink/
   for GPLv3, LGPLv3, exact source, application objects and RELINK.md. The rebuilt libraries use
   OpenSSL 3.6.2 (relink/openssl-LICENSE) and libuv 1.53.0 (relink/libuv-LICENSE).
   See notices/node.txt for Node's bundled libuv. Lean also uses mimalloc:

{MIMALLOC.read_text()}
5. Rust code in libexec/. The standard library: notices/rust-standard-library.html. The crates
   that the build used follow. Some of them run only while the programs are compiled:

{listing}

{texts}""")
    return []
