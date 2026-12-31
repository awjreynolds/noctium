#!/usr/bin/env python3
"""Check that the project uses only versions that Midnight published.

`midnight-releases.json` lists them. `releases` are the versions we target.
`dependencies` are older packages that a target release needs, so a lock file may hold them,
but we may not depend on them ourselves.

Without an option, compare the tracked files with the list. This needs no network.
With `--upstream`, compare the list with GitHub, crates.io, npm and Docker Hub.
A refused lookup ends the run with `not checked`. It says nothing about the list.

The check has no exceptions. To move to a new release, change the list and run `--upstream`.
An own build or change of a Midnight package must not get a number that looks like a Midnight
version, and we keep no copy of a Midnight package. The check finds a copy by its Cargo.toml or
package.json. It cannot recognize copied source files without one, and it does not read
documentation or recorded results.
"""

import argparse
from collections.abc import Callable, Iterable, Iterator
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import subprocess
import sys
import time
import tomllib
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlsplit
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "midnight-releases.json"
listed_target = runpy.run_path(str(ROOT / "scripts/midnight_targets.py"))["listed_target"]
# These files repeat the target of `profiles/` in code.
PROFILE_SOURCES = (
    "Noctium/Target.lean",
    "Noctium/Backend/Native.lean",
    "runtime/src/profile.rs",
    "scripts/zkir/bootstrap-native.mjs",
)
CODE = {".c", ".cpp", ".h", ".js", ".kt", ".kts", ".mjs", ".py", ".rs", ".sh", ".swift", ".toml"}
CODE |= {".ts", ".yaml", ".yml"}
OWNERS = r"(?:midnight-?ntwrk|lfdt-minokawa)"
REPOSITORY = re.compile(rf"github\.com[/:]+({OWNERS})/([\w.-]+)", re.IGNORECASE)
SCOPE = re.compile(r"@midnight-?ntwrk/")
IMAGE = re.compile(
    r"\bmidnight-?ntwrk/([a-z0-9-]+)(?::([\w][\w.-]*))?(?:@sha256:([0-9a-f]*))?", re.IGNORECASE
)
COMPACTC = re.compile(r"\bcompactc[-_]v?(\d+(?:\.\d+)+(?:-rc\.\d+)?)")
PROFILE_NAME = re.compile(r"(?:^|/)(midnight-ledger-\d.*?)(?:-target)?(?:\.json)?$")
FEATURE = re.compile(r"(ledger|zkir)[-_]?v?(\d[\w.-]*)")
# A pin in Lean, Rust or JavaScript: `zkir := "3.2.1"`, `"zkir":"3.2.1"`, `RELEASE: &str = "3.2.1"`.
PIN = re.compile(r"\b(\w+)[\"']?(?:\s?: (?:&str|String))?\s*(?::=|[:=])\s*[\"']([^\"'\n]+)[\"']")
PIN_NAMES = {
    "inventoryRevision": "revision",
    "RELEASE": "zkir",
    "REVISION": "revision",
    "CRATE_VERSION": "declaredCrateVersion",
}
TABLES = ("dependencies", "dev-dependencies", "build-dependencies")


def repository(url: object) -> str | None:
    """Name a Midnight repository as `owner/name`, or return None for any other URL."""
    found = REPOSITORY.search(url) if isinstance(url, str) else None
    return f"{found[1]}/{found[2].removesuffix('.git')}".lower() if found else None


def spelled(label: str, version: str) -> bool:
    """Accept `4.0.0-rc.2`, `4.0.0`, `4.0`, `4` and `400` for 4.0.0-rc.2."""
    core = version.split("-")[0]
    return label in {version, core, core.replace(".", "")} or core.startswith(label + ".")


class Manifest:
    """The published versions, indexed by the ways in which a file names them."""

    def __init__(self, data: dict) -> None:
        self.releases = {release["name"]: release for release in data["releases"]}
        self.dependencies = data["dependencies"]
        for release in data["releases"]:
            if not release["tag"].endswith(release["version"]):
                raise ValueError(f"{release['name']}: the tag does not name the version")
            if not re.fullmatch(r"[0-9a-f]{40}", release["commit"]):
                raise ValueError(f"{release['name']}: the commit is not a full hash")
        crates = {
            name: version
            for release in data["releases"]
            for name, version in release.get("crates", {}).items()
        }
        versions = {name: release["version"] for name, release in self.releases.items()}
        zkir = self.releases["zkir"]
        self.target_name = listed_target(data).name
        self.profile = {
            "ledger": versions["ledger"],
            "zkir": versions["zkir"],
            "zkStdlib": versions["zk-stdlib"],
            "proofServer": versions["proof-server"],
            "compactToolchain": versions["compactc"],
            "circuits": crates["midnight-circuits"],
            # The crate itself says 5.0.0 in every candidate. The tag and npm name the candidate.
            "onchainRuntime": crates["midnight-onchain-runtime-wasm"],
            "declaredCrateVersion": crates["midnight-zkir"],
            "tag": zkir["tag"],
            "revision": zkir["commit"],
            "repository": zkir["repository"],
        }

    def git_release(self, url: str, **pin: str) -> dict | None:
        """Find the release of a repository at a commit or tag."""
        for release in self.releases.values():
            same = all(release[key] == value for key, value in pin.items())
            if same and pin and repository(url) == repository(release["repository"]):
                return release
        return None

    def crate(self, package: dict) -> str | None:
        """Return `release` or `dependency` for a listed crate of a lock file."""
        source, name, version = package.get("source", ""), package["name"], package["version"]
        if source.startswith("git+"):
            url, _, commit = source.partition("#")
            release = self.git_release(url, commit=commit)
            found = release and release.get("crates", {}).get(name) == version
            return "release" if found else None
        entry = {"name": name, "version": version, "checksum": package.get("checksum")}
        return "dependency" if entry in self.dependencies["crates"] else None

    def npm(self, name: str, package: dict) -> str | None:
        """Return `release` or `dependency` for a listed npm package of a lock file."""
        pin = {"version": package.get("version"), "integrity": package.get("integrity")}
        if any(release.get("npm", {}).get(name) == pin for release in self.releases.values()):
            return "release"
        return "dependency" if {"name": name, **pin} in self.dependencies["npm"] else None

    def image(self, name: str, tag: str | None, digest: str | None) -> bool:
        """Accept an image by its tag, its digest, or both when they belong together."""
        for release in self.releases.values():
            listed = release.get("images", {}).get(f"midnightntwrk/{name.lower()}")
            if listed and tag in (None, release["version"]):
                return digest is None or listed == f"sha256:{digest}"
        return False


def copied_packages(files: dict[str, str]) -> dict[str, str]:
    """Find directories that hold a copy of a Midnight package, outermost first."""
    copies: dict[str, str] = {}
    for path, text in sorted(files.items(), key=lambda item: (item[0].count("/"), item[0])):
        file = PurePosixPath(path)
        name, url = None, None
        if file.name == "Cargo.toml":
            data = tomllib.loads(text)
            package = data.get("package", {})
            shared = data.get("workspace", {}).get("package", {})
            name, url = package.get("name"), package.get("repository") or shared.get("repository")
        elif file.name == "package.json":
            data = json.loads(text)
            name, url = data.get("name"), data.get("repository")
            url = url.get("url") if isinstance(url, dict) else url
        midnight = is_crate(name) or SCOPE.match(name or "") or repository(url)
        if midnight and not inside(path, copies):
            copies[str(file.parent)] = name or str(repository(url))
    return copies


def inside(path: str, directories: Iterable[str]) -> bool:
    return any(path.startswith(directory + "/") for directory in directories)


def is_crate(name: object) -> bool:
    return isinstance(name, str) and name.startswith("midnight-")


def cargo_dependencies(data: dict) -> Iterator[tuple[str, dict]]:
    """Give every dependency, also those of targets, workspaces, patches and replacements."""
    scopes = [data, data.get("workspace", {}), *data.get("target", {}).values()]
    tables = [scope.get(table, {}) for scope in scopes for table in TABLES]
    tables += [*data.get("patch", {}).values(), data.get("replace", {})]
    for table in tables:
        for alias, spec in table.items():
            yield alias, spec if isinstance(spec, dict) else {"version": spec}


def check_cargo_manifest(text: str, manifest: Manifest) -> Iterator[str]:
    """Check where the crates of Midnight come from, and the versions that features name."""
    data = tomllib.loads(text)
    labels = set(data.get("features", {}))
    for alias, spec in cargo_dependencies(data):
        labels.add(alias)
        name = spec.get("package", alias.split(":")[0])
        if "path" in spec and is_crate(name):
            yield f"{alias}: a path replaces the Midnight crate {name}"
        elif "git" in spec and (is_crate(name) or repository(spec["git"])):
            pin = {"commit": spec["rev"]} if "rev" in spec else {}
            pin |= {"tag": spec["tag"]} if "tag" in spec else {}
            if not manifest.git_release(spec["git"], **pin):
                where = spec.get("rev") or spec.get("tag") or spec.get("branch") or "no revision"
                yield f"{alias}: {name} from {spec['git']} at {where} is not a listed release"
    for label in sorted(labels):
        found = FEATURE.fullmatch(label)
        if found and not spelled(found[2], manifest.releases[found[1]]["version"]):
            yield f"{label}: names {found[1]} {found[2]}, which is not a listed release"


def locked(packages: list[dict], entry: str) -> dict | None:
    """Find the package that an entry `name [version [(source)]]` of a lock file means."""
    name, _, rest = entry.partition(" ")
    version, _, source = rest.partition(" ")
    for package in packages:
        same = package["name"] == name and version in ("", package["version"])
        if same and package.get("source", "").startswith(source.strip("()")):
            return package
    return None


def check_cargo_lock(text: str, manifest: Manifest) -> Iterator[str]:
    """Check each locked Midnight crate, and that we depend on target releases only."""
    packages = tomllib.loads(text).get("package", [])

    def label(package: dict) -> str:
        return f"{package['name']} {package['version']} from {package.get('source', 'a path')}"

    for package in packages:
        if not is_crate(package["name"]) and not repository(package.get("source")):
            if "source" not in package:
                for entry in package.get("dependencies", []):
                    found = locked(packages, entry)
                    if found and manifest.crate(found) == "dependency":
                        yield f"{package['name']} depends on {label(found)}, not a target release"
        elif not manifest.crate(package):
            yield f"{label(package)} is not listed"


def check_npm_lock(text: str, manifest: Manifest) -> Iterator[str]:
    """Check each locked Midnight package, and that we depend on target releases only."""
    packages = json.loads(text).get("packages", {})
    direct = {name for name, entry in packages.items() if "node_modules/" not in name}
    ours = {
        dependency
        for name in direct
        for table in ("dependencies", "devDependencies", "optionalDependencies")
        for dependency in packages[name].get(table, {})
    }
    for path, package in packages.items():
        name = package.get("name") or path.rpartition("node_modules/")[2]
        source = package.get("resolved", "")
        if path in direct or not (SCOPE.match(name) or repository(source)):
            continue
        listed = manifest.npm(name, package)
        if package.get("link") or not source.startswith("https://registry.npmjs.org/"):
            yield f"{name} comes from {source or 'a path'}, not from the npm registry"
        elif not listed:
            yield f"{name} {package.get('version')} is not listed"
        elif listed == "dependency" and path.removeprefix("node_modules/") in ours:
            yield f"we depend on {name} {package['version']}, not a target release"


def check_npm_manifest(text: str, manifest: Manifest) -> Iterator[str]:
    """Check that each Midnight package that we ask for is a target release from npm."""
    data = json.loads(text)
    listed = {
        (name, pin["version"])
        for release in manifest.releases.values()
        for name, pin in release.get("npm", {}).items()
    }
    for table in ("dependencies", "devDependencies", "optionalDependencies", "overrides"):
        for name, wanted in data.get(table, {}).items():
            source = wanted if isinstance(wanted, str) else json.dumps(wanted)
            package, _, version = source.removeprefix("npm:").rpartition("@")
            midnight = SCOPE.search(name + source) or repository(source)
            if midnight and (package or name, version) not in listed:
                yield f"{name} {source} is not a listed release"


def json_pins(value: object, key: str = "") -> Iterator[tuple[str, str]]:
    """Give each string of a JSON value with its key."""
    if isinstance(value, dict):
        for name, item in value.items():
            yield from json_pins(item, name)
    elif isinstance(value, list):
        for item in value:
            yield from json_pins(item, key)
    elif isinstance(value, str):
        yield key, value


def check_pins(pins: Iterable[tuple[str, str]], manifest: Manifest) -> Iterator[str]:
    """Check the versions, tags and commits of a target profile."""
    for key, value in pins:
        key = PIN_NAMES.get(key, key)
        if key in manifest.profile:
            listed = manifest.profile[key]
            if value != listed and (key != "repository" or repository(value) != repository(listed)):
                yield f"{key} {value} is not the listed {listed}"
        elif (named := PROFILE_NAME.search(value)) and named[1] != manifest.target_name:
            yield f"{value} does not name the target {manifest.target_name}"


def check_images(text: str, manifest: Manifest) -> Iterator[str]:
    """Check each image that has a tag or a digest."""
    for found in IMAGE.finditer(text):
        name, tag, digest = found.groups()
        if (tag, digest) != (None, None) and not manifest.image(name, tag, digest):
            yield f"image {found[0]} is not listed"


def check_file(path: str, text: str, manifest: Manifest) -> Iterator[str]:
    """Run the checks that fit one tracked file."""
    file = PurePosixPath(path)
    if file.name == "Cargo.toml":
        yield from check_cargo_manifest(text, manifest)
    elif file.name == "Cargo.lock":
        yield from check_cargo_lock(text, manifest)
    elif file.name == "package-lock.json":
        yield from check_npm_lock(text, manifest)
    elif file.name == "package.json":
        yield from check_npm_manifest(text, manifest)
    elif file.parent.name == "profiles" and file.suffix == ".json":
        yield from check_pins([("path", path), *json_pins(json.loads(text))], manifest)
    elif path in PROFILE_SOURCES:
        yield from check_pins(PIN.findall(text), manifest)
    if file.suffix in CODE:
        yield from check_images(text, manifest)
        for version in COMPACTC.findall(text):
            if version != manifest.releases["compactc"]["version"]:
                yield f"compactc {version} is not a listed release"


def check(files: dict[str, str], manifest: Manifest) -> list[str]:
    """Return one line for each use of a version that Midnight did not publish."""
    copies = copied_packages(files)
    found = [f"{path}: a copy of the Midnight package {name}" for path, name in copies.items()]
    found += [
        f"{path}: missing, update this check" for path in PROFILE_SOURCES if path not in files
    ]
    for path, text in sorted(files.items()):
        if path != MANIFEST and not inside(path, copies):
            found += [f"{path}: {line}" for line in check_file(path, text, manifest)]
    return list(dict.fromkeys(found))


def tracked_files() -> dict[str, str]:
    """Read the tracked files that can name a version."""
    names = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    wanted = {"Cargo.toml", "Cargo.lock", "package.json", "package-lock.json"}
    texts = {}
    for name in names:
        file = PurePosixPath(name)
        profile = file.parent.name == "profiles" and file.suffix == ".json"
        if profile or file.name in wanted or file.suffix in CODE or name in PROFILE_SOURCES:
            texts[name] = (ROOT / name).read_text()
    return texts


Fetch = Callable[[str], str]


def fetch(url: str) -> str:
    target = urlsplit(url)
    token = os.environ.get("MIDNIGHT_RELEASE_TOKEN")
    for delay in (0, 5, 20):
        time.sleep(delay)
        try:
            request = Request(url, headers={"User-Agent": "version-check"})
            if token and target.scheme == "https" and target.netloc == "api.github.com":
                request.add_unredirected_header("Authorization", f"Bearer {token}")
            with urlopen(request, timeout=60) as page:
                return page.read().decode()
        except HTTPError as error:
            if error.code == 404:
                return ""
            failure: Exception = error
        except (URLError, TimeoutError) as error:
            failure = error
    raise SystemExit(f"not checked: cannot read {url}: {failure}")


def tag_commit(url: str, tag: str) -> str | None:
    """Read the commit of a tag. An annotated tag has a second line for its commit."""
    names = [f"refs/tags/{tag}", f"refs/tags/{tag}^{{}}"]
    answer = subprocess.run(
        ["git", "ls-remote", url, *names], capture_output=True, text=True, check=False
    )
    if answer.returncode:
        raise SystemExit(f"not checked: cannot read the tags of {url}: {answer.stderr.strip()}")
    commits = dict(reversed(line.split("\t")) for line in answer.stdout.splitlines())
    return commits.get(names[1]) or commits.get(names[0])


def npm_problems(name: str, pin: dict, commit: str | None, read: Fetch) -> Iterator[str]:
    page = read(f"https://registry.npmjs.org/{quote(name, safe='@')}/{pin['version']}")
    package = json.loads(page) if page else {}
    if package.get("dist", {}).get("integrity") != pin["integrity"]:
        yield f"npm does not have {name} {pin['version']} with this integrity"
    elif commit and package.get("gitHead", commit) != commit:
        yield f"npm has {name} {pin['version']} from commit {package['gitHead']}"


def release_problems(release: dict, read: Fetch, commit_of: Callable) -> Iterator[str]:
    """Compare one release with its tag, its packages, its images and its files."""
    owner = repository(release["repository"])
    commit = commit_of(release["repository"], release["tag"])
    if commit != release["commit"]:
        yield f"{release['repository']} has tag {release['tag']} at {commit}"
    if release["name"] in ("node", "indexer"):
        lock = read(f"https://raw.githubusercontent.com/{owner}/{release['commit']}/Cargo.lock")
        sources = [p.get("source") for p in tomllib.loads(lock).get("package", [])
                   if p["name"] == "midnight-ledger-v10"]
        expected = ("git+https://github.com/midnightntwrk/midnight-ledger?"
                    f"tag=crate-ledger-{release['ledger']}#{release['ledgerCommit']}")
        if sources != [expected]:
            yield "Cargo.lock differs from the listed ledger"
    if crates := release.get("crates"):
        lock = read(f"https://raw.githubusercontent.com/{owner}/{release['commit']}/Cargo.lock")
        packages = tomllib.loads(lock).get("package", [])
        built = {(item["name"], item["version"]) for item in packages if "source" not in item}
        for item in crates.items():
            if item not in built:
                yield f"{owner} does not build {item[0]} {item[1]} at this commit"
    for name, pin in release.get("npm", {}).items():
        yield from npm_problems(name, pin, release["commit"], read)
    for name, digest in release.get("images", {}).items():
        url = f"https://hub.docker.com/v2/repositories/{name}/tags/{release['version']}"
        if json.loads(read(url) or "{}").get("digest") != digest:
            yield f"Docker Hub does not have {name}:{release['version']} with this digest"
    if assets := release.get("assets"):
        url = f"https://api.github.com/repos/{owner}/releases/tags/{release['tag']}"
        published = json.loads(read(url) or "{}").get("assets", [])
        if assets != {item["name"]: item["digest"] for item in published}:
            yield f"{owner} does not have these files in the release {release['tag']}"


def check_upstream(
    manifest: Manifest, read: Fetch = fetch, commit_of: Callable = tag_commit
) -> list[str]:
    """Return one line for each entry that does not exist upstream as listed."""
    found = []
    for name, release in manifest.releases.items():
        found += [f"{name}: {line}" for line in release_problems(release, read, commit_of)]
    for item in manifest.dependencies["crates"]:
        name = item["name"]
        index = read(f"https://index.crates.io/{name[:2]}/{name[2:4]}/{name}")
        published = [json.loads(line) for line in index.splitlines()]
        if (item["version"], item["checksum"]) not in {(v["vers"], v["cksum"]) for v in published}:
            found.append(f"crates.io does not have {name} {item['version']} with this checksum")
    for item in manifest.dependencies["npm"]:
        found += npm_problems(item["name"], item, None, read)
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--upstream", action="store_true", help="compare the list with upstream")
    upstream = parser.parse_args().upstream
    manifest = Manifest(json.loads((ROOT / MANIFEST).read_text()))
    found = check_upstream(manifest) if upstream else check(tracked_files(), manifest)
    for line in found:
        print(line)
    if found:
        print(f"{len(found)} problems. {MANIFEST} lists the published versions.", file=sys.stderr)
        return 1
    print(f"Only listed versions, {len(manifest.releases)} releases.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
