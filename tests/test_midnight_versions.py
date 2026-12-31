"""Tests for scripts/check-midnight-versions.py."""

import copy
from io import BytesIO
import os
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import Mock, patch
from urllib.error import HTTPError
from urllib.request import HTTPRedirectHandler

ROOT = Path(__file__).resolve().parents[1]
script = runpy.run_path(str(ROOT / "scripts/check-midnight-versions.py"))
LISTED = json.loads((ROOT / script["MANIFEST"]).read_text())
MANIFEST = script["Manifest"](LISTED)
RELEASES = MANIFEST.releases
LEDGER, ZKIR = RELEASES["ledger"], RELEASES["zkir"]
INDEX = "registry+https://github.com/rust-lang/crates.io-index"
OLD = LISTED["dependencies"]["crates"][-1]
OTHER_COMMIT = "0" * 40
RUNTIME = "@midnightntwrk/compact-runtime-v2"
# Written in two parts, because the check also reads this file.
OWNER = "midnightntwrk" + "/"

CARGO = f"""
[features]
default = ["zkir-400"]
[dependencies]
serde = "1"
zkir-400 = {{ package = "midnight-zkir", git = "{ZKIR["repository"]}", rev = "{ZKIR["commit"]}" }}
[patch.crates-io]
midnight-serialize = {{ git = "{LEDGER["repository"]}", tag = "{LEDGER["tag"]}" }}
"""
LOCK = f"""
[[package]]
name = "ours"
version = "0.1.0"
dependencies = ["midnight-zkir {ZKIR["crates"]["midnight-zkir"]}", "serde"]
[[package]]
name = "midnight-zkir"
version = "{ZKIR["crates"]["midnight-zkir"]}"
source = "git+{ZKIR["repository"]}?rev={ZKIR["commit"]}#{ZKIR["commit"]}"
dependencies = ["{OLD["name"]} {OLD["version"]}"]
[[package]]
name = "{OLD["name"]}"
version = "{OLD["version"]}"
source = "{INDEX}"
checksum = "{OLD["checksum"]}"
[[package]]
name = "serde"
version = "1.0.0"
source = "{INDEX}"
"""
PROFILE = {
    "name": f"midnight-ledger-10-zkir-{ZKIR['version']}",
    "ledger": LEDGER["version"],
    "zkir": ZKIR["version"],
    "zkStdlib": RELEASES["zk-stdlib"]["version"],
    "proofServer": RELEASES["proof-server"]["version"],
    "circuits": RELEASES["zk-stdlib"]["crates"]["midnight-circuits"],
    "onchainRuntime": LEDGER["crates"]["midnight-onchain-runtime-wasm"],
    "compactToolchain": RELEASES["compactc"]["version"],
    "nativeSource": {
        "repository": ZKIR["repository"],
        "tag": ZKIR["tag"],
        "revision": ZKIR["commit"],
        "declaredCrateVersion": ZKIR["crates"]["midnight-zkir"],
    },
}
PROFILE_PATH = f"profiles/{PROFILE['name']}-target.json"
REVISION_PATHS = (
    PROFILE_PATH,
    "runtime/src/profile.rs",
    "scripts/zkir/bootstrap-native.mjs",
    "Noctium/Backend/Native.lean",
)
LEAN = f"""
  name := "{PROFILE["name"]}"
  ledger := "{LEDGER["version"]}"
  qualification := "unqualified"
"""
RUST = f"""
pub(crate) const RELEASE: &str = "{ZKIR["version"]}";
pub(crate) const REVISION: &str = "{ZKIR["commit"]}";
json!({{"ledger":"{LEDGER["version"]}"}})
"""


def npm_lock(name, pin, path=None, **ours):
    """Lock one package that the root package asks for."""
    path = path or f"node_modules/{name}"
    file = f"https://registry.npmjs.org/{name}/-/file.tgz"
    return json.dumps(
        {"packages": {"": {"dependencies": {name: "1"}}, path: {"resolved": file, **pin, **ours}}}
    )


JS, JS_PIN = next(iter(RELEASES["midnight-js"]["npm"].items()))
IMAGE, DIGEST = next(iter(RELEASES["node"]["images"].items()))
GOOD = {
    "Noctium/Target.lean": LEAN,
    "Noctium/Backend/Native.lean": f'def inventoryRevision : String := "{ZKIR["commit"]}"',
    "runtime/src/profile.rs": RUST,
    "scripts/zkir/bootstrap-native.mjs": f"{{ revision: '{ZKIR['commit']}' }}",
    "runtime/Cargo.toml": CARGO,
    "runtime/Cargo.lock": LOCK,
    "sdk/package.json": json.dumps({"dependencies": {JS: JS_PIN["version"], "left-pad": "^1.0.0"}}),
    "sdk/package-lock.json": npm_lock(JS, JS_PIN),
    "scripts/stack.mjs": f"'{IMAGE}:{RELEASES['node']['version']}@{DIGEST}'",
    "scripts/compile.sh": f"build/compactc-{RELEASES['compactc']['version']}/compactc",
    PROFILE_PATH: json.dumps(PROFILE),
}


def problems(changed=None):
    """Check the good files after some of them are added or replaced."""
    return script["check"](GOOD | (changed or {}), MANIFEST)


class OfflineCheck(unittest.TestCase):
    def refuses(self, path, text, *expected):
        found = problems({path: text})
        self.assertEqual(found, [f"{path}: {line}" for line in expected])

    def replaces(self, path, old, new, *expected):
        self.assertIn(old, GOOD[path])
        self.refuses(path, GOOD[path].replace(old, new, 1), *expected)

    def test_accepts_the_listed_versions(self):
        self.assertEqual(problems(), [])

    def test_refuses_an_invented_version(self):
        own = f"{ZKIR['version'].split('-')[0]}-continuation"
        self.replaces(
            PROFILE_PATH,
            f'"zkir": "{ZKIR["version"]}"',
            f'"zkir": "{own}"',
            f"zkir {own} is not the listed {ZKIR['version']}",
        )
        self.replaces(
            "Noctium/Target.lean",
            LEDGER["version"],
            "10.2.0.0",
            f"ledger 10.2.0.0 is not the listed {LEDGER['version']}",
        )
        self.replaces(
            "runtime/src/profile.rs",
            ZKIR["version"],
            own,
            f"zkir {own} is not the listed {ZKIR['version']}",
        )

    def test_refuses_a_wrong_commit(self):
        version = ZKIR["crates"]["midnight-zkir"]
        self.replaces(
            "runtime/Cargo.toml",
            ZKIR["commit"],
            OTHER_COMMIT,
            f"zkir-400: midnight-zkir from {ZKIR['repository']} at {OTHER_COMMIT} "
            "is not a listed release",
        )
        self.replaces(
            "runtime/Cargo.lock",
            f"#{ZKIR['commit']}",
            f"#{OTHER_COMMIT}",
            f"midnight-zkir {version} from git+{ZKIR['repository']}?rev={ZKIR['commit']}"
            f"#{OTHER_COMMIT} is not listed",
        )
        for path in REVISION_PATHS:
            self.replaces(
                path,
                ZKIR["commit"],
                OTHER_COMMIT,
                f"revision {OTHER_COMMIT} is not the listed {ZKIR['commit']}",
            )

    def test_refuses_the_commit_of_another_release(self):
        # The commit is listed, but not for this repository.
        self.replaces(
            "runtime/Cargo.toml",
            ZKIR["commit"],
            LEDGER["commit"],
            f"zkir-400: midnight-zkir from {ZKIR['repository']} at {LEDGER['commit']} "
            "is not a listed release",
        )
        for path in REVISION_PATHS:
            self.replaces(
                path,
                ZKIR["commit"],
                LEDGER["commit"],
                f"revision {LEDGER['commit']} is not the listed {ZKIR['commit']}",
            )

    def test_refuses_a_profile_field_with_the_value_of_another_release(self):
        fields = PROFILE | PROFILE["nativeSource"]
        for key, value in (
            ("ledger", ZKIR["version"]),
            ("zkir", LEDGER["version"]),
            ("zkStdlib", RELEASES["zk-stdlib"]["crates"]["midnight-circuits"]),
            ("proofServer", LEDGER["version"]),
            ("circuits", RELEASES["zk-stdlib"]["version"]),
            ("onchainRuntime", LEDGER["crates"]["midnight-onchain-runtime"]),
            ("compactToolchain", RELEASES["compactc"]["npm"][RUNTIME]["version"]),
            ("declaredCrateVersion", RELEASES["zk-stdlib"]["version"]),
            ("tag", LEDGER["tag"]),
            ("repository", LEDGER["repository"]),
        ):
            with self.subTest(key=key):
                self.replaces(
                    PROFILE_PATH,
                    f'"{key}": "{fields[key]}"',
                    f'"{key}": "{value}"',
                    f"{key} {value} is not the listed {fields[key]}",
                )

    def test_refuses_a_target_name_that_leaves_out_part_of_a_version(self):
        name = PROFILE["name"]
        for short in ("midnight-ledger-10", "midnight-ledger-10-zkir-4.0.0", f"{name}-own"):
            with self.subTest(short=short):
                self.replaces(
                    PROFILE_PATH,
                    f'"{name}"',
                    f'"{short}"',
                    f"{short} does not name the target {name}",
                )

    def test_refuses_a_git_dependency_without_a_revision(self):
        self.replaces(
            "runtime/Cargo.toml",
            f'rev = "{ZKIR["commit"]}"',
            'branch = "main"',
            f"zkir-400: midnight-zkir from {ZKIR['repository']} at main is not a listed release",
        )

    def test_refuses_a_vendored_copy_once(self):
        version = ZKIR["version"]
        files = {
            "runtime/vendor/zkir-own/Cargo.toml": "[workspace.package]\n"
            f'repository = "{ZKIR["repository"]}"\n',
            "runtime/vendor/zkir-own/zkir/Cargo.toml": "[package]\n"
            f'name = "midnight-zkir"\nversion = "{version}"\n',
            "sdk/copy/package.json": json.dumps({"name": JS, "version": JS_PIN["version"]}),
        }
        self.assertEqual(
            problems(files),
            [
                f"sdk/copy: a copy of the Midnight package {JS}",
                "runtime/vendor/zkir-own: a copy of the Midnight package "
                f"{script['repository'](ZKIR['repository'])}",
            ],
        )

    def test_refuses_a_path_in_place_of_a_crate(self):
        pin = f'git = "{LEDGER["repository"]}", tag = "{LEDGER["tag"]}"'
        self.replaces(
            "runtime/Cargo.toml",
            pin,
            'path = "../serialize"',
            "midnight-serialize: a path replaces the Midnight crate midnight-serialize",
        )
        target = (
            '\n[target."cfg(unix)".dependencies]\nown = { package = "midnight-zkir", path = "z" }'
        )
        self.refuses(
            "runtime/Cargo.toml",
            CARGO + target,
            "own: a path replaces the Midnight crate midnight-zkir",
        )
        self.refuses(
            "runtime/Cargo.lock",
            LOCK + '\n[[package]]\nname = "midnight-serialize"\nversion = "1.2.1"\n',
            "midnight-serialize 1.2.1 from a path is not listed",
        )

    def test_refuses_a_file_or_link_in_place_of_an_npm_package(self):
        self.refuses(
            "sdk/package.json",
            json.dumps({"dependencies": {JS: "file:../own"}}),
            f"{JS} file:../own is not a listed release",
        )
        self.refuses(
            "sdk/package-lock.json",
            npm_lock(JS, JS_PIN, resolved="../own", link=True),
            f"{JS} comes from ../own, not from the npm registry",
        )

    def test_refuses_an_npm_package_with_other_bytes_or_another_version(self):
        self.refuses(
            "sdk/package-lock.json",
            npm_lock(JS, JS_PIN | {"integrity": "sha512-other"}),
            f"{JS} {JS_PIN['version']} is not listed",
        )
        self.refuses(
            "sdk/package.json",
            json.dumps({"devDependencies": {JS: "^6.0.0"}}),
            f"{JS} ^6.0.0 is not a listed release",
        )

    def test_refuses_an_older_package_as_our_own_dependency(self):
        self.replaces(
            "runtime/Cargo.lock",
            '"serde"]',
            f'"{OLD["name"]} {OLD["version"]}"]',
            f"ours depends on {OLD['name']} {OLD['version']} from {INDEX}, not a target release",
        )
        old = LISTED["dependencies"]["npm"][0]
        pin = {"version": old["version"], "integrity": old["integrity"]}
        self.refuses(
            "sdk/package-lock.json",
            npm_lock(old["name"], pin),
            f"we depend on {old['name']} {old['version']}, not a target release",
        )
        nested = f"node_modules/{JS}/node_modules/{old['name']}"
        self.assertEqual(
            problems({"sdk/package-lock.json": npm_lock(old["name"], pin, nested)}), []
        )

    def test_refuses_an_old_crate_with_another_checksum(self):
        self.replaces(
            "runtime/Cargo.lock",
            OLD["checksum"],
            "0" * 64,
            f"{OLD['name']} {OLD['version']} from {INDEX} is not listed",
        )

    def test_refuses_an_unlisted_version_in_a_target_profile(self):
        for key, version in (("proofServer", "9.0.0"), ("zkStdlib", "2.4.0")):
            self.replaces(
                PROFILE_PATH,
                f'"{key}": "{PROFILE[key]}"',
                f'"{key}": "{version}"',
                f"{key} {version} is not the listed {PROFILE[key]}",
            )

    def test_refuses_a_profile_that_is_built_from_our_own_copy(self):
        self.replaces(
            PROFILE_PATH,
            ZKIR["repository"],
            "local:runtime/vendor/zkir-own",
            f"repository local:runtime/vendor/zkir-own is not the listed {ZKIR['repository']}",
        )

    def test_refuses_an_old_profile_that_was_left_behind(self):
        # Even an empty profile, by its name alone.
        path = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
        self.refuses(path, "{}", f"{path} does not name the target {PROFILE['name']}")

    def test_refuses_a_feature_with_an_old_version(self):
        self.replaces(
            "runtime/Cargo.toml",
            "[features]",
            "[features]\nzkir-321 = []\nledger-v9 = []",
            "ledger-v9: names ledger 9, which is not a listed release",
            "zkir-321: names zkir 321, which is not a listed release",
        )

    def test_refuses_images_and_compilers_that_are_not_listed(self):
        node, version = OWNER + "midnight-node", RELEASES["node"]["version"]
        for image in (f"{node}:2.0.0", f"{node}:{version}@sha256:{'0' * 64}", f"{node}:latest"):
            self.refuses("scripts/stack.mjs", f"'{image}'", f"image {image} is not listed")
        self.assertEqual(problems({"scripts/stack.mjs": f"the {node} image"}), [])
        for form in ("compactc" + "-0.36.1/bin", "compactc" + "_v0.36.1_x86_64.zip"):
            self.refuses("scripts/compile.sh", form, "compactc 0.36.1 is not a listed release")

    def test_reports_a_profile_source_that_moved(self):
        files = {name: text for name, text in GOOD.items() if name != "Noctium/Target.lean"}
        self.assertEqual(
            script["check"](files, MANIFEST), ["Noctium/Target.lean: missing, update this check"]
        )

    def test_refuses_a_list_whose_tag_or_commit_cannot_be_the_release(self):
        for key, value in (("tag", "zkir-4.0.0-rc.1"), ("commit", "57039d9c")):
            data = copy.deepcopy(LISTED)
            data["releases"][1][key] = value
            with self.assertRaisesRegex(ValueError, f"zkir: the {key} "):
                script["Manifest"](data)


def upstream_page(data, url):
    """Answer a request like the four public sites, from a release list."""
    for release in data["releases"]:
        if url.endswith(f"{release['commit']}/Cargo.lock"):
            if "ledgerCommit" in release:
                return ('[[package]]\nname = "midnight-ledger-v10"\n'
                        'source = "git+https://github.com/midnightntwrk/midnight-ledger?'
                        f'tag=crate-ledger-{release["ledger"]}#{release["ledgerCommit"]}"\n')
            return "".join(
                f'[[package]]\nname = "{name}"\nversion = "{version}"\n'
                for name, version in release["crates"].items()
            )
        if url.endswith(f"/releases/tags/{release['tag']}"):
            assets = [{"name": n, "digest": d} for n, d in release["assets"].items()]
            return json.dumps({"assets": assets})
        for name, digest in release.get("images", {}).items():
            if url.endswith(f"/{name}/tags/{release['version']}"):
                return json.dumps({"digest": digest})
        for name, pin in release.get("npm", {}).items():
            if url.endswith(f"/{name.replace('/', '%2F')}/{pin['version']}"):
                dist = {"integrity": pin["integrity"]}
                return json.dumps({"dist": dist, "gitHead": release["commit"]})
    for item in data["dependencies"]["npm"]:
        if url.endswith(f"/{item['name'].replace('/', '%2F')}/{item['version']}"):
            return json.dumps({"dist": {"integrity": item["integrity"]}, "gitHead": "f" * 40})
    lines = [
        json.dumps({"vers": item["version"], "cksum": item["checksum"]})
        for item in data["dependencies"]["crates"]
        if url.endswith(f"/{item['name']}")
    ]
    return "\n".join(lines)


class ReleaseRequest(unittest.TestCase):
    api = "https://api.github.com/repos/example/project/releases"

    def test_only_direct_api_requests_get_the_job_token(self):
        seen = []

        def open_page(request, timeout):
            seen.append(request.get_header("Authorization"))
            redirected = HTTPRedirectHandler().redirect_request(
                request, None, 302, "Found", {}, "https://example.org/release"
            )
            self.assertIsNone(redirected.get_header("Authorization"))
            return BytesIO(b"release")

        with patch.dict(script["fetch"].__globals__, urlopen=open_page), patch.dict(
            os.environ, MIDNIGHT_RELEASE_TOKEN="job-token"
        ):
            for url in (
                self.api, "http://api.github.com/test", "https://api.github.com.example.org/",
                "https://api.github.com@example.org/", "https://api.github.com:8080/",
                "https://registry.npmjs.org/pkg", "https://crates.io/api", "https://hub.docker.com/",
            ):
                self.assertEqual(script["fetch"](url), "release")
            del os.environ["MIDNIGHT_RELEASE_TOKEN"]
            self.assertEqual(script["fetch"](self.api), "release")
        self.assertEqual(seen, ["Bearer job-token"] + [None] * 8)

    def test_a_refused_lookup_is_not_checked(self):
        for code in (403, 429):
            with self.subTest(code=code), patch("time.sleep"), patch.dict(
                script["fetch"].__globals__,
                urlopen=Mock(side_effect=HTTPError(self.api, code, "rate limit exceeded", {}, None)),
            ):
                with self.assertRaisesRegex(
                    SystemExit, f"^not checked: .*HTTP Error {code}: rate limit exceeded"
                ):
                    script["check_upstream"](MANIFEST, commit_of=Mock(return_value=None))

    def test_a_refused_tag_lookup_is_not_checked(self):
        missing = (ROOT / "build/no-repository").as_uri()
        with self.assertRaisesRegex(SystemExit, f"^not checked: .*{missing}: .+"):
            script["tag_commit"](missing, "v1")


class UpstreamCheck(unittest.TestCase):
    def compare(self, change):
        """Change the published data, keep our list, and return the differences."""
        data = copy.deepcopy(LISTED)
        change({release["name"]: release for release in data["releases"]}, data["dependencies"])
        tags = {(item["repository"], item["tag"]): item["commit"] for item in data["releases"]}
        return script["check_upstream"](
            MANIFEST,
            read=lambda url: upstream_page(data, url),
            commit_of=lambda url, tag: tags.get((url, tag)),
        )

    def test_service_lock_must_use_the_recorded_ledger(self):
        for service in ("node", "indexer"):
            for field, value in (("ledger", LEDGER["version"]), ("ledgerCommit", "0" * 40)):
                with self.subTest(service=service, field=field):
                    found = self.compare(lambda releases, _: releases[service].update({field: value}))
                    self.assertEqual(found, [f"{service}: Cargo.lock differs from the listed ledger"])

    def test_accepts_what_upstream_has(self):
        self.assertEqual(self.compare(lambda releases, old: None), [])

    def test_reports_a_tag_that_moved_or_is_gone(self):
        def move(releases, _):
            releases["node"]["commit"] = OTHER_COMMIT
            releases["indexer"]["tag"] = "v0"
            releases["midnight-js"]["commit"] = OTHER_COMMIT

        node, indexer, js = (RELEASES[name] for name in ("node", "indexer", "midnight-js"))
        self.assertEqual(
            self.compare(move),
            [
                f"node: {node['repository']} has tag {node['tag']} at {OTHER_COMMIT}",
                "node: Cargo.lock differs from the listed ledger",
                f"indexer: {indexer['repository']} has tag {indexer['tag']} at None",
                f"midnight-js: {js['repository']} has tag {js['tag']} at {OTHER_COMMIT}",
                *(
                    f"midnight-js: npm has {name} {pin['version']} from commit {OTHER_COMMIT}"
                    for name, pin in js["npm"].items()
                ),
            ],
        )

    def test_reports_packages_images_and_files_that_differ(self):
        def change(releases, old):
            releases["zkir"]["crates"]["midnight-zkir"] = "4.0.0"
            releases["midnight-js"]["npm"][JS]["integrity"] = "sha512-other"
            releases["node"]["images"][IMAGE] = "sha256:other"
            releases["compactc"]["assets"].popitem()
            old["crates"].pop()
            old["npm"].pop()

        version = ZKIR["crates"]["midnight-zkir"]
        npm = LISTED["dependencies"]["npm"][-1]
        self.assertEqual(
            self.compare(change),
            [
                f"zkir: midnightntwrk/midnight-zkir does not build midnight-zkir {version} "
                "at this commit",
                f"node: Docker Hub does not have {IMAGE}:{RELEASES['node']['version']} "
                "with this digest",
                f"midnight-js: npm does not have {JS} {JS_PIN['version']} with this integrity",
                "compactc: lfdt-minokawa/compact does not have these files in the release "
                f"{RELEASES['compactc']['tag']}",
                f"crates.io does not have {OLD['name']} {OLD['version']} with this checksum",
                f"npm does not have {npm['name']} {npm['version']} with this integrity",
            ],
        )


if __name__ == "__main__":
    unittest.main()
