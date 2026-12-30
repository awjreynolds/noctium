"""Check the compiler identity in real Git repositories with a small Lean package."""
import ast
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
SOURCES, HEADER = IDENTITY["SOURCES"], IDENTITY["HEADER"]
CONTRACT = "tests/Contract.lean"


class CompilerIdentityTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.dict(os.environ, LAKE_ARTIFACT_CACHE="false"))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        toolchain = (ROOT / "lean-toolchain").read_text()
        for path, text in {
            "Noctium/Version.lean": 'def version := "one"\n',
            "Noctium/Compiler.lean": "import Noctium.Version\n",
            "Noctium/Unused.lean": "theorem unused : True := by trivial\n",
            "Noctium/Name.lean": 'def name := "noctium"\n',
            "Noctium.lean": "import Noctium.Version\nimport Noctium.Name\n",
            "NoctiumMain.lean": "import Noctium\ndef main : IO Unit := IO.println version\n",
            "lakefile.lean": (ROOT / "lakefile.lean").read_text(),
            "lake-manifest.json": (ROOT / "lake-manifest.json").read_text(),
            "lean-toolchain": toolchain, HEADER: "first header\n", CONTRACT: "import Noctium.Compiler\n",
            ".gitignore": ".lake\n*.olean*\n*.ir\n", "README.md": "first\n",
        }.items():
            self.write(path, text)
        self.git("init", "-q")
        self.commit()
        self.build()

    def write(self, path, text):
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def git(self, *arguments):
        return subprocess.run(
            ["git", "-c", "user.name=test", "-c", "user.email=test@localhost",
             "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *arguments],
            cwd=self.root, check=True, capture_output=True, text=True).stdout.strip()

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "change")
        return self.git("rev-parse", "HEAD")

    def build(self):
        subprocess.run(["lake", "build", "noctium", "+Noctium.Compiler"], cwd=self.root, check=True, capture_output=True)

    def identify(self):
        return IDENTITY["committed_compiler"](self.root, CONTRACT)

    def digest(self, commit="HEAD"):
        return IDENTITY["compiler_digest"](self.root, commit)

    def emission(self, commit="HEAD"):
        return IDENTITY["compiler_digest"](self.root, commit, CONTRACT)

    def test_emission_tracks_only_reachable_modules_and_flags(self):
        self.write("tests/Tactic.lean", 'import Lean\nmacro "finish" : tactic => `(tactic| trivial)\n')
        self.write("tests/Bridge.lean", "import tests.Tactic\n")
        self.write(CONTRACT, "import /- gap -/ tests.Bridge\nexample : True := by finish\n")
        base = self.commit()
        for name in ("Tactic", "Bridge", "Contract"):
            subprocess.run(["lake", "env", "lean", "-o", f"tests/{name}.olean", f"tests/{name}.lean"],
                           env=dict(os.environ, LEAN_PATH=str(self.root)), cwd=self.root, check=True)
        initial = self.emission()
        wide = self.digest()
        self.assertNotEqual(initial, wide)
        self.assertEqual(self.identify().digest, initial)
        self.assertEqual(IDENTITY["committed_compiler"](self.root, CONTRACT, proof=True).digest, wide)
        with self.assertRaisesRegex(ValueError, "but commit"):
            self.bundled(only=wide)
        for path in ("Noctium/Version.lean", "tests/Bridge.lean", "tests/Tactic.lean",
                     "Noctium/Unused.lean", CONTRACT):
            with self.subTest(path=path):
                original = (self.root / path).read_text()
                value = {
                    CONTRACT: "import Noctium.Unused\n" + original,
                    "tests/Tactic.lean": original.replace("trivial", "exact True.intro"),
                    "Noctium/Version.lean": original.replace("one", "two"),
                    "Noctium/Unused.lean": original.replace("trivial", "exact True.intro"),
                }.get(path, original + "def onlyHere := 42\n")
                self.write(path, value)
                self.commit()
                if path == "Noctium/Unused.lean":
                    self.assertEqual(self.emission(), initial)
                    self.assertNotEqual(self.digest(), wide)
                else:
                    self.assertNotEqual(self.emission(), initial)
                self.write(path, original)
                self.commit()
                self.assertEqual(self.emission(), initial)
        config = (self.root / "lakefile.lean").read_text()
        self.write("lakefile.lean", config.replace("package noctium where", 'package noctium where\n  moreLeancArgs := #["-O0"]'))
        self.commit()
        self.assertNotEqual(self.emission(), initial)
        self.write("lakefile.lean", config)
        self.commit()
        with patch.dict(os.environ, CFLAGS="-O0"):
            self.assertNotEqual(self.emission(), initial)
            self.assertEqual(self.digest(), wide)
        self.assertEqual(self.emission(base), initial)
        self.write("tests/Tactic.lean", "")
        with self.assertRaisesRegex(SystemExit, "tests/Tactic.lean"):
            self.identify()

    def test_library_refuses_unused_simp_arguments(self):
        self.write("Noctium/Unused.lean",
                   "theorem unused (n : Nat) : n + 0 = n := by simp only [Nat.add_zero, Nat.zero_add]\n")
        result = subprocess.run(["lake", "build", "Noctium.Unused"], cwd=self.root,
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("unusedSimpArgs", result.stdout + result.stderr)

    def test_native_inputs_require_review(self):
        config = (self.root / "lakefile.lean").read_text()
        for change, reason in (
                (config.replace("lean_lib Noctium where", "lean_lib Noctium where\n  needs := #[`@/extra]"),
                 "unreviewed compiler dependency"),
                (config.replace("Noctium:shared]", "Noctium:shared, `@/extra]"),
                 "unreviewed compiler dependency"),
                (config.replace("package noctium where", "package noctium where\n  extraDepTargets := #[`extra]"),
                 "unreviewed compiler dependency"),
                (config.replace("lean_lib Noctium where", "lean_lib Noctium where\n  extraDepTargets := #[`extra]"),
                 "unreviewed compiler dependency"),
                (config.replace("package noctium where", 'package noctium where\n  moreLinkArgs := #["extra.o"]'),
                 "unreviewed compiler link input"),
                (config.replace("package noctium where", 'package noctium where\n  weakLinkArgs := #["-Wl,extra.obj"]'),
                 "unreviewed compiler link input"),
                (config + '\nextern_lib extra := pure (Job.pure (System.FilePath.mk "extra.a"))\n', "unreviewed native compiler input"),
                (config.replace("package noctium where", 'package noctium where\n  moreLeanArgs := #["--plugin=extra"]'),
                 "unreviewed compiler loader")):
            with self.subTest(reason=reason):
                self.write("lakefile.lean", change)
                self.commit()
                check = subprocess.run(["lake", "script", "run", "compilerInputs"], input="",
                                       cwd=self.root, text=True, capture_output=True)
                self.assertEqual(check.returncode, 1)
                self.assertIn(reason, check.stderr)
                with self.assertRaisesRegex(ValueError, "Lake refused compiler inputs"):
                    self.emission()
                self.write("lakefile.lean", config)
                self.commit()

    def test_missing_import_is_refused(self):
        self.write(CONTRACT, "import tests.Missing\n")
        self.commit()
        with self.assertRaisesRegex(ValueError, "unresolved"):
            self.emission()

    def test_a_squashed_commit_keeps_the_digest(self):
        before = self.identify()
        self.git("checkout", "-q", "--orphan", "squashed")
        self.write("README.md", "second\n")
        commit = self.commit()
        after = self.identify()
        self.assertEqual(after.digest, before.digest)
        self.assertNotEqual(commit, before.commit)
        self.assertEqual(after.commit, commit)

    def test_every_compiler_source_changes_the_digest(self):
        digests = {self.digest()}
        paths = [name if (self.root / name).is_file() else f"{name}/Version.lean"
                 for name in SOURCES]
        for path in paths:
            self.write(path, (self.root / path).read_text() + "\n")
            self.commit()
            digests.add(self.digest())
        self.assertEqual(len(digests), len(paths) + 1)

    def test_a_renamed_source_changes_the_digest(self):
        before = self.digest()
        self.git("mv", "Noctium/Version.lean", "Noctium/Versions.lean")
        self.commit()
        self.assertNotEqual(self.digest(), before)

    def test_two_sources_with_exchanged_paths_change_the_digest(self):
        before = self.digest()
        first, second = "Noctium/Version.lean", "Noctium/Name.lean"
        self.git("mv", first, "Noctium/Other.lean")
        self.git("mv", second, first)
        self.git("mv", "Noctium/Other.lean", second)
        self.commit()
        self.assertNotEqual(self.digest(), before)

    def test_the_digest_of_an_earlier_commit_needs_no_checkout(self):
        first = self.identify()
        self.write("Noctium/Version.lean", 'def version := "two"\n')
        self.commit()
        self.assertNotEqual(self.digest(), first.digest)
        self.assertEqual(self.emission(first.commit), first.digest)

    def test_a_commit_without_a_compiler_source_is_refused(self):
        self.git("rm", "-q", "lake-manifest.json")
        self.commit()
        with self.assertRaisesRegex(SystemExit, "no compiler source lake-manifest.json"):
            self.digest()

    def test_changed_inputs_are_refused(self):
        for path in ("Noctium/Version.lean", "Noctium/New.lean", "lean-toolchain", HEADER,
                     CONTRACT):
            for staged in (False, True):
                with self.subTest(path=path, staged=staged):
                    self.write(path, "changed\n")
                    if staged:
                        self.git("add", path)
                    with self.assertRaisesRegex(SystemExit, f"commit these.*\n.*{path}"):
                        self.identify()
                    self.git("reset", "-q")
                    self.git("checkout", "-q", "--", ".")
                    self.git("clean", "-fdq")

    def test_a_change_outside_the_inputs_keeps_the_identity(self):
        before = self.identify()
        self.write("README.md", "second\n")
        self.assertEqual(self.identify(), before)
        self.commit()
        self.assertEqual(self.identify().digest, before.digest)
        self.assertEqual(self.identify().commit, self.git("rev-parse", "HEAD"))

    def test_stale_contract_import_is_refused(self):
        self.write(CONTRACT, "import Noctium.Unused\n")
        self.commit()
        subprocess.run(["lake", "build", "+Noctium.Unused"], cwd=self.root, check=True, capture_output=True)
        self.identify()
        self.write("Noctium/Unused.lean", "theorem updated : True := by trivial\n")
        self.commit()
        self.build()
        for proof in (False, True):
            with self.subTest(proof=proof), self.assertRaisesRegex(SystemExit, "older than its sources"):
                IDENTITY["committed_compiler"](self.root, CONTRACT, proof=proof)

    def test_a_compiler_older_than_its_sources_is_refused(self):
        self.write("Noctium/Version.lean", 'def version := "two"\n')
        self.commit()
        with self.assertRaisesRegex(SystemExit, "older than its sources"):
            self.identify()
        self.build()
        self.identify()

    def test_the_header_belongs_to_the_named_commit(self):
        self.write(HEADER, "second header\n")
        commit = self.commit()
        compiler = self.identify()
        self.assertEqual(compiler.commit, commit)
        self.assertEqual(compiler.header.read_text().strip(),
                         self.git("show", f"{compiler.commit}:{HEADER}"))

    def bundles(self, **digests):
        """Write one manifest for each digest and return the bundle folders by name."""
        folders = {}
        for name, digest in digests.items():
            self.write(f".lake/{name}/manifest.json", json.dumps(
                {"compiler": {"sourceDigest": digest} if digest else {},
                 "entries": [{"role": "source", "name": CONTRACT}]}))
            folders[name] = self.root / ".lake" / name
        return folders

    def bundled(self, **digests):
        return IDENTITY["bundled_compiler"](self.root, self.bundles(**digests))

    def test_the_bundles_name_the_compiler_of_the_checkout(self):
        digest = self.emission()
        self.assertEqual(self.bundled(first=digest, second=digest), digest)
        for digests, message in (
            ({"first": digest, "second": None}, "^second names no compiler digest$"),
            ({"first": digest, "second": digest.upper()}, "^second names no compiler digest$"),
            ({"first": digest, "second": "6" * 64},
             "^second and first name different compilers$"),
            ({"first": "6" * 64, "second": "6" * 64},
             f"^the bundles name compiler {'6' * 64}, but commit [0-9a-f]{{40}} "
             f"has compiler {digest}$"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.bundled(**digests)

    def test_bundles_of_an_older_compiler_are_refused(self):
        digest = self.emission()
        self.write("README.md", "second\n")
        self.commit()
        self.assertEqual(self.bundled(only=digest), digest)
        self.write("Noctium/Version.lean", 'def version := "two"\n')
        self.commit()
        with self.assertRaisesRegex(ValueError, f"^the bundles name compiler {digest}, but "):
            self.bundled(only=digest)

    def test_a_record_names_the_compiler_of_its_evidence(self):
        check, record = IDENTITY["check_compiler"], {"compilerDigest": "a" * 64}
        check(record)
        check(record, "a" * 64)
        for bad in ({}, {"compilerDigest": None}, {"compilerDigest": "A" * 64},
                    {"compilerDigest": "a" * 63}):
            with self.subTest(bad=bad), self.assertRaisesRegex(
                    ValueError, "^the record names no compiler digest$"):
                check(bad)
        with self.assertRaisesRegex(
                ValueError, "^the record names another compiler digest than its bundles$"):
            check(record, "b" * 64)


RECIPE = re.compile(r"""schemaVersion["']?\s*:\s*(\d+)\s*,\s*["']?(compiler\w+)["']?"""
                    r"""(?:\s*:\s*([^,}]+))?\s*,\s*["']?files""")
SHARED_CALL = re.compile(r"""committed_compiler(?:["']\])?\(|compiler_identity\.py["',\s]+built""")
FIXED = re.compile(r"""\b(?:compiler(?!Manifest)\w*|digest|commit)["']?\s*[=:]\s*"""
                   r"""["'][0-9a-f]{40,64}["']""", re.I)
ASSEMBLES = re.compile(r"""["'\s]assemble["'\s,](?!\s*:)""")


def with_checkout(text, checkout):
    """Add the shared program that names the compiler, for a file that loads it and calls it."""
    loaded = re.search(r"""(?:from |import\()["'][./]*project-checkout\.ts["']""", text)
    return f"{text}\n{checkout}" if loaded and "checkoutCompiler(target)" in text else text


def recipe_faults(text):
    recipes = RECIPE.findall(text)
    if not recipes:
        named = re.search(r"compiler(?:Digest|Revision)", text)
        return ["unreadable recipe"] if ASSEMBLES.search(text) and named else []
    faults = []
    if any((version, field) != ("2", "compilerDigest") for version, field, _ in recipes):
        faults.append("old recipe")
    if any(value.strip() not in ("", "compiler.digest", "compiler_digest", "checkoutCompiler(target)")
           for _, _, value in recipes) or FIXED.search(text):
        faults.append("fixed compiler")
    if re.search(r'"(?:certificate|certificates|leanVerifiedStatements)"', text) and not re.search(
            r"committed_compiler\([^;]*?\bproof=True\s*\)", text):
        faults.append("narrow proof identity")
    if not SHARED_CALL.search(text):
        faults.append("own compiler identity")
    return faults


def stored_recipe_fault(root, recipe):
    if not isinstance(recipe, dict) or not {"compilerDigest", "compilerRevision"} & recipe.keys():
        return False
    files = recipe.get("files")
    parts = [part for part in files if isinstance(part, dict)] if isinstance(files, list) else []
    return any(part.get("role") == "profile" and (root / part["input"]).is_file() for part in parts)


def without_build_inventory(source):
    lines = source.splitlines(keepends=True)
    for node in ast.walk(ast.parse(source)):
        if not isinstance(node, ast.Assign) or not isinstance(node.value, ast.Dict):
            continue
        if not any(isinstance(t, ast.Name) and t.id == "build_options" for t in node.targets):
            continue
        for key, value in zip(node.value.keys, node.value.values):
            if isinstance(key, ast.Constant) and key.value == "bundle" and isinstance(value, ast.List):
                command = ast.literal_eval(value)
                if command[-3:] == ["--bin", "noctium-bundle", "assemble"]:
                    lines[value.end_lineno - 1] = lines[value.end_lineno - 1][:value.end_col_offset].replace(
                        '"assemble"', '""') + lines[value.end_lineno - 1][value.end_col_offset:]
    return "".join(lines)


class LakeInventoryTests(unittest.TestCase):
    def test_ticket_terms_supply_the_staged_verification_imports(self):
        run = runpy.run_path(str(ROOT / "scripts/proofs/replay-ticket-pair.py"))["run_live"]
        original = subprocess.run

        def inspect(command, **kwargs):
            if command[:3] == ["lake", "build", "--no-build"]:
                self.assertIn("+Noctium.Verification.AtomicPair", command)
                self.assertIn("+Noctium.Verification.SourceEffects", command)
                raise ValueError("checked staged terms")
            return original(command, **kwargs)

        with patch("subprocess.run", inspect), self.assertRaisesRegex(ValueError, "checked staged terms"):
            run(None, None)

    def test_proof_identity_ignores_build_flags(self):
        digest = IDENTITY["compiler_digest"]
        wide = digest(ROOT, "HEAD")
        with patch.dict(os.environ, CFLAGS="-O1"), patch.dict(os.environ, LEAN_CC="another-cc"):
            self.assertEqual(digest(ROOT, "HEAD"), wide)


    def test_executable_and_shared_library_match_lake(self):
        rows = subprocess.check_output(["lake", "-J", "query", "+NoctiumMain:transImports",
                                        "Noctium:modules"], cwd=ROOT, text=True).splitlines()
        executable, library = map(json.loads, rows)
        expected = {name.replace(".", "/") + ".lean" for name in executable + library}
        expected.add("NoctiumMain.lean")
        files = IDENTITY["source_tree"](ROOT, "HEAD")
        modules, flags = IDENTITY["output_modules"](ROOT, files, [])
        self.assertEqual(modules, expected)
        self.assertTrue(any(flags))
        self.assertIn("Noctium/Claim.lean", modules)


class RecipeWriterTests(unittest.TestCase):
    def test_certificate_bundles_require_proof_scope(self):
        guarded = (ROOT / "scripts/proofs/replay-guarded-witness-comparison.sh").read_text()
        self.assertEqual(recipe_faults(guarded), [])
        self.assertIn("narrow proof identity", recipe_faults(guarded.replace(", proof=True", "")))

    def test_the_shared_program_counts_only_when_it_is_loaded(self):
        checkout = (ROOT / "scripts/project-checkout.ts").read_text()
        good = (ROOT / "scripts/proofs/either-key-localnet.mjs").read_text()
        self.assertEqual(recipe_faults(with_checkout(good, checkout)), [])
        for old, new in (("project-checkout.ts", "own-checkout.ts"), ("compilerDigest: checkoutCompiler(target)", 'compilerDigest: "' + "a" * 64 + '"')):
            self.assertIn(old, good)
            self.assertNotEqual(recipe_faults(with_checkout(good.replace(old, new), checkout)), [])

    def test_every_recipe_takes_its_compiler_from_the_checkout(self):
        listing = subprocess.run(["git", "ls-files", "-z", "--", "scripts", "sdk"], cwd=ROOT,
                                 check=True, capture_output=True, text=True).stdout
        sources = {name: (ROOT / name).read_text() for name in listing.split("\0")
                   if name.endswith((".py", ".sh", ".mjs", ".js", ".ts"))}
        writers = {name for name, text in sources.items() if RECIPE.search(text)}
        self.assertLessEqual({"scripts/proofs/build-layout-migration-bundles.py",
                              "scripts/proofs/build-private-counter-bundle.sh",
                              "scripts/localnet10/bundle.mjs",
                              "sdk/typescript/test/prepare-qualification.py"}, writers)
        inventory = "scripts/localnet10/coin_readiness.py"
        sources[inventory] = without_build_inventory(sources[inventory])
        checkout = sources["scripts/project-checkout.ts"]
        self.assertEqual(recipe_faults(sources["scripts/project-build.ts"]), ["own compiler identity"])
        faults = {name: recipe_faults(with_checkout(text, checkout)) for name, text in sources.items()}
        self.assertEqual({name: found for name, found in faults.items() if found}, {})

    def test_no_stored_recipe_for_a_present_profile_names_a_compiler(self):
        listing = subprocess.run(["git", "grep", "-lz", "-E", "compiler(Digest|Revision)", "--",
                                  "*.json"], cwd=ROOT, check=True, capture_output=True, text=True)
        stored = [name for name in listing.stdout.split("\0") if name]
        self.assertTrue(stored)
        faults = [name for name in stored
                  if stored_recipe_fault(ROOT, json.loads((ROOT / name).read_text()))]
        self.assertEqual(faults, [])

    def test_a_stored_recipe_with_a_compiler_is_found(self):
        profile = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        recipe = {"files": [{"role": "profile", "name": "target.json", "input": profile}]}
        self.assertFalse(stored_recipe_fault(ROOT, recipe))
        for field, value in (("compilerDigest", "a" * 64), ("compilerRevision", "a" * 40)):
            with self.subTest(field=field):
                self.assertTrue(stored_recipe_fault(ROOT, {**recipe, field: value}))

    def test_an_assembly_beside_a_recorded_command_is_checked(self):
        command = '["--bin", "noctium-bundle", "assemble"]'
        inventory = 'build_options = {"bundle": ' + command + '}\nvalue = record["compilerDigest"]\n'
        self.assertEqual(recipe_faults(without_build_inventory(inventory)), [])
        self.assertEqual(recipe_faults(without_build_inventory(inventory + "run(" + command + ")")),
                         ["unreadable recipe"])

    def test_a_fixed_or_own_compiler_identity_is_found(self):
        call = "compiler = committed_compiler(root)\n"
        recipe = '{"schemaVersion": 2, "compilerDigest": compiler.digest, "files": files}'
        self.assertEqual(recipe_faults(call + recipe), [])
        reader = 'found = manifest["compilerDigest"]\nsteps = {"assemble": entry}\n'
        self.assertEqual(recipe_faults(reader), [])
        self.assertEqual(recipe_faults('build({"assemble": entry}, manifest["compilerDigest"])'), [])
        for text, fault in (
            (call + recipe.replace("compiler.digest", '"' + "a" * 64 + '"'), "fixed compiler"),
            (call + recipe.replace("compiler.digest", "COMPILER"), "fixed compiler"),
            (call + 'compiler_digest = "' + "a" * 64 + '"\n' + recipe, "fixed compiler"),
            (call + 'compiler = SimpleNamespace(digest="' + "a" * 64 + '")\n' + recipe,
             "fixed compiler"),
            (call + recipe.replace("Digest", "Revision"), "old recipe"),
            (call + recipe.replace("2", "1"), "old recipe"),
            ("compiler = own_identity(root)\n" + recipe, "own compiler identity"),
            (call + 'run("assemble", {"compilerDigest": digest})', "unreadable recipe"),
        ):
            with self.subTest(text=text):
                self.assertEqual(recipe_faults(text), [fault])


if __name__ == "__main__":
    unittest.main()
