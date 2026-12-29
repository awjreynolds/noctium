"""Run with python3 tests/compiler-core/test_flow.py after lake build noctium."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
HEADER = "import Noctium.Compiler\nopen scoped Noctium\n"
PLAIN = "noctium_circuit plain where\nend\n"
TARGET = "midnight-ledger-10-zkir-4.0.0-rc.2"
LIMIT = "native producer invariant: native producer resource limit exceeded"
ROLES = [[], *(["--emit", role] for role in ("control", "ledger", "observations", "specialization", "standalone"))]

MODULE = """def moduleSource : Specialization.Program := {
  base := {witnesses := oversized.witnesses}
  declarations := [{
    id := ⟨0, 0⟩, name := "pick"
    values := [("first", .bytes (.literal 1024)), ("second", .bytes (.literal 1024))]
    body := [.evaluate (.witnessCall "pick-value" "choose" []), .return none]}]
  exports := [{name := "pick", target := ⟨0, 0⟩, inputs := [
    {name := "first", type := .bytes (.literal 1024), visibility := .private},
    {name := "second", type := .bytes (.literal 1024), visibility := .private}]}]}
def moduleRoot : Modules.Definition := {
  members := [
    {id := 0, name := "invoke", kind := .witness, sourceExport? := some {
      program := `moduleSource, exportName := "pick"}},
    {id := 1, name := "dispatch", kind := .entrypoint, visibility := .public}]
  entrypoints := [{«member» := 1, name := "dispatch", circuit := .localMember 0}]
  exports := [{name := "pick", target := .localMember 1}]}
noctium_module from moduleRoot
def moduleRequest : Modules.Request := {sourceName := `moduleRoot, arguments := []}
"""


class CompilerFlow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temp = tempfile.TemporaryDirectory(dir=scratch)
        cls.addClassCleanup(cls.temp.cleanup)
        cls.work = Path(cls.temp.name)
        search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
        cls.env = dict(os.environ, NOCTIUM_USE_LEAN_PATH="1", LEAN_PATH=f"{cls.work}{os.pathsep}{search.strip()}")

    def run_command(self, *args):
        return subprocess.run(args, cwd=ROOT, env=self.env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)

    def refused(self, message, *args):
        result = self.run_command(*args)
        self.assertEqual(result.returncode, 1, result.stdout)
        errors = [line.split(": error: ", 1)[1] for line in result.stdout.splitlines() if ": error: " in line]
        self.assertIn(message, errors, result.stdout)

    def source(self, body):
        source = self.work / f"{self._testMethodName}.lean"
        source.write_text(HEADER + body)
        return source

    def compile_refused(self, source, message, *options):
        output = self.work / self._testMethodName
        self.refused(message, CLI, "compile", source, "--output", output, *options)
        self.assertFalse(output.exists())

    def test_unusual_name(self):
        source = self.source("noctium_circuit «odd/name» where\nend\n#noctium_check\n")
        result = self.run_command("lean", source)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, f"{source}:5:0: error: declaration name is not a safe artifact filename: «odd/name»\n")

    def test_written_name_outside_ascii(self):
        self.compile_refused(self.source("noctium_circuit «two words» where\nend\n"),
                             "name '«two words»' has a character outside ASCII; "
                             "use ASCII letters, digits and '_'")

    def test_prior_error(self):
        self.refused("cannot export Noctium artifacts after source elaboration errors",
                     "lean", self.source('''run_cmd do
  Lean.logError "prior error"
  Lean.Elab.Command.elabCommand (← `(#noctium_check))
'''))

    def test_no_circuits(self):
        self.refused("source contains no Noctium circuit declarations", "lean", self.source("#noctium_check\n"))

    def test_imported_witness(self):
        library = self.work / "Imported.lean"
        library.write_text(HEADER + """noctium_witness_circuit remote where
  public seed : Native
  output value : Native := seed
end
""")
        result = self.run_command("lean", "--root", self.work, "-o", library.with_suffix(".olean"), library)
        self.assertEqual(result.returncode, 0, result.stdout)
        source = self.work / "Client.lean"
        source.write_text("import Imported\n" + HEADER + PLAIN + """noctium_contract Local where
  entry takeValue uses remote where
    return result : Native := value
  end
end
#noctium_check
""")
        self.refused("contract entrypoint references imported circuit 'remote'; include its source declaration in this compilation unit",
                     "lean", source)

    def test_marker_text_is_plain_data(self):
        marker = "<unsupported-expression>"
        source = self.source(f"""noctium_circuit plain where
  output marker : Bytes32 := bytes32("{marker}")
end
noctium_witness_circuit authored where
  output marker : Bytes32 := disclose(bytes32("{marker}"))
end
""")
        output = self.work / "marker"
        result = self.run_command(CLI, "compile", source, "--output", output)
        self.assertEqual(result.returncode, 0, result.stdout)
        observations = json.loads((output / "authored.observations.json").read_text())
        self.assertEqual(observations["explicitReleases"], [f'bytes32("{marker}")'])
        for name in ("plain", "authored"):
            rows = json.loads((output / f"{name}.zkir").read_text())["instructions"]
            digits = [row["a"] for row in rows if row["op"] == "add"][:len(marker) - 1]
            first = next(row["b"] for row in rows if row["op"] == "mul")
            found = bytes(int(digit, 16) for digit in [first, *digits])
            self.assertEqual(found[::-1].decode(), marker)

    def test_unknown_requirement(self):
        self.refused(f"unknown Noctium source target requirement 'unknown', expected '{TARGET}'",
                     CLI, "check", self.source('set_option noctium.requiredTarget "unknown"\n' + PLAIN))

    def test_profile(self):
        profile = json.loads((ROOT / f"profiles/{TARGET}-target.json").read_text())
        profile["name"] = "unknown"
        literal = json.dumps(json.dumps(profile))
        self.refused(f"invalid target profile: unsupported target profile name 'unknown', expected '{TARGET}'",
                     "lean", self.source(f"#noctium_check_target {literal}\n"))

    def test_compile_arguments(self):
        profile = json.dumps((ROOT / f"profiles/{TARGET}-target.json").read_text())
        directory = json.dumps(str(self.work / "unexpected"))
        for roles, target, extra, message in [
            ([], "", ' "extra"', "unexpected compile argument"),
            ([], "unknown", "", "unsupported binding target 'unknown'"),
            (["unknown"], "", "", "unknown artifact role 'unknown'"),
            (["witness"], "", "", "--emit witness requires --emit ledger or --emit standalone"),
            (["standalone"], "typescript", "", "--bindings typescript requires ledger artifacts"),
            (["ledger"], "rust", "", "--bindings rust requires ledger and witness artifacts"),
        ]:
            with self.subTest(message=message):
                selection = json.dumps(json.dumps(roles))
                command = f'#noctium_compile_target {directory} {profile} "" {selection} "{target}"{extra}\n'
                self.refused(message, "lean", self.source(PLAIN + command))
                self.assertFalse((self.work / "unexpected").exists())

    def test_migration_typescript(self):
        self.compile_refused(self.source("""noctium_migration Widen where
  prior count : UInt 8
  next count : UInt 16 := count
end
"""), "a migration has no TypeScript binding; the layout migration host runs it", "--bindings", "typescript")

    def test_empty_roles(self):
        self.compile_refused(self.source(PLAIN), "source has no artifacts for the selected roles", "--emit", "ledger")

    def test_typescript_without_entry(self):
        self.compile_refused(self.source(PLAIN), "--bindings typescript requires a ledger entrypoint",
                             "--bindings", "typescript")

    def test_rust_without_host(self):
        self.compile_refused(self.source(PLAIN), "--bindings rust requires a ledger entrypoint with a host witness",
                             "--bindings", "rust")

    def test_structured_requires_witness(self):
        self.compile_refused("tests/StructuredLedgerWitness.lean",
                             "ledger entrypoint 'StructuredLedgerWitness.advance' requires --emit witness",
                             "--emit", "ledger")

    def test_circuit_requires_witness(self):
        self.compile_refused("examples/PrivateStateCounter.lean",
                             "ledger entrypoint 'NoctiumExamples.PrivateStateCounter.advance' requires --emit witness",
                             "--emit", "ledger")

    def test_circuit_without_host_effects_needs_no_witness(self):
        output = self.work / self._testMethodName
        result = self.run_command(CLI, "compile", "tests/GroupedCallArguments.lean", "--emit", "ledger",
                                  "--output", output)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertTrue((output / "OrderTarget.pay.impact.json").is_file())
        self.assertEqual(list(output.glob("*.witness*")), [])

    def test_plan_metadata(self):
        cells = "".join(f"  cell item{i} : Native\n" for i in range(14))
        self.compile_refused(self.source(PLAIN + "noctium_contract Full where\n  cell blob : OpaqueBytes\n" +
                                         cells + "  entry readValue uses plain where\n  end\nend\n"),
                             "invalid native plan metadata: a contract storing OpaqueBytes has at most 14 ledger fields")

    def test_constructor_typescript(self):
        self.compile_refused("tests/compiler-core/Rows.lean",
                             "invalid TypeScript interface for RowContract.update: unsupported constructor witness",
                             "--bindings", "typescript")

    def witness_limit(self, declaration):
        body = (HERE / "WitnessLimit.lean").read_text()
        source = self.work / f"{self._testMethodName}.lean"
        program = body + declaration + "\n#noctium_check\n"
        source.write_text(program.replace("1024", "1"))
        control = self.run_command("lean", source)
        self.assertEqual(control.returncode, 0, control.stdout)
        self.assertIn("checked 1 circuit(s)", control.stdout)
        declarations = body + declaration + "\n"
        source.write_text(declarations)
        declared = self.run_command("lean", source)
        self.assertEqual((declared.returncode, declared.stdout), (0, ""))
        source.write_text(program)
        result = self.run_command("lean", source)
        self.assertEqual(result.returncode, 1, result.stdout)
        site = f"{source}:{len(declarations.splitlines()) + 1}:0: error: "
        errors = [line for line in result.stdout.splitlines() if ": error: " in line]
        self.assertEqual(len(errors), 1, result.stdout)
        self.assertTrue(errors[0].startswith(site) and errors[0].endswith(LIMIT), result.stdout)
        self.assertNotIn("checked ", result.stdout)
        source.write_text(declarations)
        edited = self.run_command(*self.compiled_lean(), "-D", "Elab.inServer=true", source)
        start = len(declarations.splitlines()) - len(declaration.splitlines()[-1:]) + 1
        errors = [line for line in edited.stdout.splitlines() if ": error: " in line]
        self.assertEqual(len(errors), 1, edited.stdout)
        self.assertTrue(errors[0].endswith(LIMIT), edited.stdout)
        place = int(errors[0].removeprefix(f"{source}:").split(":")[0])
        self.assertIn(place, range(len(body.splitlines()) + 1, start + 1), edited.stdout)
        output = self.work / f"{self._testMethodName}-output"
        for command in (["check"], *(["compile", "--output", output, *roles] for roles in ROLES)):
            with self.subTest(command=command):
                refused = self.run_command(CLI, command[0], source, *command[1:])
                self.assertEqual(refused.returncode, 1, refused.stdout)
                self.assertIn(LIMIT, refused.stdout)
                self.assertFalse(output.exists())

    def compiled_lean(self):
        library = next(path for path in (ROOT / ".lake/build/lib").glob("libnoctium_Noctium.*")
                       if path.suffix in (".dylib", ".so"))
        return ["lean", f"--load-dynlib={library}"]

    def place_of_refusal(self, inputs, value, message, control, first=""):
        before = (f"{HEADER}open Noctium\ndef flagsWire : Helpers.Wire.Codec := "
                  "{payload := .vector 2 (.scalar .bool), frameBytes := 2}\n"
                  f"noctium_witness_circuit later using flagsWire where\n{inputs}{first}")
        source = self.work / f"{self._testMethodName}.lean"
        output = self.work / f"{self._testMethodName}-output"
        editor = [*self.compiled_lean(), "-D", "Elab.inServer=true", source]
        commands = [editor, [CLI, "check", source], [CLI, "compile", source, "--output", output]]
        source.write_text(f"{before}  output answer := disclose(tuple({control}))\nend\n")
        for command in commands[:2]:
            result = self.run_command(*command)
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("error", result.stdout)
        source.write_text(f"{before}  output answer := disclose(tuple({value}))\nend\n")
        self.assertEqual(self.run_command(*self.compiled_lean(), source).returncode, 0)
        line = before.count("\n") + 1
        expected = f"{source}:{line}:2: error: {source}:{line}:3: {message}"
        for command in commands:
            with self.subTest(command=command[1]):
                result = self.run_command(*command)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertEqual([text for text in result.stdout.splitlines() if ": error: " in text], [expected])
                self.assertFalse(output.exists())

    def test_place_of_a_refused_fold(self):
        inputs = "  public small : UInt 8\n  public blob : OpaqueBytes\n  public flags : Payload flagsWire\n"
        self.place_of_refusal(inputs, "fold(blob, [flags], fun total item => total)",
                              "unsupported OpaqueBytes expression in Compress projection",
                              "fold(small, [flags], fun total item => total)")

    def test_place_of_a_refused_map(self):
        inputs = "  public small : UInt 8\n  public text : OpaqueString\n"
        self.place_of_refusal(inputs, "map([tuple(small, small)], fun item => text)",
                              "unsupported OpaqueString expression in Compress projection",
                              "map([tuple(small, small)], fun item => item)")

    def test_a_shared_cause_marks_the_declaration(self):
        source = self.work / "like.lean"
        source.write_text(f"{HEADER}noctium_witness_circuit like where\n  public small : UInt 8\n"
                          "  public text : OpaqueString\n  output a := disclose(tuple(small))\n"
                          "  output ab := disclose(tuple(map([tuple(small, small)], fun item => text)))\nend\n")
        result = self.run_command(CLI, "check", source)
        self.assertTrue(result.stdout.startswith(f"{source}:3:0: error: {source}:3:1: unsupported OpaqueString"),
                        result.stdout)

    def test_place_of_a_refused_size(self):
        inputs = "  public small : UInt 8\n  public digest : Bytes32\n"
        self.place_of_refusal(inputs, "map([digest], fun item => add(item, 1))", LIMIT,
                              "map([digest], fun item => item)", "  output first := disclose(tuple(small))\n")

    def test_witness_circuit_limit(self):
        self.witness_limit('noctium_witness_circuit pick from oversized entry "pick"')

    def test_hosted_entry_limit(self):
        self.witness_limit('''noctium_contract Hosted where
  cell saved : Native
  entry pick from oversized entry "pick" end
end''')

    def test_module_witness_limit(self):
        self.witness_limit(f"{MODULE}noctium_module_contract ModuleLimit from moduleRequest")

    def test_an_imported_module_writes_its_witness_with_its_own_source(self):
        owner = self.work / "Owner.lean"
        body = (HERE / "WitnessLimit.lean").read_text() + f"{MODULE}noctium_module_contract ModuleLimit from moduleRequest"
        owner.write_text(body.replace("1024", "1"))
        built = self.run_command("lean", "-R", self.work, "-o", self.work / "Owner.olean", owner)
        self.assertEqual(built.returncode, 0, built.stdout)
        user = self.work / "User.lean"
        user.write_text("import Owner\nopen scoped Noctium\n" + PLAIN)
        for source in (owner, user):
            output = self.work / source.stem
            result = self.run_command(CLI, "compile", source, "--output", output)
            self.assertEqual(result.returncode, 0, result.stdout)
            witnesses = sorted(path.name for path in output.glob("*.witness*.json"))
            if source == owner:
                self.assertIn("ModuleLimit.pick.witness.json", witnesses)
                self.assertIn("ModuleLimit.pick.witness.control.json", witnesses)
            else:
                self.assertEqual(witnesses, [])


    def test_lean_guards(self):
        for name in ("Accepted", "HostedEntry", "Resolve", "AsciiNames"):
            with self.subTest(name):
                result = self.run_command("lean", f"tests/compiler-core/{name}.lean")
                self.assertEqual((result.returncode, result.stdout), (0, ""))

    def test_output_folder_leaves_no_trace(self):
        for name in ("prior", "replacement"):
            made = []
            for folder in ("a", "a-much-longer-folder-name"):
                output = self.work / name / folder
                result = self.run_command(CLI, "compile", f"tests/staged-layouts/{name}/StagedLayouts.lean",
                                          "--output", output)
                self.assertEqual(result.returncode, 0, result.stdout)
                made.append({path.relative_to(output).as_posix(): path.read_bytes()
                             for path in output.rglob("*") if path.is_file()})
            self.assertGreater(len(made[0]), 10)
            self.assertEqual(sorted(made[0]), sorted(made[1]))
            self.assertEqual([path for path in made[0] if made[0][path] != made[1][path]], [])

    def test_each_copy_of_a_relation_is_the_circuit_file(self):
        output = self.work / "copies"
        result = self.run_command(CLI, "compile", "examples/PrivateStateCounter.lean", "--output", output)
        self.assertEqual(result.returncode, 0, result.stdout)
        rows = json.loads((output / "noctium.json").read_text())["hostWitnessPlans"]
        self.assertEqual(sorted(row["target"] for row in rows), ["entrypoint", "standalone"])
        for row in rows:
            with self.subTest(row["bindingFile"]):
                stem = row["bindingFile"].removesuffix(".witness.json")
                relation = json.loads((output / f"{stem}.zkir").read_text())
                binding = json.loads((output / row["bindingFile"]).read_text())
                control = json.loads((output / row["controlFile"]).read_text())
                self.assertEqual(binding["nativeRelation"], relation)
                self.assertEqual(json.loads(control["binding"]), binding)

    def test_a_witness_belongs_to_the_declaration_that_names_it(self):
        text = (HERE / "WitnessDeclaration.lean").read_text()
        written = {}
        for name in ("pick", "other"):
            source = self.work / "Declared.lean"
            source.write_text(text.replace("noctium_circuit pick", f"noctium_circuit {name}")
                              .replace("uses pick", f"uses {name}"))
            output = self.work / f"declared-{name}"
            result = self.run_command(CLI, "compile", source, "--output", output, "--bindings", "rust")
            self.assertEqual(result.returncode, 0, result.stdout)
            written[name] = {path.relative_to(output).as_posix(): path.read_text()
                             for path in output.rglob("*") if path.is_file()}
        alone = {path: text for path, text in written["other"].items()}
        for path in ("Outer.put.impact.json", "noctium.json"):
            document = json.loads(alone[path])
            circuits = [document["circuit"]] if "circuit" in document else document["circuits"]
            for item in circuits:
                if item["name"] == "other":
                    item["name"] = "pick"
                    if item.get("file") == "other.zkir":
                        item["file"] = "pick.zkir"
            for contract in document.get("contracts", []):
                for entry in contract["entrypoints"]:
                    if entry["circuit"] == "other":
                        entry["circuit"] = "pick"
            for row in document.get("artifacts", []):
                if row["file"] == "other.zkir":
                    row["file"] = "pick.zkir"
            alone[path] = document
        alone["pick.zkir"] = alone.pop("other.zkir")
        both = dict(written["pick"])
        for path in ("Outer.put.impact.json", "noctium.json"):
            both[path] = json.loads(both[path])
        for document in (alone["noctium.json"], both["noctium.json"]):
            for contract in document["contracts"]:
                for entry in contract["entrypoints"]:
                    if contract["name"] == "Outer":
                        entry.pop("nativePlanSha256")
        self.assertEqual(sorted(both), sorted(alone))
        for path in both:
            with self.subTest(path):
                self.assertEqual(both[path], alone[path])
        self.assertIn("Inner.run.witness.json", both)
        self.assertNotIn("Outer.put.witness.json", both)
        for files in written.values():
            self.names_its_own_file(files, "Inner.run", "Inner.__moduleCircuit.pick.zkir")
        self.names_its_own_file(written["pick"], "Outer.put", "pick.zkir")
        output = self.work / "declared-ledger"
        result = self.run_command(CLI, "compile", source, "--output", output,
                                  "--emit", "ledger", "--emit", "witness")
        self.assertEqual(result.returncode, 0, result.stdout)
        for entry in ("Inner.run", "Outer.put"):
            plan = json.loads((output / f"{entry}.impact.json").read_text())
            self.assertNotIn("file", plan["circuit"])

    def names_its_own_file(self, files, entry, circuit):
        plan = json.loads(files[f"{entry}.impact.json"])["circuit"]
        self.assertEqual(plan["file"], circuit)
        self.assertIn(circuit, files)
        rows = [row for row in json.loads(files["noctium.json"])["circuits"] if row["file"] == circuit]
        self.assertEqual(len(rows), 1)
        schema = {key: value for key, value in rows[0].items() if key != "assertionDiagnostics"}
        self.assertEqual(schema | {"name": plan["name"]}, plan)

    def test_a_plan_names_a_standalone_file_only_for_a_standalone_circuit(self):
        output = self.work / "standalone-rows"
        result = self.run_command(CLI, "compile", "tests/StandaloneRows.lean", "--output", output)
        self.assertEqual(result.returncode, 0, result.stdout)
        named = {path.name.removesuffix(".impact.json"):
                 json.loads(path.read_text())["circuit"].get("file")
                 for path in output.glob("*.impact.json")}
        circuits = json.loads((output / "noctium.json").read_text())["circuits"]
        self.assertIsNone(named.pop("Widened.migrate"))
        self.assertEqual(sorted(named), ["Range.move", "Stored.keep", "Subtract.take"])
        self.assertEqual(sorted(named.values()), sorted(row["file"] for row in circuits))

    def test_two_contracts_from_one_module(self):
        body = (HERE / "WitnessLimit.lean").read_text()
        owners = ("First", "Second")
        source = self.work / "TwoOwners.lean"
        source.write_text((body + MODULE).replace("1024", "1") + "".join(
            f"noctium_module_contract {owner} from moduleRequest\n" for owner in owners))
        output = self.work / "two-owners"
        result = self.run_command(CLI, "compile", source, "--output", output, "--bindings", "rust")
        self.assertEqual(result.returncode, 0, result.stdout)
        files = {path.relative_to(output).as_posix(): path.read_text()
                 for path in output.rglob("*") if path.is_file()}
        metadata = json.loads(files["noctium.json"])
        circuits = {row["name"]: row for row in metadata["circuits"]}
        alone = [row for row in metadata["hostWitnessPlans"] if row["target"] == "standalone"]
        self.assertEqual(sorted(row["circuit"] for row in alone), sorted(circuits))
        self.assertEqual(len({row["bindingFile"] for row in alone}), len(owners))
        for row in alone:
            name = row["circuit"]
            self.assertEqual(row["bindingFile"], f"{name}.witness.json")
            self.assertEqual(row["controlFile"], f"{name}.witness.control.json")
            binding = json.loads(files[row["bindingFile"]])
            self.assertEqual(binding["circuitName"], name)
            self.assertEqual(binding["nativeRelation"], json.loads(files[circuits[name]["file"]]))
            self.assertEqual(json.loads(json.loads(files[row["controlFile"]])["binding"]), binding)
        for owner in owners:
            own = [name for name in circuits if name.startswith(f"{owner}.")]
            self.assertEqual(len(own), 1, circuits)
            self.names_its_own_file(files, f"{owner}.pick", f"{own[0]}.zkir")
            target = json.loads(files[f"{owner}.pick.witness.json"])["target"]
            self.assertEqual((target["contractName"], target["entrypoint"]), (owner, "pick"))

    def test_rows(self):
        output = self.work / "rows"
        result = self.run_command(CLI, "compile", "tests/compiler-core/Rows.lean", "--output", output)
        self.assertEqual(result.returncode, 0, result.stdout)
        for name in ("rowForms.zkir", "RowContract.update.zkir", "RowContract.update.impact.json"):
            self.assertEqual((output / name).read_bytes(), (HERE / name).read_bytes(), name)
        rows = json.loads((output / "rowForms.zkir").read_text())["instructions"]
        self.assertTrue(any(row["op"] == "less_than" and row["a"].startswith("%") and
                            row["b"].startswith("%") for row in rows))
        for op, tags in [("sha512", ["bytes", "field"]), ("keccak256", ["field"])]:
            self.assertEqual([[atom["value"]["tag"] for atom in row["alignment"]]
                              for row in rows if row["op"] == op], [tags])
        ledger = json.loads((output / "RowContract.update.zkir").read_text())
        self.assertTrue(any(row["op"] == "impact" and row["guard"] == "0x00" for row in ledger["instructions"]))
        plan = json.loads((output / "RowContract.update.impact.json").read_text())
        control = plan["constructor"]["witness"]["control"]
        relation = json.loads(control["binding"])["nativeRelation"]
        self.assertEqual(control["mode"], "native")
        standalone = json.loads((output / "initializeWallet.zkir").read_text())
        for program, count in [(relation, 2), (standalone, 1)]:
            self.assertEqual(sum(row["op"] == "assert" for row in program["instructions"]), count)


if __name__ == "__main__":
    unittest.main(verbosity=2)
