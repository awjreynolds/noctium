import hashlib
import json
import shutil
import subprocess
import unittest

from test_guide_examples import CAPTURE, REFUSED, ROOT, check, linked_repository, shell


CONTRACT = """import Noctium
open scoped Noctium

noctium_circuit registration where
  public id : UInt 8
end

noctium_circuit noArgs where
end

noctium_contract Registry where
  map taken : UInt 8 => UInt 8
  list queue : UInt 8
  counter total
  entry register uses registration where
    assert missing(taken[id]), "duplicate"
    insert taken[id] := 0
  end
  entry lookup uses registration where
    read taken[id] as found
  end
  entry front uses noArgs where
    head queue as first
  end
  entry reduce uses noArgs where
    decrement total by 1
  end
end
"""

TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Registry

def tests : List Test := [
  unit "refusal kinds" do
    let s ← Registry.deploy
    let a ← call s (Registry.register 7)
    let b ← refuse a "duplicate" (Registry.register 7)
    let c ← refuse b "missingKey" (Registry.lookup 8)
    let d ← refuse c "emptyList" Registry.front
    let e ← refuse d "counterUnderflow" Registry.reduce
    discard (call e (Registry.lookup 7))
]
"""


def faults(value):
    if isinstance(value, dict):
        yield dict(value, extra="0")
        for key, child in value.items():
            yield {k: v for k, v in value.items() if k != key}
            for changed in faults(child):
                yield {**value, key: changed}
    elif isinstance(value, list):
        yield value + ["bad"]
        for index, child in enumerate(value):
            yield value[:index] + value[index + 1:]
            for changed in faults(child):
                yield value[:index] + [changed] + value[index + 1:]
    yield not value if isinstance(value, bool) else "bad"


class ReplayPreparation(unittest.TestCase):
    def test_wallet_positions(self):
        for payload, outputs in [(True, True), (False, False), (True, False)]:
            with self.subTest(payload=payload, outputs=outputs), linked_repository("positions-") as work:
                wire = """private def oneWire : Noctium.Helpers.Wire.Codec := {
  payload := .structure "Pair"
  frameBytes := 1
  composites := {structures := [{id := "Pair", fields := [{name := "x", type := .scalar (.uint 255)}]}]}
}
""" if payload else ""
                (work / "Contract.lean").write_text("import Noctium.Frontend\nopen scoped Noctium\n" + wire +
                    "noctium_witness_circuit wall" + (" using oneWire" if payload else "") + " where\n" +
                    ("  public pair : Payload oneWire\n" if payload else "") + """  public x : UInt 8
  public y : UInt 8
  assert y == x, "rule A"
  assert x == 7, "rule B"
end
noctium_contract Probe where
  entry run uses wall where end
end
""")
                if outputs:
                    contract = work / "Contract.lean"
                    pair = "  output result.first : UInt 8 := x\n  output result.second : UInt 8 := y\n"
                    contract.write_text(contract.read_text().replace("end\nnoctium_contract", pair + "end\nnoctium_contract"))
                extra = " 1" if payload else ""
                (work / "Tests.lean").write_text(f"""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Probe
def tests := [unit "wallet positions" do
  let s ← Probe.deploy
  discard (refuse s "rule A" (Probe.run 7 4{extra}))
  discard (refuse s "rule B" (Probe.run 4 4{extra}))
  discard (call (← Probe.deploy) (Probe.run 7 7{extra}))]
""")
                result = shell("noctium test", work)
                output = result.stdout + result.stderr
                self.assertIn("PASS unit wallet positions", output)
                self.assertEqual(result.returncode, 0, output)
                self.assertIn("PASS compiled circuit replay (3 calls)", output)
                self.assertIn("1 accepted, 2 refused by the circuit", output)
                tests = work / "Tests.lean"
                tests.write_text(tests.read_text().replace('refuse s "rule A"', 'refuse s "rule B"'))
                wrong = shell("noctium test", work)
                self.assertTrue(REFUSED(wrong), wrong.stdout)
                self.assertIn("expected refusal: rule B, actual: rule A", wrong.stdout + wrong.stderr)

    def wallet_rules(self, rules, outputs, calls):
        with linked_repository("wallet-rules-") as work:
            pair = "  output result.first : UInt 8 := x\n  output result.second : UInt 8 := y\n" if outputs else ""
            (work / "Contract.lean").write_text(f"""import Noctium.Frontend
open scoped Noctium
noctium_witness_circuit wall where
  public choice : Bool
  public x : UInt 8
  public y : UInt 8
{rules}{pair}end
noctium_contract Probe where
  entry run uses wall where end
end
""")
            steps = [f'discard (refuse s "{rule}" (Probe.run {values}))' if rule else
                     f"discard (call (← Probe.deploy) (Probe.run {values}))" for rule, values in calls]
            (work / "Tests.lean").write_text("""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Probe
def tests := [unit "wallet rules" do
  let s ← Probe.deploy
  """ + "\n  ".join(steps) + "]\n")
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            refused = sum(rule is not None for rule, _ in calls)
            self.assertIn(f"{len(calls) - refused} accepted, {refused} refused by the circuit", output)

    def test_wallet_branches(self):
        branch = """  if choice then
    assert x == 1, "rule yes one"
    assert y < 30, "rule yes two"
  else
    assert x == 3, "rule no"
  end
"""
        inside = [("rule yes one", "true 5 2"), ("rule yes two", "true 1 30"), ("rule no", "false 5 2"),
                  (None, "false 3 7"), (None, "true 1 2")]
        around = [("rule before", "true 100 2"), ("rule after", "true 1 25"), ("rule after", "false 3 25")]
        for outputs in [False, True]:
            with self.subTest(outputs=outputs, around=False):
                self.wallet_rules(branch, outputs, inside)
            with self.subTest(outputs=outputs, around=True):
                rules = '  assert x < 100, "rule before"\n' + branch + '  assert y < 20, "rule after"\n'
                self.wallet_rules(rules, outputs, inside + around)

    def test_duplicate_summary(self):
        with linked_repository("summary-") as work:
            (work / "Contract.lean").write_text(CONTRACT)
            (work / "Tests.lean").write_text(TESTS.split("    let a ←")[0] + """
    for i in [:7] do discard (call s (Registry.register i))
]
""")
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertNotIn("duplicate rule not judged", output)

    def test_wallet_expression_assertion(self):
        with linked_repository("expression-") as work:
            suite = ROOT / "tests/ReplayPrivate"
            (work / "Contract.lean").write_text((suite / "Contract.lean").read_text())
            tests = (suite / "Tests.lean").read_text().replace("update 1 true", "update 2 true")
            (work / "Tests.lean").write_text(tests)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("unexpected refusal: private counter must increase by one", output)
            self.assertNotIn("Check the declared argument types", output)

    def test_private_diagnostics(self):
        marker = "3567190281"
        with linked_repository("witness-") as work:
            suite = ROOT / "tests/ReplayPrivate"
            (work / "Contract.lean").write_text((suite / "Contract.lean").read_text())
            (work / "Tests.lean").write_text((suite / "Tests.lean").read_text() + CAPTURE)
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            row = next(json.loads(line[6:])[0] for line in result.stdout.splitlines() if line.startswith("TRACE "))
            fields = [(role, key) for role in ("inputs", "wallet", "walletAfter") for key in row[role]
                      if role != "inputs" or key not in ("expected", "commitUpdate")]
            self.assertEqual(len(fields), 4)
            for selected in [[item] for item in fields] + [fields]:
                changed = {**row, **{key: row[key].copy() for key in ("inputs", "wallet", "walletAfter")}}
                for role, key in selected:
                    changed[role][key] = marker
                with self.subTest(selected=selected):
                    result = subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out", "--summary"],
                                            input=json.dumps([changed]), capture_output=True, text=True)
                    output = result.stdout + result.stderr
                    self.assertNotIn(marker, output)
                    self.assertTrue(REFUSED(result), output)
                    self.assertIn("call 1 PrivateStateCounter.advance:", output)
                    self.assertRegex(output, r"\[(WitnessResult|WitnessCompletion|WalletJournal)\]")
            for role, code in [("wallet", "WalletRead"), ("walletAfter", "WalletJournal")]:
                result = subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out"],
                                        input=json.dumps([{**row, role: {}}]), capture_output=True, text=True)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(f"[{code}]", result.stdout)

    def test_transcripts(self):
        with linked_repository("transcripts-") as work:
            (work / "Contract.lean").write_text(CONTRACT)
            (work / "Tests.lean").write_text(TESTS + CAPTURE)
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            rows = next(json.loads(line[6:]) for line in result.stdout.splitlines() if line.startswith("TRACE "))
            accepted, refused = rows[0], rows[1]
            wrong = {**accepted, "after": accepted["before"]}
            command = [ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out", "--transcripts"]
            result = subprocess.run(command, input=json.dumps([accepted, refused, wrong]),
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            call, nothing, failed = json.loads(result.stdout)
            self.assertEqual(call["output"], {"value": [], "alignment": []})
            self.assertEqual((call["types"], call["events"]), ([], []))
            self.assertIn("ins", [name for step in call["program"] if isinstance(step, dict) for name in step])
            self.assertIsNone(nothing)
            self.assertEqual(list(failed), ["failed"])
            empty = subprocess.run(command, input="[]", capture_output=True, text=True)
            self.assertTrue(REFUSED(empty), empty.stdout)

    def test_unguarded_cast(self):
        with linked_repository("cast-") as work:
            (work / "Contract.lean").write_text("""import Noctium
open scoped Noctium
noctium_circuit payment where
  public amount : UInt 8
end
noctium_contract Window where
  cell spent : UInt 8
  entry withdraw uses payment where
    read spent as used
    assert add(used, amount) <= 20, "limit"
    write spent := cast(UInt 8, add(used, amount))
  end
end
""")
            (work / "Tests.lean").write_text("""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Window
def tests : List Test := [
  unit "amounts" do
    let s ← call (← Window.deploy) (Window.withdraw 1)
    discard (refuse s "limit" (Window.withdraw 255))
]
""")
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("PASS unit amounts", output)
            self.assertIn("test amounts, step 2: call 2 Window.withdraw: preparation failed: operation", output)
            self.assertIn("[CastRange] Cast to UInt 8 exceeds 255. Guard the write", output)
            self.assertNotIn("PASS compiled circuit replay", output)

    def test_reserved_messages(self):
        for message in ["missingKey", "emptyList", "counterUnderflow"]:
            with self.subTest(message=message):
                status, output = check(CONTRACT.replace('"duplicate"', f'"{message}"'))
                self.assertEqual(status, 1, output)
                self.assertIn("reserved refusal name", output)

        witness = """import Noctium
open scoped Noctium
noctium_witness_circuit hid where
  public a : UInt 8
  assert a == 5, "missingKey"
  output b : UInt 8 := a
end
"""
        self.assertEqual(check(witness.replace("missingKey", "wrong value"))[0], 0)
        status, output = check(witness)
        self.assertEqual(status, 1, output)
        self.assertIn("reserved refusal name", output)

    def test_reasons(self):
        with linked_repository("preparation-") as work:
            (work / "Contract.lean").write_text(CONTRACT)
            evidence = '#eval Noctium.Testing.run tests "out" "runtime/target/debug/noctium-replay" (some "evidence.json")\n'
            (work / "Tests.lean").write_text(TESTS + CAPTURE + evidence)
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS compiled circuit replay (2 calls)", output)
            self.assertIn("4 calls refused before the circuit by ledger rules", output)
            self.assertIn("Registry.register compiled replay: 1 accepted, 0 refused by the circuit, 1 refused before the circuit", output)
            self.assertIn("Registry.front: no accepted call, circuit not checked", output)
            summary = json.loads((work / "evidence.json").read_text())
            self.assertEqual((summary["calls"], summary["refusedBeforeCircuit"]), (2, 4))
            self.assertEqual(summary["compiled"]["Registry.register"],
                             {"accepted": 1, "refused": 0, "refusedBeforeCircuit": 1})
            rows = next(json.loads(line[6:]) for line in result.stdout.splitlines() if line.startswith("TRACE "))

            def replay(row):
                return subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out"],
                                      input=json.dumps([row]), capture_output=True, text=True)

            kinds = ["duplicateKey", "missingKey", "emptyList", "counterUnderflow"]
            self.assertEqual([r["preparationRefusal"] for r in rows[1:-1]], kinds)
            for row in rows[1:-1]:
                for kind in kinds:
                    if kind != row["preparationRefusal"]:
                        with self.subTest(operation=row["operation"], kind=kind):
                            result = replay(dict(row, preparationRefusal=kind))
                            self.assertTrue(REFUSED(result), result.stdout)
                            self.assertIn("source mismatch", result.stdout)
                for delta in [dict(number=2), dict(field="other")]:
                    altered = dict(row, refusalSite={**row["refusalSite"], **delta})
                    self.assertTrue(REFUSED(replay(altered)), altered)
                for changed in faults(row):
                    with self.subTest(changed=changed):
                        self.assertTrue(REFUSED(replay(changed)), changed)
                for patch in [dict(refused=False), dict(outputs={"x": "1"}), dict(changes=[]),
                              dict(walletAfter={"x": "1"}), dict(after=rows[0]["before"])]:
                    self.assertTrue(REFUSED(replay({**row, **patch})), patch)
            result = replay(dict(rows[1], refused=False, preparationRefusal=None))
            self.assertTrue(REFUSED(result))
            self.assertRegex(result.stdout, r"call 1 Registry.register: preparation failed: operation \d+ popeq: map key already present")
            self.assertTrue(REFUSED(replay(dict(rows[-1], preparationRefusal="missingKey"))))

    def test_shadowed_duplicate(self):
        with linked_repository("shadowed-") as work:
            first = '    assert missing(taken[id]), "duplicate"'
            contract = CONTRACT.replace(first, first + '\n    assert missing(taken[id]), "again"')
            (work / "Contract.lean").write_text(contract)
            (work / "Tests.lean").write_text(REGISTER)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertEqual(output.count("Registry.register: duplicate rule not judged for taken (check 2)"), 1, output)
            self.assertNotIn("not judged for taken (check 1)", output)

    def test_raw_duplicate(self):
        with linked_repository("raw-") as work:
            (work / "Contract.lean").write_text(CONTRACT)
            (work / "Tests.lean").write_text(TESTS.split("    let a ←")[0] + """
    for _ in [:2] do
      discard ((Registry.register 7).request.check context s.ledger fun result => result.map fun _ => ())
]
""")
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertEqual(output.count("register: duplicate rule not judged for taken (check 1)"), 1, output)

    def test_prior_assertion_does_not_match_missing_key(self):
        contract = CONTRACT.replace("  public id : UInt 8", "  private id : UInt 8").replace(
            "taken[id]", "taken[disclose(id)]").replace(
            "    read taken", '    assert id < 100, "out of range"\n    read taken')
        tests = TESTS.split("def tests")[0] + """def tests : List Test := [
  unit "prior assertion" do
    discard (refuse (← Registry.deploy) "out of range" (Registry.lookup 219))
]
"""
        with linked_repository("earlier-") as work:
            (work / "Contract.lean").write_text(contract)
            (work / "Tests.lean").write_text(tests)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("PASS unit prior assertion", output)
            self.assertRegex(output, r"test prior assertion, step 1: call 1 Registry.lookup: preparation failed: operation \d+ popeq: missing map path key \(source mismatch\)")
            self.assertIn("The source stopped at an earlier assertion. Guard the read with `when known`", output)
            self.assertNotIn("219", output)
            self.assertNotIn("PASS compiled circuit replay", output)

            setup = tests.split("def tests")[0] + """def tests : List Test := [
  sequences "setup" (do refuse (← Registry.deploy) "out of range" (Registry.lookup 219)) {
    seed := 1
    runs := 1
    depth := 1
    calls := [fun _ => Registry.register 7]
    invariants := [("always", fun _ => true)]
  }
]
"""
            (work / "Tests.lean").write_text(setup)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("PASS sequences setup", output)
            self.assertRegex(output, r"step 1: call 1 Registry.lookup: .*missing map path key \(source mismatch\)")

            evidence = '#eval Noctium.Testing.run tests "out" "runtime/target/debug/noctium-replay" (some "evidence.json")\n'
            (work / "Tests.lean").write_text(tests.replace("219))\n", "219)),\n  unit \"after\" do\n    discard (call (← Registry.deploy) (Registry.register 7))\n") + evidence)
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout + result.stderr)
            summary = json.loads((work / "evidence.json").read_text())
            self.assertEqual((summary["replay"], summary["calls"]), ("fail", 0))


TWO = """import Noctium
open scoped Noctium
noctium_circuit registration where
  public id : UInt 8
end
noctium_contract Registry where
  map taken : UInt 8 => UInt 8
  map banned : UInt 8 => UInt 8
  map price : UInt 8 => UInt 8
  map stock : UInt 8 => UInt 8
  entry add uses registration where
    insert taken[id] := 1
    insert price[id] := 1
  end
  entry ban uses registration where
    insert banned[id] := 1
  end
  entry register uses registration where
    assert missing(banned[id]), "banned"
    assert missing(taken[id]), "already registered"
    insert taken[id] := 0
  end
  entry quote uses registration where
    read price[id] as a
    read stock[id] as b
  end
end
"""

TWO_TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Registry

def tests : List Test := [
  unit "two" do
    let s ← call (← Registry.deploy) (Registry.add 7)
    let s ← refuse s "already registered" (Registry.register 7)
    let s ← refuse s "missingKey" (Registry.quote 7)
    let s ← call s (Registry.ban 7)
    discard (refuse s "banned" (Registry.register 7)),
  unit "accepted" do
    discard (call (← Registry.deploy) (Registry.register 9))
]

"""


SEATS = CONTRACT.replace("  entry register uses registration where", """  entry start uses noArgs where
    increment seats by 1
  end
  entry register uses registration where""").replace("  list queue", "  counter seats\n  list queue").replace("    insert taken[id] := 0", "    insert taken[id] := 0\n    decrement seats by 1")

CLOSED = CONTRACT.replace("  entry register uses registration where", """  entry close uses noArgs where
    write closed := true
  end
  entry register uses registration where""").replace("  list queue", "  cell closed : Bool\n  list queue").replace(
    "    insert taken", '    read closed as shut\n    assert shut == false, "closed"\n    insert taken')

PAIR = CONTRACT.split("  list queue")[0].replace("  public id : UInt 8", "  public id : UInt 8\n  public other : UInt 8") + """  entry both uses registration where
    assert missing(taken[id]), "claimed"
    assert missing(taken[other]), "claimed"
    insert taken[id] := 0
    insert taken[other] := 0
  end
end
"""

REGISTER = TESTS.split("    let b ←")[0] + '    discard (refuse a "duplicate" (Registry.register 7))\n]\n'
PAIR_TESTS = TESTS.split("    let a ←")[0] + """    let a ← call s (Registry.both 10 20)
    let b ← refuse a "claimed" (Registry.both 10 20)
    discard (call b (Registry.both 100 200))
]
"""


class Artifacts(unittest.TestCase):
    def corrupt(self, work, entry, redirect):
        out = work / "out"
        copy = work / (entry + ("-fixed" if redirect == "fixed" else ""))
        shutil.copytree(out, copy)
        manifest = copy / "noctium.json"
        text = manifest.read_text()
        operation = next(row for row in json.loads(text)["contracts"][0]["entrypoints"] if row["name"] == entry)
        plan = copy / operation["nativePlanFile"]
        circuit = copy / operation["nativeCircuitFile"]
        native = json.loads(plan.read_text())
        ir = json.loads(circuit.read_text())
        steps = ir["instructions"]
        if redirect == "key":
            ops = native["operations"]
            member = next(i for i, x in enumerate(ops) if x["op"] == "member")
            ops[member - 1]["expression"]["value"]["name"] = "other"
            index = next(i for i, x in enumerate(steps) if x["op"] == "impact" and x["inputs"] == ["0x18"])
            self.assertEqual(steps[index - 1]["inputs"][-1], "%input_id")
            steps[index - 1]["inputs"][-1] = "%input_other"
        elif isinstance(redirect, tuple):
            slots = [field["name"] for field in native["state"]]
            source, target = map(slots.index, redirect)
            for step in native["operations"]:
                if step["op"] == "index" and step["slot"] == source:
                    step["slot"] = target
            for step in steps:
                if step["op"] == "impact" and step["inputs"][:3] == ["0x50", "0x01", "0x01"] and int(step["inputs"][3], 16) == source:
                    step["inputs"][3] = f"0x{target:02x}"
        else:
            wire = next(x["output"] for x in steps if x["op"] == "public_input" and "absence" in x["output"])
            member = next(i for i, x in enumerate(steps) if x["op"] == "impact" and x["inputs"] == ["0x18"])
            self.assertEqual(steps[member + 1]["inputs"][0], "0x0c")
            if redirect != "fixed":
                steps[member + 1]["inputs"][-1] = wire
            tests = {x["output"] for x in steps if x["op"] == "test_eq" and wire in (x["a"], x["b"])}
            ir["instructions"] = [x for x in steps if x["op"] != "assert" or x["cond"] not in tests]
            self.assertLess(len(ir["instructions"]), len(steps))
        for path, data in [(circuit, ir)] + ([(plan, native)] if redirect and redirect != "fixed" else []):
            old = hashlib.sha256(path.read_bytes()).hexdigest()
            self.assertIn(old, text)
            path.write_text(json.dumps(data, separators=(",", ":")))
            text = text.replace(old, hashlib.sha256(path.read_bytes()).hexdigest())
        manifest.write_text(text)
        return copy

    def test_artifacts(self):
        for case, contract, tests, edits in [
            ("contract", CONTRACT, TESTS, [("register", None), ("register", "fixed")]),
            ("seats", SEATS, REGISTER.replace("← Registry.deploy", "← call (← Registry.deploy) Registry.start"), [("register", None)]),
            ("closed", CLOSED, REGISTER.replace("    discard", "    let a ← call a Registry.close\n    discard"), [("register", None)]),
            ("pair", PAIR, PAIR_TESTS, [("both", "key")]),
            ("two", TWO, TWO_TESTS, [("register", ("banned", "taken")), ("quote", ("price", "stock"))]),
        ]:
            with linked_repository("faults-") as work:
                (work / "Contract.lean").write_text(contract)
                (work / "Tests.lean").write_text(tests + CAPTURE.replace("rows.map (·.json)", '← withChanges rows "runtime/target/debug/noctium-replay"'))
                result = shell("noctium compile Contract.lean --output out && noctium test", work)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                rows = [row for line in result.stdout.splitlines() if line.startswith("TRACE ") for row in json.loads(line[6:])]
                for entry, redirect in edits:
                    with self.subTest(case=case, entry=entry, redirect=redirect):
                        selected = [row for row in rows if row["operation"] == entry]
                        if contract in (SEATS, CLOSED, PAIR):
                            for row in selected:
                                if row["refused"]:
                                    continue
                                probes = [change for change in row["changes"] if change.get("duplicate")]
                                expected = [{**row["before"], "taken": [[key, "0"], *row["before"]["taken"]]}
                                            for key in row["inputs"].values()]
                                self.assertCountEqual([change["before"] for change in probes], expected)
                                for change in probes:
                                    self.assertEqual(change["inputs"], row["inputs"])
                                    self.assertTrue(change["refused"])

                        def run(folder):
                            return subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", folder],
                                                  input=json.dumps(selected), capture_output=True, text=True)
                        honest = run(work / "out")
                        self.assertEqual(honest.returncode, 0, honest.stdout)
                        bad = run(self.corrupt(work, entry, redirect))
                        if redirect == "fixed":
                            self.assertTrue(REFUSED(bad), bad.stdout)
                            self.assertIn("FAIL changed _noctium_absence_", bad.stdout)
                            self.assertIn("duplicate rule not judged", bad.stdout)
                            continue
                        self.assertTrue(REFUSED(bad), bad.stdout)
                        self.assertIn("source mismatch" if isinstance(redirect, tuple) else "FAIL changed starting taken", bad.stdout)


class RefusedStarts(unittest.TestCase):
    def test_limit_before_closed(self):
        source = """import Noctium
open scoped Noctium
noctium_circuit gate where
  public ok : Bool
end
noctium_contract Gate where
  counter total
  constructor(n : UInt 16) where
    increment total by n
  end
  entry reduce uses gate where
    decrement total by 1
  end
  entry enter uses gate where
    counterLessThan total against 10 as free
    assert free, "full"
    assert ok, "closed"
    increment total by 1
  end
end
"""
        tests = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Gate
def tests := [unit "full even when closed" do
  discard (call (← Gate.deploy 0) (Gate.enter true))
  discard (refuse (← Gate.deploy 10) "full" (Gate.enter false))
  discard (refuse (← Gate.deploy 0) "closed" (Gate.enter false))
  discard (call (← Gate.deploy 1) (Gate.reduce true))
  discard (refuse (← Gate.deploy 0) "counterUnderflow" (Gate.reduce true))]
"""
        with linked_repository("gate-") as work:
            contract = work / "Contract.lean"
            contract.write_text(source)
            (work / "Tests.lean").write_text(tests + CAPTURE.replace("rows.map (·.json)", '← withChanges rows "runtime/target/debug/noctium-replay"'))
            result = shell("noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            trace = next(line[6:] for line in result.stdout.splitlines() if line.startswith("TRACE "))
            accepted = next(row for row in json.loads(trace) if row.get("operation"))
            probes = [change for change in accepted["changes"] if change.get("refusalStart")]
            self.assertEqual([change["refused"] for change in probes], [True, False])
            self.assertTrue(all(change["inputs"] == accepted["inputs"] for change in probes))
            for index, fault in enumerate([source.replace('    assert free, "full"', ''), source.replace("against 10", "against 11")]):
                contract.write_text(fault)
                changed = shell(f"noctium compile Contract.lean --output changed{index}", work)
                self.assertEqual(changed.returncode, 0, changed.stdout + changed.stderr)
                bad = subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / f"changed{index}"],
                                     input=trace, text=True, capture_output=True)
                self.assertTrue(REFUSED(bad), bad.stdout)
                self.assertIn("FAIL changed starting total: accepted, but the source refuses it", bad.stdout)
                self.assertIn("refused starting state not judged", bad.stdout)



class DocumentedRules(unittest.TestCase):
    def test_a_doc_comment_keeps_the_place_of_its_rule(self):
        source = """import Noctium
open scoped Noctium

/-- The limits of one amount. -/
noctium_circuit bounded where
  /-- The amount. -/
  public n : UInt 32
  let m : UInt 32 := n
  /-- At most ten. -/
  assert n <= 10, "too much"
  /-- Not four. -/
  assert boolNot(n == 4), "not four"
end

noctium_contract Doc where
  cell total : UInt 32
  constructor(start : UInt 32) where
    /-- A start above zero. -/
    assert start > 0, "no start"
    initialize total := start
  end
  entry store uses bounded where
    /-- Not seven. -/
    assert boolNot(n == 7), "not seven"
    write total := n
  end
end
"""
        tests = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Doc
def tests := [unit "named" do
  let s ← Doc.deploy 1
  let s ← refuse s "too much" (Doc.store 11)
  let s ← refuse s "not four" (Doc.store 4)
  let s ← refuse s "not seven" (Doc.store 7)
  discard (call s (Doc.store 3))]
"""
        with linked_repository("documented-") as work:
            (work / "Contract.lean").write_text(source)
            (work / "Tests.lean").write_text(tests)
            result = shell("noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            (work / "Tests.lean").write_text(tests.replace("deploy 1", "deploy 0"))
            result = shell("noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout)
            line = source.splitlines().index('    assert start > 0, "no start"') + 1
            self.assertRegex(result.stdout + result.stderr,
                             rf"Deployment refused: no start at \S*Contract\.lean:{line}:5")


if __name__ == "__main__":
    unittest.main()
