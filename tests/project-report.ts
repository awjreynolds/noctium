import assert from "node:assert/strict"
import { execFileSync, spawnSync } from "node:child_process"
import { cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs"
import { delimiter, join, resolve } from "node:path"
import { createHash } from "node:crypto"
import { refused } from "./refused.mjs"

import { namedRefusal, ruleList, findings, describeRules, difference, keptText, packListing, pairRefusals, refusedTogether, replayCounts, main, savedCheck, savedReport, stagePack, suiteCommand, validSample } from "../scripts/project-report.ts"

const cli = resolve(".lake/build/bin/noctium")
const scratch = resolve("build/experiments")
mkdirSync(scratch, { recursive: true })
const work = mkdtempSync(join(scratch, "verification report "))
const path = (file: string) => join(work, file)
const read = (file: string) => JSON.parse(readFileSync(path(file), "utf8"))
const save = (file: string, data: unknown) => writeFileSync(path(file), JSON.stringify(data))
const project = path("Price")
const file = (name: string) => join(project, name)

function invoke(args: string[], reason?: string) {
  const result = spawnSync(cli, args, { encoding: "utf8" })
  const log = result.stdout + result.stderr
  assert.doesNotMatch(log, /secure|verified|audited/i)
  if (reason) {
    refused(result, args.join(" "))
    assert.ok(log.includes(reason), reason + " expected in " + log)
  } else assert.equal(result.status, 0, log)
  return log
}

const output = (name: string, reason?: string) => invoke(["report", project, "--output", path(name)], reason)
const check = (name: string, reason?: string) => invoke(["report", project, "--check", path(name)], reason)

function refuseSaved(name: string, report: object, label: string) {
  const reason = "mismatch: " + label
  assert.throws(() => savedCheck(project, path(name)).compare(report), (error: Error) => error.message === reason, reason)
}

function change(data: object, fields: (string | number)[], remove = false, command = true) {
  const changed = structuredClone(data)
  const parent = fields.slice(0, -1).reduce<object>((obj, key) => Reflect.get(obj, key), changed)
  const last = fields.at(-1)!
  if (remove) Reflect.deleteProperty(parent, last)
  else Reflect.set(parent, last, "changed")
  const label = "report" + fields.map(key => typeof key === "number" ? "[" + key + "]" : "." + key).join("")
  save("changed.json", changed)
  refuseSaved("changed.json", data, label)
  if (command) check("changed.json", "mismatch: " + label)
  console.log((command ? "PASS noctium report --check and the comparison of the saved file refused " : "PASS comparison of the saved file refused ") + label)
}

function duplicateRules() {
  mkdirSync(project)
  cpSync("examples/SharedPrice/Brief.json", file("Brief.json"))
  writeFileSync(file("Contract.lean"), `import Noctium
open scoped Noctium
noctium_circuit pair where
  public first : UInt 8
  public second : UInt 8
end
noctium_contract Registry where
  map taken : UInt 8 => UInt 8
  entry register uses pair where
    assert missing(taken[first]), "first"
    assert missing(taken[second]), "second"
    assert missing(taken[first]), "again"
    insert taken[first] := 0
  end
end
`)
  writeFileSync(file("Tests.lean"), `import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Registry
def tests := [unit "duplicates" do
  let s ← Registry.deploy
  for i in [:4] do discard (call s (Registry.register i i))
  discard (call s (Registry.register 4 5))]
`)
  const notices = (log: string) => log.split("\n").filter(line => line.includes("duplicate rule not judged"))
  const expected = notices(invoke(["test", project]))
  assert.equal(expected.length, 2)
  assert.match(expected[0], /^Registry\.register: duplicate rule not judged for taken \(check 2\)/)
  assert.match(expected[1], /^Registry\.register: duplicate rule not judged for taken \(check 3\)/)
  assert.deepEqual(notices(output("report.json")), expected)
  const report = read("report.json")
  assert.deepEqual(report.suite.unjudgedDuplicateRules, expected)
  assert.match(expected[0], /outside the four sampled calls/)
  assert.doesNotMatch(expected[1], /outside the four sampled calls/)
  const fields = ["suite", "unjudgedDuplicateRules"]
  change(report, fields, true)
  change(report, fields, false, false)
  for (const i of expected.keys()) change(report, [...fields, i], false, false)
  const removals = expected.map((_, i) => expected.filter((_, j) => i !== j))
  for (const lines of [...removals, [...expected, "extra"], [...expected].reverse()]) {
    const altered = structuredClone(report)
    altered.suite.unjudgedDuplicateRules = lines
    save("altered.json", altered)
    assert.throws(() => savedCheck(project, path("altered.json")).compare(report), /^Error: mismatch: report\.suite\.unjudgedDuplicateRules/)
  }
  console.log("PASS test and report agree on unsampled and shadowed duplicate rules")
}

function oneComparison() {
  mkdirSync(project)
  const report = { suite: { calls: 1, replay: "pass" }, operations: {} }
  save("same.json", report)
  savedCheck(project, path("same.json")).compare(report)
  const program = readFileSync("scripts/project-report.ts", "utf8")
  assert.equal(program.split("savedCheck(").length, 3)
  assert.equal(program.split("savedReport(").length, 3)
  const command = main.toString()
  assert.match(command, /const checked = action === "--check" \? savedCheck\(project, file\) : undefined/)
  assert.match(command, /\} else \{\s+checked\.compare\(report\)/)
  assert.doesNotMatch(command, /difference\(|savedReport\(/)
  writeFileSync(path("same.json"), JSON.stringify(report).replace('"calls":1', '"calls":1.0'))
  assert.throws(() => savedCheck(project, path("same.json")), /expected an exact integer/)
  console.log("PASS noctium report --check has one comparison, the one that these tests call with a saved file")
}

function statements() {
  mkdirSync(project)
  for (const name of ["Brief.json", "Contract.lean"]) cpSync("examples/SharedPrice/" + name, file(name))
  const name = "Proof.SharedPrice.reprice.capped"
  const results = [10, 11].map(bound => {
    writeFileSync(file("Proof.lean"), `import Contract
local notation "tenVotes" => (${bound} : Nat)
theorem SharedPrice.reprice.capped {weight : Nat} (h : weight ≤ 10) : weight ≤ tenVotes := by omega
axiom promised : True
theorem assumed : True := promised
`)
    const outputFile = "bound" + bound + ".json"
    return { bound, log: output(outputFile), data: read(outputFile) }
  })
  for (const { bound, log, data } of results) {
    const row = data.theoremStatements[name]
    assert.equal(row.module, "Proof")
    assert.equal(row.registration, "not registered")
    assert.ok(log.includes(name + " (module Proof): not registered\n  " + row.statement.replaceAll("\n", "\n  ")))
    assert.match(row.statement, /∀ \{weight : Nat\}.*@LE\.le\.\{0\} Nat instLENat/s)
    assert.match(row.statement, /\n/)
    assert.doesNotMatch(row.statement, /tenVotes|⋯/)
    assert.ok(row.statement.endsWith("(instOfNatNat (nat_lit " + bound + ")))"), row.statement)
    assert.deepEqual(data.theoremAxioms["Proof.assumed"], ["promised"])
    assert.ok(log.includes("Proof.assumed depends on promised"))
    assert.ok(log.includes("additional axioms: promised"))
    assert.match(data.assumptions, /implicit arguments.*notation/)
  }
  assert.notEqual(results[0].data.theoremStatements[name].statement, results[1].data.theoremStatements[name].statement)
  change(results[0].data, ["theoremStatements", name, "statement"], false, false)
  console.log("PASS compiled statements expose the changed bound, implicit arguments and additional axioms")
}

function local() {
  invoke(["new", project])
  assert.deepEqual(Object.keys(read("Price/Brief.json")).sort(),
    ["purpose", "actors", "assets", "privilegedRoles", "circuitReplacement", "privacy",
      "knownRisks", "outOfScope", "securityContact"].sort())
  output("empty.json", "unfilled Brief.json")
  writeFileSync(file("Brief.json"), '{"purpose":"A","\\u0070urpose":"B"}')
  output("duplicate.json", "duplicate field purpose")
  rmSync(file("Brief.json"))
  output("missing.json", "Brief.json")
  const brief = JSON.parse(readFileSync("examples/SharedPrice/Brief.json", "utf8"))
  save("Price/Brief.json", { ...brief, securityContact: "  " })
  output("contact.json", "unfilled Brief.json field securityContact")
  save("Price/Brief.json", { ...brief, wallet: "planted-private-value" })
  console.log("PASS missing, blank and incomplete brief")
  rmSync(file("Tests.lean"))
  mkdirSync(file("Nested"))
  writeFileSync(file("Nested/Leaf.lean"), "def leaf := 1\n")
  writeFileSync(file("Nested/Rules.lean"), "import Nested.Leaf\ndef rule := leaf\n")
  const source = "import Nested.Rules\n" + readFileSync("examples/DoubleBooking/Contract.lean", "utf8")
    .replace("private ticket", "private alternate : Native\n  private ticket")
    .replace("  cell bob", "  cell published : Native\n  cell bob")
    .replace("    initialize bob", "    initialize published := 0\n    initialize bob")
    .replace("    write alice := true", "    write alice := true\n    write published := reveal")
    .replace("  assert ticket ==", "  output reveal : Native := add(disclose(ticket), 1)\n  assert ticket ==")
  writeFileSync(file("Contract.lean"), source)
  writeFileSync(file("Proofs.lean"), `import Contract
import Noctium.Verification
open Noctium Noctium.Verification
axiom premise : True
theorem claim : True := premise
def policy : AuditPolicy := {
  subject := {
    contract := DoubleBooking
    entrypoint := ⟨0, by decide⟩
    specification := {
      initial := fun _ => True
      invariant := fun _ => True
      precondition := fun _ inputs _ => inputs = []
      enabled := fun _ _ _ => True
      postcondition := fun _ _ _ _ _ => True
    }
  }
  privacy := {scope := .allOutcomes}
  functionalGuarantee := "Fixture only"
  privacyGuarantee := "Equal invocations produce equal outcomes"
}
theorem registered : PrivacyObligation policy := by
  intro l r hl hr he _ _
  have a : l.inputs = [] := hl.2
  have b : r.inputs = [] := hr.2
  have c := he.1
  have d := he.2.1
  unfold Subject.execute
  rw [a, b, c, d]
`)
  writeFileSync(file("Register.lean"), "import Proofs\n#noctium_register_privacy registered for policy\n")
  writeFileSync(file("Separate.lean"), "theorem registered : True := trivial\n")
  const log = output("first.json")
  assert.match(log, /^Verification report.*Recomputed.*not an audit/)
  assert.match(log, /suite: missing/)
  assert.match(log, /Proofs.claim depends on premise/)
  const data = read("first.json")
  assert.doesNotMatch(log + JSON.stringify(data), /planted-private-value/)
  assert.match(readFileSync(path("first.json"), "utf8").split("\n")[0], /Recomputed.*not an audit/)
  assert.match(data.warning, /^The project's own Lean files and imported packages run during compilation/)
  assert.deepEqual(data.contractBrief, brief)
  assert.deepEqual(data.theoremAxioms["Proofs.claim"], ["premise"])
  for (const pkg of ["lean", "noctium"]) {
    assert.match(data.packages[pkg].revision, /^[0-9a-f]{40}$/)
    assert.match(data.packages[pkg].sourcesSha256, /^[0-9a-f]{64}$/)
  }
  for (const file of ["Noctium/IR.lean", "scripts/ProjectAxioms.lean", "scripts/ProjectImports.lean", "scripts/project-report.ts"])
    assert.equal(data.packages.noctium.files[file], createHash("sha256").update(readFileSync(file)).digest("hex"), file)
  assert.ok(data.source["Nested/Rules.lean"] && data.source["Nested/Leaf.lean"])
  const alice = "DoubleBooking.bookAlice", bob = "DoubleBooking.bookBob"
  assert.deepEqual(Object.keys(data.operations), [alice, bob])
  assert.deepEqual(data.changedValues, { checked: {}, notChecked: [alice, bob] })
  const registration = "registered for " + alice + " (privacy)"
  assert.equal(data.theoremStatements["Proofs.registered"].registration, registration)
  assert.ok(log.includes("Proofs.registered (module Proofs): " + registration))
  assert.equal(data.theoremStatements["Separate.registered"].registration, "not registered")
  assert.ok(log.includes("Separate.registered (module Separate): not registered"))
  const first = data.operations[alice]
  assert.deepEqual(first.publicInputs, ["confirm"])
  assert.deepEqual(first.privateInputs, ["alternate", "ticket"])
  assert.equal(first.theoremRegistered, true)
  assert.deepEqual(first.sourceRules, [])
  assert.ok(log.includes(alice + " source rule proved: none registered"))
  assert.ok(log.includes("not an audit or approval. Source proofs cover neither emitted circuits nor ledger execution."))
  assert.equal(data.operations[bob].theoremRegistered, false)
  assert.deepEqual(first.publicValues.ledger.map((x: { effect: string }) => x.effect), ["readCell", "writeCell", "writeCell"])
  assert.deepEqual(data.operations[bob].publicValues.outputs, [])
  assert.deepEqual(first.committedArguments, [])
  assert.deepEqual(first.committedReturns, [])
  assert.equal(first.publicValues.successRequires.length, 3)
  assert.equal(first.publicValues.outputs[0].expression.left.disclose.name, "ticket")
  assert.doesNotMatch(JSON.stringify(first), /"73"/)
  assert.match(data[missed].join(" "), /invalid ticket/)
  console.log("PASS two operations, private names, release, ledger, registration, transitive sources and packages")
  check("first.json")
  change(data, ["operations", bob], true)
  change(data, ["packages", "lean"], true, false)
  writeFileSync(file("Nested/Leaf.lean"), "def leaf := 2\n")
  check("first.json", "report.source.Nested/Leaf.lean")
  writeFileSync(file("Contract.lean"), source.replace("disclose(ticket)", "disclose(alternate)"))
  output("second.json")
  assert.match(JSON.stringify(read("second.json").operations[alice].publicValues.outputs), /alternate/)
  console.log("PASS changed nested import rejected and changed disclosure reported")
  writeFileSync(path("Outside.lean"), "def outside := 1\n")
  execFileSync("lean", ["--root=" + work, "-o", path("Outside.olean"), path("Outside.lean")])
  writeFileSync(file("Nested/Leaf.lean"), "import Outside\ndef leaf := outside\n")
  const prior = process.env.LEAN_PATH
  process.env.LEAN_PATH = prior ? work + delimiter + prior : work
  try {
    check("first.json", "unlisted package for Outside")
  } finally {
    if (prior === undefined) delete process.env.LEAN_PATH
    else process.env.LEAN_PATH = prior
  }
  console.log("PASS rejected imported module outside Lake packages")
}

function selectedReplay() {
  cpSync("examples/DoubleBooking", project, { recursive: true })
  const source = readFileSync(file("Tests.lean"), "utf8")
  writeFileSync(file("Tests.lean"), source.slice(0, source.indexOf('  property "each')) +
    source.slice(source.indexOf('  sequences "bookings"')).replace("depth := 8", "depth := 1"))
  const log = output("selected.json")
  const data = read("selected.json")
  assert.ok(!Object.hasOwn(data.suite, "unjudgedDuplicateRules"))
  assert.doesNotMatch(log, /duplicate rule not judged/)
  assert.equal(data.suite.tests[0].sequence.accepted, 5)
  assert.equal(data.suite.calls, 1)
  assert.deepEqual(data.operations["DoubleBooking.bookAlice"].compiled, { accepted: 0, refused: 0, refusedBeforeCircuit: 0 })
  assert.deepEqual(data.operations["DoubleBooking.bookBob"].compiled, { accepted: 0, refused: 1, refusedBeforeCircuit: 0 })
  assert.ok(log.includes("DoubleBooking.bookAlice compiled replay: 0 accepted, 0 refused"))
  assert.match(log, /DoubleBooking.bookAlice has no accepted call among the calls selected/)
  assert.equal(data["Operations without an accepted test call"].length, 2)
  assert.match(log, /DoubleBooking.bookBob has no accepted call among the calls selected/)
  assert.ok(log.includes("DoubleBooking.bookBob compiled replay: 0 accepted, 1 refused"))
  assert.deepEqual(data.changedValues, { checked: {}, notChecked: ["DoubleBooking.bookAlice", "DoubleBooking.bookBob"] })
  for (const name of data.changedValues.notChecked) assert.ok(log.includes(name + " changed values: NOT CHECKED"))
  assert.match(log, /DoubleBooking.bookAlice .*Contract.lean:25:5.*cancelled/)
  assert.match(log, /DoubleBooking.bookBob .*Contract.lean:9:3.*invalid ticket/)
  assert.doesNotMatch(log, /DoubleBooking.bookBob .*cancelled/)
  check("selected.json")
  console.log("PASS five source acceptances, one compiled refusal and one untouched operation")
  writeFileSync(file("Tests.lean"), source.slice(0, source.indexOf('  unit "invalid ticket'))
    .replace("[alice, bob]", "[alice]") + "]\n")
  const mixed = output("mixed.json")
  assert.match(mixed, /DoubleBooking.bookAlice .*invalid ticket/)
  const changed = read("mixed.json").changedValues
  assert.deepEqual(Object.keys(changed.checked), ["DoubleBooking.bookAlice"])
  assert.equal(changed.checked["DoubleBooking.bookAlice"].calls, 1)
  assert.deepEqual(changed.notChecked, ["DoubleBooking.bookBob"])
  assert.ok(mixed.includes("DoubleBooking.bookBob changed values: NOT CHECKED"))
  console.log("PASS changed values for Alice only, Bob not checked")
}

const op = "SharedPrice.reprice"

function priceReport() {
  writeFileSync(file("Proofs.lean"), "import Contract\naxiom premise : True\ntheorem claim : True := premise\n")
  writeFileSync(file("Rules.lean"), "import Contract\ntheorem reflexivePrice : 5 = 5 := rfl\n")
  save("Price/mutations.json", ["remove stale guard"])
  mkdirSync(file("keys"))
  writeFileSync(file("keys/" + op + ".verifier"), "digest input only")
  writeFileSync(file("localnet.txt"), "Deploy finalized height=5 transactionId=" + "1".repeat(64) +
    "\nCall finalized height=8 transactionId=" + "2".repeat(64) +
    "\nCall finalized height=11 transactionId=" + "3".repeat(64) + "\n")
  output("report.json")
  return read("report.json")
}

function native() {
  cpSync("examples/SharedPrice", project, { recursive: true })
  const absent = output("absent.json")
  for (const key of ["localnetReceipt", "verifierKey"]) assert.ok(absent.includes(key + ": missing"))
  const data = priceReport()
  assert.equal(data.replayRunnerSha256, createHash("sha256").update(readFileSync("runtime/target/debug/noctium-replay")).digest("hex"))
  assert.deepEqual(data.operations[op].compiled, { accepted: 19, refused: 2, refusedBeforeCircuit: 0 })
  assert.deepEqual(data.changedValues.notChecked, [])
  assert.deepEqual(Object.keys(data.changedValues.checked), [op])
  const sample = data.changedValues.checked[op]
  assert.equal(sample.calls, 4)
  assert.ok(sample.tried > sample.refused && sample.refused > 0)
  assert.ok(absent.includes(op + " changed values: " + sample.tried + " different changes to 4 accepted calls, " + sample.refused + " refused"))
  assert.ok(Object.keys(sample.notRefused).length)
  for (const [reason, values] of Object.entries(sample.notRefused))
    assert.ok(absent.includes(op + " changed values not refused, " + reason + ": " + keptText(values)))
  assert.equal(data.suite.calls, 21)
  assert.equal(data.suite.replay, "pass")
  assert.deepEqual(data.suite.tests.map((t: { result: string }) => t.result), ["pass", "pass", "pass"])
  assert.deepEqual(data.theoremAxioms["Proofs.claim"], ["premise"])
  assert.deepEqual(data.theoremAxioms["Rules.reflexivePrice"], [])
  assert.equal(data.operations[op].verifierKeySha256, createHash("sha256").update("digest input only").digest("hex"))
  assert.equal(data.localnetReceipt.Call.height, 8)
  assert.deepEqual(data.localnetReceipt.additionalCalls, [{ height: 11, transactionId: "3".repeat(64) }])
  assert.ok(!("mutations" in data))
  assert.doesNotMatch(JSON.stringify(data), /remove stale guard/)
  writeFileSync(file("Hole.lean"), "theorem unfinished : True := by sorry\n")
  assert.match(output("hole.json", "incomplete theorem"), /Hole.unfinished depends on sorryAx/)
  assert.ok(!existsSync(path("hole.json")))
  assert.doesNotMatch(check("report.json", "incomplete theorem"), /matches local evidence/)
  writeFileSync(file("Hole.lean"), "import Contract\ntheorem unfinished : 1 = 2 := rfl\n")
  assert.match(output("broken.json", "lean failed with exit 1"), /Hole.lean:2:\d+: error: .*\n/)
  assert.ok(!existsSync(path("broken.json")))
  rmSync(file("Hole.lean"))
  console.log("PASS named premise, refused sorryAx and checked replay runner digest")
  save("injected.json", { ...data, mutations: ["remove stale guard"] })
  check("injected.json", "mismatch: report.mutations")
  console.log("PASS omitted declarations and refused injected mutation list")
  assert.equal(data.target.ledger, "10.1.0.0-rc.2")
  assert.equal(data.target.zkir, "4.0.0-rc.2")
  const log = check("report.json")
  assert.doesNotMatch(log + absent, /mutations/)
  assert.ok(log.includes("localnetReceipt: saved deployment and 2 call(s), finality and deployment identity unchecked"))
  assert.equal(data.frontExecutableSha256, createHash("sha256").update(readFileSync(cli)).digest("hex"))
  for (const limit of ["derivation unchecked", "finality and deployment identity unchecked"])
    assert.ok(log.includes(limit))
  console.log("PASS matching report, named limitations, 3 tests and 21 calls")
  for (const name of ["Contract.lean", "Tests.lean"])
    writeFileSync(file(name), readFileSync(file(name), "utf8").replaceAll("SharedPrice", "Second"))
  check("absent.json", "report.source.Contract.lean")
}

function changedFields(half: number) {
  cpSync("examples/SharedPrice", project, { recursive: true })
  const data = priceReport()
  const sample = data.changedValues.checked[op]
  const all = [["source", "Contract.lean"], ["source", "Tests.lean"], ["frontExecutableSha256"],
    ["operations", op, "planSha256"], ["operations", op, "circuitSha256"], ["operations", op, "verifierKeySha256"],
    ["target", "ledger"], ["target", "zkir"], ["suite", "tests", 0, "name"], ["suite", "tests", 1, "result"],
    ["changedValues", "checked", op, "calls"], ["changedValues", "checked", op, "notRefused", Object.keys(sample.notRefused)[0]], ["changedValues", "checked", op, "trials"], ["suite", "replay"], ["theoremAxioms", "Proofs.claim", 0], ["localnetReceipt", "Call", "transactionId"]]
  for (const [index, fields] of all.entries()) if (index % 2 === half) change(data, fields, false, index === half)
}

function failedSuites() {
  cpSync("examples/SharedPrice", project, { recursive: true })
  writeFileSync(file("Contract.lean"), readFileSync(file("Contract.lean"), "utf8").replace('    assert current == seen, "stale price"', ""))
  output("failed.json", "suite did not pass")
  assert.ok(!existsSync(path("failed.json")))
  console.log("PASS failed suite ends the report without a file")
  rmSync(project, { recursive: true })
  cpSync("examples/DoubleBooking", project, { recursive: true })
  const bookings = output("bookings.json", "suite did not pass")
  assert.ok(!existsSync(path("bookings.json")))
  assert.ok(bookings.includes("shortened to 2 calls: bookAlice(confirm=true) -> bookBob(confirm=true)"))
  writeFileSync(file("Contract.lean"), readFileSync(file("Contract.lean"), "utf8").replace("    write bob := true",
    '    read alice as taken\n    assert taken == false, "already booked"\n    write bob := true'))
  output("fixed.json")
  const fixed = read("fixed.json")
  const suite = fixed.suite
  assert.equal(suite.calls, 12)
  assert.equal(suite.replay, "pass")
  assert.deepEqual(suite.tests[2].sequence, { seed: 42, runs: 12, depth: 8, attemptedRuns: 12, accepted: 30, refused: 66,
    failure: null, shortSequence: [] })
  check("fixed.json")
  for (const key of Object.keys(suite.tests[2].sequence)) {
    const altered = structuredClone(fixed)
    const { sequence } = altered.suite.tests[2]
    const value = sequence[key]
    sequence[key] = Array.isArray(value) ? ["mint()"] : typeof value === "number" ? value + 1 : "another invariant"
    const label = "report.suite.tests[2].sequence." + key
    save("altered.json", altered)
    refuseSaved("altered.json", fixed, label)
    if (key === "seed") check("altered.json", "mismatch: " + label)
  }
  console.log("PASS shortened counterexample, repaired campaign, and the comparison of the saved file refused each changed sequence field")
}

function separation() {
  const calls = [{ operation: "pay", refused: false }, { operation: "pay", refused: true }, { operation: "mint", refused: true }]
  assert.deepEqual(replayCounts(calls, "pay"), { accepted: 1, refused: 1, refusedBeforeCircuit: 0 })
  assert.deepEqual(replayCounts(calls, "burn"), { accepted: 0, refused: 0, refusedBeforeCircuit: 0 })
  assert.doesNotMatch(suiteCommand("calls.json"), /noctium-replay|Testing\.run/)
  cpSync("examples/SharedPrice", project, { recursive: true })
  const tests = readFileSync(file("Tests.lean"), "utf8")
  const seen = path("seen.txt")
  writeFileSync(file("Tests.lean"), tests + `
#eval show IO Unit from do
  let some path := (← IO.getEnv "LEAN_PATH") | throw (IO.userError "missing search path")
  let files ← (System.FilePath.mk (path.splitOn ":").head!).readDir
  IO.FS.writeFile ${JSON.stringify(seen)} (String.intercalate "\\n" (files.toList.map (·.fileName)))
`)
  output("separate.json")
  const names = readFileSync(seen, "utf8").split("\n")
  assert.ok(names.includes("Contract.olean"))
  assert.deepEqual(names.filter(name => name.includes("replay")), [])
  assert.equal(read("separate.json").suite.calls, 21)
  writeFileSync(file("Tests.lean"), tests.slice(0, tests.indexOf("def tests")) + "def tests : List Test := []\n")
  output("none.json", "empty test suite")
  assert.ok(!existsSync(path("none.json")))
  writeFileSync(file("Tests.lean"), tests + '\n#eval (throw (IO.userError "planted suite error") : IO Unit)\n')
  output("error.json", "planted suite error")
  assert.ok(!existsSync(path("error.json")))
  writeFileSync(file("Tests.lean"), tests + `
#eval IO.FS.writeFile ${JSON.stringify(file("Contract.lean"))} "changed"
`)
  output("source.json", "source changed during the report: Contract.lean")
  console.log("PASS replay outside the project process, empty suite, suite error and changed source refused")
}

function reasons() {
  const notRefused = { "NOT CHANGED": { held: { alone: 1, withOthers: 0 } }, "NOT JUDGED": { amount: { alone: 2, withOthers: 1 } } }
  const sample = { calls: 2, tried: 9, trials: 12, refused: 5, notRefused }
  assert.equal(validSample(sample, 2), true)
  assert.equal(keptText({ ...notRefused["NOT CHANGED"], ...notRefused["NOT JUDGED"] }), "held (1), amount (2, with others 1)")
  for (const changed of [{ calls: 3 }, { tried: 13 }, { refused: 10 }, { trials: 8 }, { notRefused: {} },
    { notRefused: { "NOT CHANGED": { held: { alone: 0, withOthers: 0 } } } }])
    assert.equal(validSample({ ...sample, ...changed }, 2), false, JSON.stringify(changed))
  console.log("PASS every changed-value reason printed and conflicting counts refused")
}

function installedPackListing() {
  const kit = path("kit")
  const node = join(kit, "libexec/node")
  mkdirSync(join(kit, "scripts"), { recursive: true })
  mkdirSync(join(kit, "libexec"))
  mkdirSync(join(kit, "noctium"))
  cpSync(process.execPath, node)
  for (const name of ["project-report.ts", "project-deployment.ts", "project-host.ts", "project-receipts.mjs"])
    cpSync(join("scripts", name), join(kit, "scripts", name))
  cpSync("sdk/node/project.mjs", join(kit, "sdk/node/project.mjs"))
  writeFileSync(join(kit, "SHA256SUMS"), "test manifest")
  writeFileSync(join(kit, "noctium/lake-manifest.json"), "{}")
  const digest = createHash("sha256").update("test manifest").digest("hex")
  const link = file(".lake/packages/noctium-" + digest)
  mkdirSync(file(".lake/packages"), { recursive: true })
  symlinkSync(join(kit, "noctium"), link)
  const check = () => spawnSync(node, ["--input-type=module", "-e",
    'import { savedReport } from "./scripts/project-report.ts"; savedReport(process.argv[1], process.argv[2])',
    project, file("report.json")], { cwd: kit, encoding: "utf8" })
  const result = check()
  assert.equal(result.status, 0, result.stderr)
  rmSync(link)
  symlinkSync(join(kit, "scripts"), link)
  assert.match(check().stderr, /expected regular public file .lake\/packages\/noctium-/)
  rmSync(link)
}

function packContents() {
  mkdirSync(file("keys"), { recursive: true })
  writeFileSync(file("Contract.lean"), "contract")
  writeFileSync(file("lake-manifest.json"), "{}")
  writeFileSync(file("keys/Book.pay.verifier"), "key")
  const report = file("report.json")
  const packFiles = packListing(project, report)
  assert.deepEqual(Object.keys(packFiles).sort(), ["Contract.lean", "keys/Book.pay.verifier", "lake-manifest.json"])
  save("Price/report.json", { packFiles })
  installedPackListing()
  assert.deepEqual(savedReport(project, report).packFiles, packFiles)
  for (const name of ["AUDIT.md", "keys/Book.stop.verifier", "proofs/More.lean", ".lake/config"]) {
    mkdirSync(join(file(name), ".."), { recursive: true })
    writeFileSync(file(name), "added")
    assert.throws(() => savedReport(project, report), { message: "mismatch: report.packFiles." + name })
    rmSync(file(name))
  }
  writeFileSync(file("lake-manifest.json"), '{"packagesDir":"other"}')
  assert.throws(() => savedReport(project, report), /mismatch: report.packFiles.lake-manifest.json/)
  rmSync(file("lake-manifest.json"))
  assert.throws(() => savedReport(project, report), /mismatch: report.packFiles.lake-manifest.json/)
  writeFileSync(file("lake-manifest.json"), "{}")
  symlinkSync(file("Contract.lean"), file("Linked.lean"))
  assert.throws(() => savedReport(project, report), /expected regular public file Linked.lean/)
  rmSync(file("Linked.lean"))
  save("independent.json", { packFiles, summary: "other" })
  assert.throws(() => savedReport(project, path("independent.json")), /report.json differs from the checked report/)
  writeFileSync(path("independent.json"), readFileSync(report))
  assert.deepEqual(savedReport(project, path("independent.json")).packFiles, packFiles)
  save("plain.json", { packFiles: "not a pack" })
  assert.match(savedReport(project, path("plain.json")).packFiles, /unchecked/)
  console.log("PASS pack refuses added, changed, removed and linked files and a different report copy")
}

const missed = "Rules without a test"
const unavailable = "Rules the test tool cannot check"

const point = { x: "28336281903124990867587793011069573392383982287722241916350956173377953689573",
  y: "39385640392217313770878525135509063452020585410343666726093009378539878503883" }

function failureKinds() {
  mkdirSync(project)
  cpSync("examples/SharedPrice/Brief.json", file("Brief.json"))
  writeFileSync(file("Contract.lean"), `import Noctium
open scoped Noctium
noctium_circuit coordinates where
  public x : Native
  public y : Native
  output o : JubjubPoint := disclose(jubjubFromCoordinates(x, y))
end
noctium_contract Probe where
  entry go uses coordinates where
    assert x == 0, "no such point"
  end
end
noctium_circuit mark where
  public n : UInt 8
end
noctium_contract Registry where
  map taken : UInt 8 => UInt 8
  entry register uses mark where
    assert missing(taken[n]), "state map key already present"
    insert taken[n] := 0
  end
end
`)
  const validPoint = `(Probe.go ${point.x} ${point.y})`
  const alone = `  unit "alone" do
    let s ← call (← Probe.deploy) (Probe.go 0 1)
    discard (refuse s "no such point" CALL)`
  const paired = `  unit "in a pair" do
    let first ← atAddress (List.replicate 32 4) Probe.deploy
    let second ← atAddress (List.replicate 32 5) Registry.deploy
    let p ← callLeft (← pair first second) (Probe.go 0 1)
    let p ← refuseLeft p "Probe.go: no such point" CALL
    let p ← callRight p (Registry.register 1)
    discard (REGISTRY)`
  const registered = 'refuseRight p "Registry.register: state map key already present" (Registry.register 1)'
  const suite = (name: string, body: string) => {
    writeFileSync(file("Tests.lean"), `import Contract
import Noctium.Testing.Pair
open Noctium.Testing
test_interface Probe
test_interface Registry
def tests := [
${body}
]
`)
    output(name + ".json")
    return (read(name + ".json")[missed] ?? []).map((line: string) => line.split(" ")[0])
  }
  const both = ["Probe.go", "Registry.register"]
  assert.deepEqual(suite("point", alone.replace("CALL", "(Probe.go 0 0)")), both)
  assert.deepEqual(suite("assertion", alone.replace("CALL", validPoint)), ["Registry.register"])
  assert.deepEqual(suite("pairPoint", paired.replace("CALL", "(Probe.go 0 0)").replace("REGISTRY", "callRight p (Registry.register 2)")), both)
  assert.deepEqual(suite("pairAssertion", paired.replace("CALL", validPoint).replace("REGISTRY", registered)), [])
  console.log("PASS an invalid point credits no rule, and an assertion with the same text does, alone and in a pair")
}

function reportingLimits() {
  cpSync("examples/SharedPrice", project, { recursive: true })
  writeFileSync(file("Contract.lean"), `import Noctium
open scoped Noctium

noctium_circuit plain where
  public n : UInt 32
  let m : UInt 32 := n
  output r : UInt 32 := m
end

noctium_circuit limited where
  public n : UInt 32
  let m : UInt 32 := n
  assert n <= 10, "too much"
  output r : UInt 32 := m
end

noctium_circuit hashInput where
  public a : Native
  assert a == 10, "hash limit"
  output h : Bytes32 := keccak256(a)
end

noctium_circuit shifted where
  public n : UInt 32
  let m : UInt 32 := n
  assert n <= 10, "first limit"
  output r : UInt 32 := assert(n <= 20, "second limit", m)
end

noctium_circuit inlineOnly where
  public n : UInt 32
  let m : UInt 32 := n
  output r : UInt 32 := assert(n <= 20, "inline limit", m)
end

noctium_contract Limits where
  cell total : UInt 32
  cell hashed : Bytes32
  map prices : UInt 32 => UInt 32
  map stock : UInt 32 => UInt 32
  constructor() where
    insert prices[3] := 2
    insert stock[3] := 1
  end
  entry shift uses shifted where
    write total := r
  end
  entry embedded uses inlineOnly where
    write total := r
  end
  entry lookup uses plain where
    member prices[n] as known
    read stock[n] as count
    assert known, "missing map key in 'stock'"
    write total := count
  end
  entry store uses plain where
    write total := r
  end
  entry capped uses limited where
    write total := r
  end
  entry digest uses hashInput where
    write hashed := h
  end
  entry applyLimit uses plain where
    assert n <= 10, "denied"
    assert boolNot(n == 4), "denied"
    assert n <= 20, "hard cap"
    write total := n
  end
  entry inlineLimit uses plain where
    write total := assert(n <= 8, "inline", n)
  end
end
`)
  writeFileSync(file("Tests.lean"), `import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Limits
def tests : List Test := [
  unit "limits" do
    let s ← Limits.deploy
    discard (call s (Limits.store 3))
    discard (call s (Limits.capped 3))
    discard (call s (Limits.applyLimit 3))
    discard (refuse s "denied" (Limits.applyLimit 11))
    discard (call s (Limits.lookup 3)),
  sequences "shifted names" Limits.deploy {
    seed := 42
    runs := 4
    depth := 8
    calls := [fun g => Limits.shift (if (randBool g).1 then 3 else 11)]
    invariants := [("bounded", fun s => (Limits.total s).any (· ≤ 10))]
  }
]
`)
  output("limits.json")
  const report = read("limits.json")
  assert.ok(report.operations["Limits.shift"].compiled.refused > 0)
  assert.equal(report.operations["Limits.lookup"].compiled.accepted, 1)
  assert.match(report[missed].join("\n"), /Limits.lookup.*"missing map key in 'stock'"/)
  for (const message of ["second limit", "inline limit"])
    assert.ok(report[unavailable].some((line: string) => line.includes(JSON.stringify(message))), message)
  assert.doesNotMatch(report[missed].join("\n"), /first limit/)
  assert.match(report[unavailable].join("\n"), /"first limit": it refused a test call, but the report cannot tell/)
  assert.equal(report[missed].length, 4)
  assert.match(report[missed].join("\n"), /Limits.capped .*too much/)
  assert.match(report[missed].join("\n"), /hard cap/)
  assert.match(report[missed].join("\n"), /hash limit.*stop at keccak256.*before that point/)
  assert.match(report.scope, /all unit, property and scenario calls and one run of each sequence/)
  assert.match(report.scope, /source test gives the reason.*For a refusal by the circuit, compiled replay checks only the outcome/)
  for (const row of Object.values(report.operations)) assert.ok(!Object.hasOwn(row, "coverage"))
  assert.match(report.scope, /earlier rule/)
  assert.match(report["Same message, several rules: at least one was tested, the report cannot tell which"][0], /denied.*Contract.lean:67:5, Contract.lean:68:5/)
  const limits = report[unavailable].join("\n")
  assert.doesNotMatch(limits, /Limits.digest/)
  assert.match(report["Operations without an accepted test call"].join("\n"), /Limits.digest.*keccak256/)
  assert.match(limits, /inline.*sees the refusal/)
  assert.doesNotMatch(limits, /Limits.store/)
  check("limits.json")
  console.log("PASS generated let, unnamed calculation, unavailable hash, equal messages, earlier rule and expression")
}

function ruleSources() {
  cpSync("tests/ReplayPrivate", project, { recursive: true })
  cpSync("examples/SharedPrice/Brief.json", file("Brief.json"))
  output("private.json")
  const report = read("private.json")
  assert.equal(report[missed].length, 3)
  assert.match(report[missed][0], /Contract.lean:15:3.*private counter must increase by one/)
  assert.match(report[missed][1], /Contract.lean:16:3.*next does not match expected/)
  assert.match(report[missed][2], /Contract.lean:26:5.*counter does not match expected increment/)
  assert.equal(report[unavailable], undefined)
  const tests = readFileSync(file("Tests.lean"), "utf8")
  writeFileSync(file("Tests.lean"), tests.replace("def tests", `private def wrong :=
  PrivateStateCounter.advance (expected := 2) (commitUpdate := true) (nextValue := 1)

def tests`).replace("    let kept", '    discard (refuse start "next does not match expected" wrong)\n    let kept'))
  output("named.json")
  assert.deepEqual(read("named.json")[missed], [report[missed][0], report[missed][2]])
  console.log("PASS a refused private rule leaves the list by its name")
  rmSync(file("Tests.lean"))
  const contract = readFileSync("examples/SharedPrice/Contract.lean", "utf8")
  writeFileSync(file("Contract.lean"), contract.replace("initialize price := 5",
    'initialize price := assert(5 == 5, "initial price", 5)'))
  output("constructor.json")
  const data = read("constructor.json")
  assert.match(data[unavailable][0], /SharedPrice.constructor .*Contract.lean:12:25.*initial price.*deployment refusals/)
  console.log("PASS inline constructor assertion names its source and limitation")
}

function soleRefusal() {
  cpSync("examples/SharedPrice", project, { recursive: true })
  const source = readFileSync(file("Tests.lean"), "utf8")
  const suite = source.slice(0, source.indexOf('  scenario "retry')) + "]\n"
  writeFileSync(file("Tests.lean"), suite)
  output("complete.json")
  assert.equal(read("complete.json")[missed], undefined)
  check("complete.json")
  writeFileSync(file("Tests.lean"), suite.slice(0, suite.indexOf('  unit "reject')) + suite.slice(suite.indexOf("  property")))
  output("gap.json")
  const gap = read("gap.json")
  assert.ok(!Object.hasOwn(gap.operations[op], "coverage"))
  assert.match(gap[missed][0], /SharedPrice.reprice .*Contract.lean:16:5.*stale price.*no test call was refused by this rule/)
  const log = check("gap.json")
  assert.match(log, /matches local evidence[\s\S]*Rules without a test/)
  assert.ok(log.includes('SharedPrice.reprice (Contract.lean:16:5) "stale price": no test call was refused by this rule. Add a `refuse` test for this message.'))
  invoke(["report", project, "--pack", path("gap"), "--public", "Contract.lean", "Tests.lean"])
  assert.deepEqual(read("gap/report.json")[missed], gap[missed])
  gap[missed].pop()
  save("dropped.json", gap)
  check("dropped.json", "mismatch: report." + missed)
  console.log("PASS missing refusal shown after match and in pack, dropped rule rejected")
  rmSync(file("Tests.lean"))
  invoke(["report", project, "--pack", path("untested"), "--public", "Contract.lean"])
  const untested = read("untested/report.json")
  assert.equal(untested.suite, "missing")
  assert.deepEqual(untested[missed], read("gap/report.json")[missed])
  assert.match(invoke(["report", path("untested"), "--check", path("untested/report.json")]), /matches local evidence/)
  console.log("PASS pack and check with no suite")
}

function refusalCoverage() {
  const span = { file: join(project, "Rules", "Pay.lean"), line: 10, column: 5 }
  const second = { ...span, column: 30 }
  const a = { message: "expired", span }
  const b = { message: "empty", span: second }
  const sites = { circuit: [], named: [], entry: [a, b], guards: [span, second], declaration: span, operation: span }
  const gap = findings()
  const rules = ruleList(sites, [])
  for (const rule of rules) {
    const single = findings()
    describeRules(single, project, "C.pay", rules, new Set([rule.message!]))
    assert.equal(single[missed].length, 1)
    assert.ok(single[missed][0].includes(rule === rules[0] ? "empty" : "expired"))
  }
  describeRules(gap, project, "C.pay", [a, { ...a, span: second }], new Set(["expired"]))
  assert.match(gap["Same message, several rules: at least one was tested, the report cannot tell which"][0], /expired.*Rules\/Pay.lean:10:5, Rules\/Pay.lean:10:30/)
  assert.deepEqual(gap[missed], [])
  const shared = findings()
  describeRules(shared, project, "C.pay", [a, { ...a, span: second, reason: "inside an expression" }], new Set(["expired"]))
  assert.match(shared[unavailable].join(" "), /Pay.lean:10:30.*inside an expression/)
  assert.deepEqual(shared["Same message, several rules: at least one was tested, the report cannot tell which"], [])
  assert.deepEqual(shared[missed], [])
  const empty = { ...sites, entry: [], guards: [] }
  const retained = { tag: "eq", left: "n", right: "n" }
  assert.deepEqual(ruleList(empty, [retained]), [])
  const shifted = findings()
  describeRules(shifted, project, "C.pay", ruleList({ ...empty, circuit: [a, b] }, [retained, { tag: "lt" }]), new Set(["empty"]))
  assert.equal(shifted[unavailable].length, 2)
  assert.deepEqual(shifted[missed], [])
  const named = findings()
  describeRules(named, project, "C.pay", ruleList({ ...empty, circuit: [a, b], named: [span] }, [retained, { tag: "lt" }]), new Set())
  assert.match(named[missed].join(), /^C.pay \(Rules\/Pay.lean:10:5\) "expired"/)
  assert.match(named[unavailable].join(), /^C.pay \(Rules\/Pay.lean:10:30\) "empty".*sees the refusal/)
  const step = { contract: "C", operation: "pay", refused: true }
  const trace = [{ expected: "C.pay: expired", left: step }, { expected: "C.pay: missingKey", right: { ...step, preparationRefusal: "missingKey" } },
    { expected: "unmatched claim: arguments", left: { ...step, refused: false } }, { left: { ...step, contract: "D" }, expected: "C.pay: empty" },
    { expected: "C.pay: no such point", left: { ...step, invalidPoint: true } }, { expected: "C.pay: twice", right: { ...step, preparationRefusal: "duplicateKey" } }]
  assert.deepEqual(pairRefusals([{ test: "pair", trace }]).filter(namedRefusal).map(row => row.message), ["expired", "twice"])
  const refusal = { operation: "pay", message: "expired" }
  const other = { ...refusal, message: "empty" }
  assert.deepEqual([...refusedTogether([refusal, other], [{ empty: "judged" }])], [["expired", "rule"]])
  assert.deepEqual([...refusedTogether([refusal, other], [{ empty: "judged", expired: "castFailed" }])], [["expired", "cast"]])
  assert.deepEqual([...refusedTogether([refusal], [{ expired: "castFailed" }, { expired: "judged" }])], [])
  assert.deepEqual([...refusedTogether([refusal, { ...refusal, wallet: true }])], [])
  assert.deepEqual([...refusedTogether([{ ...refusal, preparation: "duplicateKey" }])], [])
  const hidden = findings()
  describeRules(hidden, project, "C.pay", rules, new Set(["expired", "empty"]), "", new Map([["expired", "rule"]]))
  assert.equal(Object.values(hidden).flat().length, 1)
  assert.match(hidden[missed][0], /"expired": it refused a test call, but .* the only false rule/)
  const cast = findings()
  describeRules(cast, project, "C.pay", rules, new Set(["expired", "empty"]), "", new Map([["expired", "cast"]]))
  assert.equal(Object.values(cast).flat().length, 1)
  assert.match(cast[unavailable][0], /"expired": it refused a test call, but a cast failed in that call too.* every cast fits/)
  const untold = findings()
  describeRules(untold, project, "C.pay", rules, new Set(["expired", "empty"]), "", new Map([["expired", "rule"]]), false)
  assert.equal(Object.values(untold).flat().length, 1)
  assert.match(untold[unavailable][0], /"expired": it refused a test call, but the report cannot tell/)
  const repeated = findings()
  describeRules(repeated, project, "C.pay", [a, a, b, b], new Set(["expired"]))
  assert.equal(repeated[missed].length, 1)
  assert.equal(Object.values(repeated).flat().length, 1)
  const distinct = findings()
  describeRules(distinct, project, "C.pay", [a, { ...a, span: { ...span, line: 11 } },
    { ...a, span: { ...span, file: "Other.lean" } }, { ...b, span }], new Set())
  assert.equal(distinct[missed].length, 4)
  const early = findings()
  describeRules(early, project, "C.pay", [a], new Set(["expired"]), " Tests stop at transientHash.")
  assert.deepEqual(early, findings())
  const sameLine = findings()
  describeRules(sameLine, project, "C.pay", [a, b], new Set(), " Tests stop at transientHash.")
  assert.equal(sameLine[missed].length, 2)
  assert.match(sameLine[missed][0], /stop at transientHash/)
  for (const message of ["missingKey", "no such point", "state map key already present", "already claimed"]) {
    for (const preparation of ["missingKey", "emptyList", "counterUnderflow", "wrongCaller", "a later kind"])
      assert.equal(namedRefusal({ operation: "pay", message, preparation }), false, preparation)
    assert.equal(namedRefusal({ operation: "pay", message, invalidPoint: true }), false)
    assert.equal(namedRefusal({ operation: "pay", message }), true)
    assert.equal(namedRefusal({ operation: "pay", message, preparation: "duplicateKey" }), true)
  }
  const generic = { ...a, message: "state transition guard failed" }
  assert.equal(ruleList({ ...empty, entry: [generic], guards: [span] }, [])[0].reason, undefined)
  assert.match(ruleList({ ...empty, entry: [generic], guards: [span, second] }, [])[0].reason!, /not which rule/)
  describeRules(gap, project, "C.pay", ruleList({ ...empty, circuit: [a] }, [retained, { tag: "lt" }]), new Set())
  describeRules(gap, project, "C.pay", ruleList({ ...empty, entry: [b] }, []), new Set())
  describeRules(gap, project, "C.pay", ruleList({ ...empty, guards: [second] }, [{ tag: "lt" }]), new Set())
  assert.equal(gap[unavailable].length, 4)
  assert.match(gap[unavailable][0], /expired.*sees the refusal/)
  assert.match(gap[unavailable][1], /empty.*sees the refusal/)
  assert.match(gap[unavailable][2], /Pay.lean:10:5.*no refusal message/)
  assert.match(gap[unavailable][3], /Pay.lean:10:30.*no refusal message/)
  describeRules(gap, project, "C.pay", rules, new Set(["empty!"]))
  assert.equal(gap[missed].length, 2)
  function tamper(value: object, verify: (changed: object) => void) {
    for (const [key, item] of Object.entries(value)) {
      const edit = (replacement: unknown) => {
        const copy = structuredClone(value)
        Reflect.set(copy, key, replacement)
        verify(copy)
      }
      edit(null)
      const shorter = structuredClone(value)
      if (Array.isArray(shorter)) shorter.splice(Number(key), 1)
      else Reflect.deleteProperty(shorter, key)
      verify(shorter)
      if (item && typeof item === "object") tamper(item, edit)
    }
    verify(Array.isArray(value) ? [...value, null] : { ...value, extra: null })
  }
  tamper(gap, changed => assert.ok(difference(gap, changed)))
  console.log("PASS exact reasons, shifted names, preparation failures, repeated sites and altered report lists")
}

function reviewInputs() {
  mkdirSync(project)
  const secret = "planted-private-value"
  const receipt = "Deploy finalized height=1 transactionId=" + "1".repeat(64) +
    "\nCall finalized height=2 transactionId=" + "2".repeat(64) + "\n"
  writeFileSync(file("localnet.txt"), receipt + 'ledger step 1 {"opening":"' + secret + '"}\n')
  const brief = JSON.parse(readFileSync("examples/SharedPrice/Brief.json", "utf8"))
  save("Price/Brief.json", { ...brief, wallet: secret })
  writeFileSync(file("Contract.lean"), "import Noctium.Frontend\n")
  writeFileSync(file("Tests.lean"), "import Contract\n")
  writeFileSync(file("Private.lean"), secret)
  const sources = ["Contract.lean", "Tests.lean"]
  const { files } = stagePack(project, work, sources)
  assert.deepEqual([...files.keys()], [...sources, "Brief.json", "localnet.txt"])
  assert.deepEqual(JSON.parse(String(files.get("Brief.json"))), brief)
  assert.equal(files.get("localnet.txt"), receipt)
  assert.throws(() => stagePack(project, work, ["../Price/Private.lean"]), /invalid public Lean source/)
  const early = replayCounts([{ operation: "pay", refused: true, preparationRefusal: "missingKey" }], "pay")
  assert.deepEqual(early, { accepted: 0, refused: 0, refusedBeforeCircuit: 1 })
  assert.equal(difference({ compiled: { accepted: 0 } }, { compiled: { accepted: 1 } }), "report.compiled.accepted")
  console.log("PASS public file selection, receipt filtering, brief fields and changed count")
}

const selected = process.argv.slice(2)
const known: Record<string, () => void> = { oneComparison, statements, duplicateRules, failureKinds, refusalCoverage, reportingLimits, ruleSources, soleRefusal, reasons, packContents, reviewInputs, local, separation, selectedReplay, native, failedSuites,
  changedFields: () => changedFields(0), otherChangedFields: () => changedFields(1) }
try {
  for (const name of selected.length ? selected : Object.keys(known)) {
    if (!Object.hasOwn(known, name)) throw Error("unknown case " + name)
    known[name]()
    for (const child of readdirSync(work)) rmSync(path(child), { recursive: true, force: true })
  }
} finally {
  rmSync(work, { recursive: true, force: true })
}
