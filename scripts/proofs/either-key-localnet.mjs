import assert from "node:assert/strict"
import { execFileSync, spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { readFileSync, writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { auditRows, checkCodes, checkPair, print, stops, value } from "./either-key-pair.mjs"
import { releaseAudits, releaseRecord, releaseRuns } from "./release-run.mjs"
import { installedParameters, operationSizes, parameters, profile } from "../project-build.ts"
import { checkoutCompiler, checkoutPins } from "../project-checkout.ts"
import { bin, root, runnerPath } from "../project-host.ts"
import { disposable, preflight } from "../project-node.mjs"
import { sequenceConfig, summary, supported } from "../project-receipts.mjs"

const [, , mode, directory, chosen = "stop"] = process.argv
const work = resolve(directory)
const path = file => join(work, file)
const read = file => JSON.parse(readFileSync(path(file), "utf8"))
function write(file, data) {
  writeFileSync(path(file), JSON.stringify(data), { flag: "wx", mode: 0o600 })
  return path(file)
}
const hash = bytes => createHash("sha256").update(bytes).digest("hex")
const target = "profiles/" + profile + "-target.json"
const pins = checkoutPins()
const compiled = path("compiled")
const bundle = path("bundle")
const params = path("params")
const lean = read("lean.json")
const tape = readFileSync(path("codes"))
const codes = Array.from({ length: tape.length / 32 }, (_, i) => tape.subarray(32 * i, 32 * i + 32))
assert.equal(new Set(codes.map(hash)).size, codes.length)
assert(Number.isInteger(tape.length / 32), "the codes are no list of 32 bytes")
for (const [i, key] of ["A", "B"].entries())
  assert.equal(hash(codes[i]), Buffer.from(lean[key]).toString("hex"))

function stopRun(code, index) {
  assert.equal(codes.length, 2)
  const before = { A: value(lean.A), B: value(lean.B), stopped: false }
  const after = { ...before, stopped: true }
  const inputs = { code: value(code) }
  const other = { code: value(codes[1 - index]) }
  const calls = [
    { constructor: { hashA: before.A, hashB: before.B }, operation: "stop", inputs, before, after, outputs: { done: true }, refused: false },
    { operation: "stop", inputs: other, before: after, after, outputs: {}, refused: true, message: "already stopped" }
  ]
  const names = index ? ["B", "A"] : ["A", "B"]
  return { label: names[0], calls, names, rivals: [names[1]], races: [{ call: 1, step: 2, fingerprint: names[1] }],
    prints: { A: print(lean.A), B: print(lean.B) }, fields: [lean.fields] }
}

const subjects = {
  stop: { contract: "EitherKey", operation: "stop", source: "EitherKey", runs: () => codes.map(stopRun), audits: (rows, { prints, rivals }) => {
      const report = auditRows(rows, prints)
      assert.equal(report.races[0].fingerprint, prints[rivals[0]], "the client proved another rival than planned")
      return report
    },
    record: (reports, _, readback) => {
      const pairs = reports.map(report => report.audits)
      checkPair(pairs, lean.fields, readback)
      return { stops: stops(pairs) }
    } },
  release: { contract: "TwoCodeRelease", operation: "approve", source: "TwoPersonBlind", runs: () => releaseRuns(lean, codes), audits: releaseAudits,
    refusedInstallation: () => {
      const both = { ...before, fingerprintB: before.fingerprintA }
      return { constructor: { codeHashA: value(lean.A), codeHashB: value(lean.A) }, before: both, after: both }
    },
    record: (reports, runs, readback) => ({ fingerprints: runs[0].prints,
      runs: releaseRecord(reports, runs, readback) }) }
}
const subject = subjects[chosen]
assert(subject, "expected stop or release")
const circuit = readFileSync(join(compiled, subject.contract + "." + subject.operation + ".zkir"))
assert.equal(hash(circuit), lean.digest)
const runs = subject.runs()
const before = runs[0].calls[0].before

const { name, operations } = supported(read("compiled/noctium.json"), file => read("compiled/" + file))
assert.deepEqual(operations.map(op => op.label), [subject.contract + "." + subject.operation])
if (mode === "prepare")
  execFileSync(runnerPath, ["cost", compiled, "--save", path("cost.json")], { stdio: "inherit" })
const sizes = operationSizes(operations, read("cost.json"), pins)
const env = { ...process.env, MIDNIGHT_PP: params, MIDNIGHT_PARAM_SOURCE: "file:///unavailable/" }
const keys = (...args) => JSON.parse(execFileSync(join(bin, "noctium-bundle"), args, { env }))
if (mode === "prepare") {
  for (const { calls } of runs) {
    const input = JSON.stringify(calls.map(({ message, ...row }) => row))
    execFileSync(runnerPath, ["replay", compiled], { input, stdio: ["pipe", "inherit", "inherit"] })
  }
  if (subject.refusedInstallation) {
    const [{ message, ...first }] = runs[0].calls
    const input = JSON.stringify([{ ...first, ...subject.refusedInstallation() }])
    const tried = spawnSync(runnerPath, ["replay", compiled], { input, encoding: "utf8" })
    assert.equal(tried.status, 1, "the runtime installs equal fingerprints")
    assert.equal(tried.stdout, "call 1 TwoCodeRelease.approve: constructor arguments\n")
    console.log("refused by our runtime: an installation with two equal fingerprints")
  }
  parameters(pins, [sizes.get(subject.operation).k], params, await installedParameters())
  const files = [
    ["source", "Contract.lean", join(root, "examples", subject.source, "Contract.lean")],
    ["metadata", "noctium.json", join(compiled, "noctium.json")],
    ["abi", "noctium_native.h", join(root, "runtime/include/noctium_native.h")],
    ["profile", "target.json", join(root, target)],
    ["toolchain", "native-zkir.json", join(root, "tests/fixtures/checkpoint-artifact/native-zkir.json")],
    ...operations[0].files.map(([role, file]) => [role, file, join(compiled, file)])
  ]
  const recipe = write("recipe.json", { schemaVersion: 2, compilerDigest: checkoutCompiler(target),
    files: files.map(([role, name, input]) => ({ role, name, input })) })
  const { manifestSha256 } = keys("assemble", recipe, bundle)
  assert(circuit.equals(readFileSync(join(bundle, "circuit/entrypoint.zkir"))))
  assert.equal(keys("verify", bundle, manifestSha256).keysMadeFromCircuit, true)
  const expected = { manifestSha256, circuitSha256: lean.digest,
    operations: [{ name: subject.operation, verifierSha256: hash(readFileSync(join(bundle, "keys/entrypoint.verifier"))) }],
    authority: { committee: [], counter: 0, threshold: 1 }, cells: before, fields: runs[0].fields }
  console.log("Offline expectations", hash(readFileSync(write("expected.json", expected))), JSON.stringify(expected))
} else if (mode === "live") {
  assert.equal(hash(Buffer.concat(["expected.json", "readback.json"].map(file => readFileSync(path(file))))), process.argv[5])
  const readback = read("readback.json")
  const expected = read("expected.json")
  assert(circuit.equals(readFileSync(join(bundle, "circuit/entrypoint.zkir"))))
  assert.equal(expected.circuitSha256, lean.digest)
  assert.deepEqual(expected.fields, runs[0].fields)
  assert.deepEqual(expected.cells, before)
  assert.equal(readback.verifier, expected.operations[0].verifierSha256)
  const git = (...args) => execFileSync("git", args, { cwd: root, encoding: "utf8" }).trim()
  assert.equal(git("status", "--porcelain"), "", "the record names a commit, so commit or remove every change first")
  const commit = git("rev-parse", "HEAD")
  const port = await preflight(work, pins)
  await disposable(pins, port, endpoint => {
    const reports = runs.map((run, index) => {
      const { label, calls, names, races, rivals, prints, fields } = run
      const config = write("host" + index, { endpoint, policy: { networkId: "undeployed", ...pins.policy,
        profile, maxDust: JSON.rawJSON("10000000000000000000000") }, bundle, manifestSha256: expected.manifestSha256,
        sequence: true, privateConfig: write("calls" + index, sequenceConfig(calls, name)), parameterCache: params,
        parameterSource: "http://127.0.0.1:1/", journalDirectory: path("journal" + index),
        seed: { kind: "publicDevelopmentGenesis" }, approve: true, waitSeconds: 120, audit: { ...expected, fields }, races })
      checkCodes(read("calls" + index).calls, names, read("host" + index).races, rivals, prints)
      const lines = execFileSync(join(bin, "examples/native_client"), [config],
        { encoding: "utf8", timeout: 900000, stdio: ["ignore", "pipe", "inherit"] })
      const rows = lines.trim().split("\n").map(line => JSON.parse(line))
      const report = subject.audits(rows, run)
      const text = summary(rows.filter(row => !row.audit && !row.race), calls, sizes)
      console.log(label, text, JSON.stringify(report))
      return report
    })
    const record = subject.record(reports, runs, readback)
    write("live.json", { commit, node: pins.node, profile, contractSha256: hash(readFileSync(join(bundle, "source/Contract.lean"))),
      circuitSha256: hash(circuit), circuitBytes: circuit.length,
      planSha256: hash(readFileSync(join(bundle, "plan/entrypoint.impact.json"))), manifestSha256: expected.manifestSha256,
      expected: { verifierSha256: readback.verifier, stateSha256: readback.state }, ...record })
    console.log("PASS two fresh addresses, same initial state, expected instructions and states")
  }, { volume: true })
} else throw Error("expected prepare or live")
