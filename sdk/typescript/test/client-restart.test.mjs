import assert from "node:assert/strict"
import {execFile} from "node:child_process"
import {once} from "node:events"
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync} from "node:fs"
import {tmpdir} from "node:os"
import {basename, join} from "node:path"
import {test} from "node:test"
import {fileURLToPath} from "node:url"
import {promisify} from "node:util"
import {Worker} from "node:worker_threads"
import {build} from "esbuild"
import ts from "typescript"
import {binding} from "./generated/PrivateReads.WalletReads.advance.ts"

function instrument(path) {
  const source = readFileSync(path, "utf8")
  const file = ts.createSourceFile(path, source, ts.ScriptTarget.Latest)
  const edits = []
  function visit(node) {
    if (ts.isAwaitExpression(node)) {
      const start = node.getStart(file)
      const {line} = file.getLineAndCharacterOfPosition(start)
      const label = basename(path) + ":" + (line + 1)
      edits.push([start, 'globalThis.stopAfter("' + label + '", '], [node.end, ")"])
    }
    ts.forEachChild(node, visit)
  }
  visit(file)
  return edits.sort(([a], [b]) => b - a).reduce((text, [at, insert]) =>
    text.slice(0, at) + insert + text.slice(at), source)
}

async function bundle(outfile) {
  await build({entryPoints: [fileURLToPath(new URL("./restart-worker.mjs", import.meta.url))],
    bundle: true, platform: "node", format: "esm", outfile, plugins: [{
      name: "stop-after-await", setup(api) {
        api.onLoad({filter: /\/(dist\/(binding|transaction|transaction-host)\.js|node\/transaction\.mjs)$/},
          ({path}) => ({contents: instrument(path)}))
        api.onResolve({filter: /^node:timers\/promises$/}, ({importer}) =>
          importer.endsWith("/node/transaction.mjs") ? {path: "clock", namespace: "test"} : undefined)
        api.onLoad({filter: /^clock$/, namespace: "test"}, () => ({
          contents: 'export {setImmediate as setTimeout} from "node:timers/promises"'
        }))
      }
    }]})
}

const lines = (dir, key) => readFileSync(join(dir, key), "utf8").trim().split("\n")
function inspect(dir) {
  const events = lines(dir, "events")
  const read = key => existsSync(join(dir, key)) ? JSON.parse(readFileSync(join(dir, key))) : undefined
  for (const event of ["Deploy", "Call"]) {
    const call = event === "Call"
    const checkpoint = read(event + ".checkpoint")
    const record = read(event + ".journal")
    const submitted = read(event + ".submitted")
    const broadcasts = events.filter(line => line === event + " broadcast")
    assert.equal(broadcasts.length, submitted ? 1 : 0)
    if (!checkpoint) {
      assert.equal(record, undefined)
      assert.equal(submitted, undefined)
      assert.ok(!events.includes(event + " receipt"))
      continue
    }
    const expected = {profile: binding.profile, contractAddress: "a".repeat(64), event,
      attemptId: (call ? "c" : "b").repeat(64), transactionId: (call ? "d" : "9").repeat(64),
      privateValues: call ? ["3", "7"] : []}
    assert.deepEqual(checkpoint, expected)
    if (!record) {
      assert.equal(submitted, undefined)
      assert.ok(!events.includes(event + " receipt"))
      return {events, blocked: event, checkpoint, code: "no_record"}
    }
    const {phase, ...body} = record
    assert.deepEqual(body, expected)
    if (submitted) assert.equal(submitted, expected.transactionId)
    assert.ok((submitted ? ["Submitted", "Uncertain", "AwaitingCas", "Committed"] :
      ["Prepared", "Submitted"]).includes(phase))
    if (events.includes(event + " receipt")) assert.equal(phase, "Committed")
    if (!submitted) return {events, blocked: event, checkpoint, code: "uncertain"}
  }
  return {events, checkpoint: read("Call.checkpoint")}
}

test("generated Node client restarts from every await and durable transition", {timeout: 30000}, async t => {
  const root = mkdtempSync(join(tmpdir(), "client-restart-"))
  t.after(() => rmSync(root, {recursive: true, force: true}))
  const worker = join(root, "client.mjs")
  await bundle(worker)
  async function run(directory, options = {}) {
    const thread = new Worker(worker, {workerData: {directory, ...options}})
    const [code] = await once(thread, "exit").catch(error => {
      throw new Error(lines(directory, "events").join(", "), {cause: error})
    })
    assert.equal(code, 0)
  }
  const baseline = join(root, "baseline")
  mkdirSync(baseline)
  await run(baseline, {stop: "list"})
  const steps = lines(baseline, "steps")
  const {events} = inspect(baseline)
  assert.equal(events.at(-1), "read back")
  for (const file of ["binding.js", "transaction.js", "transaction-host.js", "transaction.mjs"])
    assert.ok(steps.some(label => label.startsWith(file + ":")), file)
  for (const event of ["Deploy", "Call"]) {
    for (const step of ["funding.native.v1", "approval.sign.v1", "broadcast", "receipt"])
      assert.ok(events.includes(event + " " + step))
    assert.ok(events.filter(line => line === event + " observe").length >= 2)
  }
  assert.deepEqual(events.filter(line => line.startsWith("read ")), ["read 0", "read 1", "read back"])
  t.diagnostic(steps.length + " stops")
  for (const fault of ["alreadyKnown", "lost"]) {
    const directory = join(root, fault)
    mkdirSync(directory)
    await run(directory, {fault})
    const {events} = inspect(directory)
    assert.ok(events.includes("Call reply " + fault))
    assert.equal(events.at(-1), fault === "lost" ? "Call uncertain" : "read back", fault)
    if (fault === "lost") {
      await Promise.all([0, 1].map(peer => promisify(execFile)(process.execPath,
        [worker, JSON.stringify({directory, peer})], {timeout: 10000})))
      assert.notEqual(readFileSync(join(directory, "ready0"), "utf8"), readFileSync(join(directory, "ready1"), "utf8"))
      const resumed = inspect(directory).events.slice(events.length)
      assert.equal(resumed.filter(line => line === "read back").length, 2)
      assert.equal(resumed.filter(line => line === "Call restore").length, 2)
      assert.ok(!resumed.some(line => /prepare|submit|^read [0-9]/.test(line)))
    }
  }
  const outcomes = new Set()
  for (const [index, label] of steps.entries()) {
    const dir = join(root, String(index))
    mkdirSync(dir)
    try {
      await run(dir, {stop: index + 1})
      const before = inspect(dir)
      assert.equal(before.events.at(-1), "stopped " + label)
      await run(dir)
      const after = inspect(dir)
      const resumed = after.events.slice(before.events.length)
      outcomes.add(resumed.at(-1))
      assert.equal(resumed.at(-1), before.blocked ? before.blocked + " " + before.code : "read back")
      assert.deepEqual(resumed.filter(line => /^read \d/.test(line)),
        before.checkpoint ? [] : ["read 0", "read 1"])
      for (const event of ["Deploy", "Call"]) {
        if (before.events.includes(event + " broadcast") || before.blocked === event)
          assert.ok(!resumed.includes(event + " prepare") && !resumed.includes(event + " submit"))
      }
    } catch (error) {
      throw new Error("stop " + (index + 1) + " at " + label, {cause: error})
    }
  }
  assert.deepEqual(outcomes, new Set(["Deploy no_record", "Deploy uncertain", "Call no_record", "Call uncertain", "read back"]))
})
