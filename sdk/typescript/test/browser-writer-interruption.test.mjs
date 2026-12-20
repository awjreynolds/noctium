import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {mkdtemp, readFile, rm, writeFile} from "node:fs/promises"
import {tmpdir} from "node:os"
import {join} from "node:path"
import {setImmediate} from "node:timers/promises"
import {test} from "node:test"
import {pathToFileURL} from "node:url"

const source = new URL("./interrupt-browser-writer.mjs", import.meta.url)
const runId = "1".repeat(32)
const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const attemptKey = "attempt/" + attemptId
const casKey = "cas/" + attemptId
const context = Uint8Array.of(42)
const identity = {attemptId, transactionId, baseRevision: "r0", journalDigest: "c".repeat(64)}
const record = phase => ({identity, phase, journal: [], cas: null})
const encode = value => Buffer.from(JSON.stringify(value))
const sha256 = bytes => createHash("sha256").update(bytes).digest("hex")
const retry = {attemptId, transactionId, submitted: {
  kind: "loaded", revision: "2", record: encode(record("Submitted")).toString("hex"),
}}

async function start(t, fault) {
  const checkpoint = {attemptId, transactionId, event: "Call", context: context.slice()}
  const bytes = encode(record("Uncertain"))
  const attempt = {body: "d".repeat(64), digest: sha256(bytes),
    revision: 3n, phase: "Uncertain", bytes}
  const records = new Map([["checkpoint", checkpoint], [attemptKey, attempt]])
  const events = []
  const message = Promise.withResolvers()
  const writeStarted = Promise.withResolvers()
  const commit = Promise.withResolvers()
  const lockRequested = Promise.withResolvers()
  const acquireLock = Promise.withResolvers()

  const fixture = {
    retry,
    events,
    async write(key, record) {
      assert.equal(key, "initialRetry")
      assert.deepEqual(record, retry)
      events.push("write started")
      writeStarted.resolve()
      await commit.promise
      records.set(key, structuredClone(record))
      fault?.(records)
      events.push("write committed")
    },
    async read(key) {
      events.push("read " + key)
      return records.get(key)
    },
    async lock(name, options, hold) {
      assert.equal(name, "noctium-writer-" + runId)
      assert.equal(options.mode, "exclusive")
      events.push("lock requested")
      lockRequested.resolve()
      await acquireLock.promise
      events.push("lock acquired")
      try { return await hold({name, mode: options.mode}) }
      finally { events.push("lock released") }
    },
    post(value) {
      events.push("posted " + (value.stage ?? value.error))
      message.resolve(value)
    },
  }
  for (const [key, value] of Object.entries({
    writerFixture: fixture,
    location: {search: "?localnet=1&report=1&runId=" + runId},
    navigator: {locks: {request: fixture.lock}},
    postMessage: fixture.post,
  })) {
    const original = Object.getOwnPropertyDescriptor(globalThis, key)
    Object.defineProperty(globalThis, key, {value, configurable: true, writable: true})
    t.after(() => {
      if (original) Object.defineProperty(globalThis, key, original)
      else delete globalThis[key]
    })
  }

  const dir = await mkdtemp(join(tmpdir(), "noctium-writer-test-"))
  t.after(() => rm(dir, {recursive: true, force: true}))
  const wrapper = join(dir, "interrupt-browser-writer.mjs")
  await Promise.all([
    writeFile(wrapper, await readFile(source)),
    writeFile(join(dir, "browser-localnet.js"), `
      const fixture = globalThis.writerFixture
      export class Journal {
        read(key) { return fixture.read(key) }
        saveTransaction(key, record) { return fixture.write(key, record) }
      }`),
    writeFile(join(dir, "witness-smoke.js"), `
      import {Journal} from "./browser-localnet.js"
      const fixture = globalThis.writerFixture
      const journal = new Journal()
      journal.saveTransaction("initialRetry", fixture.retry).then(
        () => { fixture.events.push("writer returned"); postMessage({restart: true}) },
        () => fixture.events.push("writer rejected")
      )`),
    writeFile(join(dir, "package.json"), '{"type":"module"}'),
  ])
  await import(pathToFileURL(wrapper))
  await writeStarted.promise
  return {events, message: message.promise, commit: commit.resolve,
    lockRequested: lockRequested.promise, acquireLock: acquireLock.resolve, bytes, context: checkpoint.context}
}

test("browser writer holds after the genuine retry transaction commits", {timeout: 5000}, async t => {
  const run = await start(t)
  await setImmediate()
  assert.deepEqual(run.events, ["write started"])
  run.commit()
  await run.lockRequested
  assert.equal(run.events[1], "write committed")
  assert.ok(run.events.includes("read initialRetry"))
  assert.ok(run.events.includes("read " + attemptKey))
  assert.equal(run.events.at(-1), "lock requested")
  run.acquireLock()
  assert.deepEqual(await run.message, {stage: "durableUncertain", transactionId})
  await setImmediate()
  assert.deepEqual(run.events.slice(-2), ["lock acquired", "posted durableUncertain"])
  assert.ok(run.bytes.every(byte => byte === 0))
  assert.ok(run.context.every(byte => byte === 0))
})

const faults = [
  ["missing checkpoint", records => records.delete("checkpoint")],
  ["crossed checkpoint identity", records => { records.get("checkpoint").transactionId = "e".repeat(64) }],
  ["missing retry marker", records => records.delete("initialRetry")],
  ["crossed retry marker identity", records => { records.get("initialRetry").attemptId = "e".repeat(64) }],
  ["changed submitted predecessor", records => { records.get("initialRetry").submitted.record = "bb" }],
  ["missing attempt row", records => records.delete(attemptKey)],
  ["changed attempt phase", records => { records.get(attemptKey).phase = "Submitted" }],
  ["changed attempt revision", records => { records.get(attemptKey).revision = 2n }],
  ["changed attempt digest", records => { records.get(attemptKey).digest = "f".repeat(64) }],
  ["crossed attempt bytes under a matching digest", records => {
    const row = records.get(attemptKey)
    row.bytes = encode({...record("Uncertain"), identity: {...identity, transactionId: "e".repeat(64)}})
    row.digest = sha256(row.bytes)
  }],
  ["early CAS", records => records.set(casKey, {committed: true})],
  ["early private state", records => records.set("state/noctium", {revision: 1n, values: {}})],
]

for (const [name, fault] of faults) {
  test(`browser writer rejects ${name}`, {timeout: 5000}, async t => {
    const run = await start(t, fault)
    run.commit()
    run.acquireLock()
    assert.deepEqual(await run.message, {passed: false, error: "browser_writer_interruption_failed"})
    await setImmediate()
    assert.equal(run.events.filter(event => event.startsWith("posted ")).length, 1)
    assert.ok(!run.events.includes("lock requested"))
    assert.ok(!run.events.includes("writer returned") && !run.events.includes("writer rejected"))
  })
}
