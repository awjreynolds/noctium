import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import {setImmediate} from "node:timers/promises"
import {test} from "node:test"
import {runInNewContext} from "node:vm"

const page = new URL("./interrupt-browser.html", import.meta.url)
const html = await readFile(page, "utf8")
const script = html.match(/<script type="module">([\s\S]*?)<\/script>/)?.[1]
assert.ok(script, "expected the interruption page's module script")

const uuid = "12345678-1234-4234-8234-123456789abc"
const runId = uuid.replaceAll("-", "")
const writerLock = "noctium-writer-" + runId
const transactionId = "a".repeat(64)
const marker = {stage: "durableUncertain", transactionId}
const result = transactionId => ({passed: true, finality: {call: {transactionId}}})

async function loadPage({held = [{name: writerLock, mode: "exclusive"}], denyRelease = false} = {}) {
  const location = new URL("http://localhost/interrupt-browser.html?localnet=1&report=1")
  const document = {body: {dataset: {result: "pending"}, textContent: ""}}
  const workers = []
  const events = []
  const reports = []
  const cleaned = []
  const release = Promise.withResolvers()
  let ids = 0
  let writerReleased = false
  class Worker {
    constructor(url, options) {
      assert.equal(options.type, "module")
      this.url = new URL(url, location)
      this.name = this.url.searchParams.has("resume") ? "recovery" : "writer"
      workers.push(this)
      events.push("start:" + this.name)
    }
    terminate() {
      events.push("terminate:" + this.name)
    }
    message(data) {
      this.onmessage({data})
    }
  }
  const locks = {
    async query() {
      events.push("query:lock")
      return {held: writerReleased ? [] : held, pending: []}
    },
    async request(name, options, callback) {
      assert.equal(name, writerLock)
      assert.ok(options.signal instanceof AbortSignal)
      events.push("request:lock")
      await release.promise
      if (denyRelease) throw new DOMException("Timed out", "TimeoutError")
      events.push("acquire:lock")
      const answer = await callback({name, mode: "exclusive"})
      events.push("release:probe")
      return answer
    },
  }
  async function fetch(path, request) {
    assert.equal(new URL(path, location).pathname, "/result")
    assert.equal(request.method, "POST")
    assert.equal(request.headers["Content-Type"], "application/json")
    reports.push(JSON.parse(request.body))
    return {ok: true}
  }
  const indexedDB = {deleteDatabase(name) { cleaned.push(name) }}
  const runtime = {indexedDB, AbortSignal, Worker, URL, location, document, navigator: {locks}, fetch,
    crypto: {randomUUID() { ids++; return uuid }}}
  await runInNewContext("(async () => {\n" + script + "\n})()", runtime,
    {filename: page.pathname})
  await setImmediate()
  assert.equal(ids, 1)
  assert.equal(workers.length, 1)
  assert.equal(workers[0].url.pathname, "/interrupt-browser-writer.mjs")
  assert.equal(workers[0].url.searchParams.get("runId"), runId)
  assert.equal(workers[0].url.searchParams.has("resume"), false)
  return {
    workers, events,
    releaseWriter() {
      writerReleased = true
      events.push("release:writer")
      release.resolve()
    },
    async checkReport(passed) {
      await setImmediate()
      assert.equal(reports.length, 1)
      assert.deepEqual(cleaned, ["noctium-localnet-" + runId])
      assert.equal(document.body.dataset.result, passed ? "passed" : "failed")
      assert.deepEqual(JSON.parse(document.body.textContent), reports[0])
      assert.equal(reports[0].passed, passed)
      return reports[0]
    },
  }
}

async function startRecovery(io) {
  io.workers[0].message(marker)
  await setImmediate()
  assert.deepEqual(io.events, ["start:writer", "query:lock", "terminate:writer", "request:lock"])
  assert.equal(io.workers.length, 1, "the writer still holds its lock")
  io.releaseWriter()
  await setImmediate()
  assert.deepEqual(io.events.slice(4), ["release:writer", "acquire:lock", "release:probe", "start:recovery"])
  assert.equal(io.workers.length, 2)
  const {url} = io.workers[1]
  assert.equal(url.pathname, "/witness-smoke.js")
  assert.equal(url.searchParams.get("runId"), runId)
  assert.equal(url.searchParams.get("resume"), "1")
}

test("browser terminates the locked writer and resumes the same journal after release", async () => {
  const io = await loadPage()
  await startRecovery(io)
  io.workers[1].message(result(transactionId))
  assert.deepEqual(await io.checkReport(true), {
    ...result(transactionId), workerRestarted: true, terminatedAfterUncertainty: true, writerLockReleased: true,
  })
})

test("browser refuses interruption without the writer's exclusive lock", async () => {
  for (const held of [[], [{name: writerLock, mode: "shared"}], [{name: writerLock + "-other", mode: "exclusive"}]]) {
    const io = await loadPage({held})
    io.workers[0].message(marker)
    await io.checkReport(false)
    assert.equal(io.workers.length, 1)
    assert.ok(io.events.includes("query:lock"))
    assert.ok(!io.events.includes("request:lock"))
  }
})

test("browser does not restart when acquiring the released writer lock fails", async () => {
  const io = await loadPage({denyRelease: true})
  io.workers[0].message(marker)
  await setImmediate()
  assert.deepEqual(io.events, ["start:writer", "query:lock", "terminate:writer", "request:lock"])
  io.releaseWriter()
  await io.checkReport(false)
  assert.equal(io.workers.length, 1)
})

test("browser fails closed for malformed writer messages and ordinary completion or restart", async () => {
  for (const message of [
    null, "durableUncertain", {stage: marker.stage}, {...marker, transactionId: "g".repeat(64)},
    {...marker, transactionId: transactionId.slice(1)}, {...marker, extra: true},
    {restart: true}, {restart: true, transactionId}, result(transactionId),
  ]) {
    const io = await loadPage()
    io.workers[0].message(message)
    await io.checkReport(false)
    assert.equal(io.workers.length, 1)
    assert.deepEqual(io.events.filter(event => event.endsWith(":lock")), [])
  }
})

test("browser fails closed for crossed or malformed recovery reports and never restarts again", async () => {
  for (const message of [
    result("b".repeat(64)), {...result(transactionId), passed: "true"}, {passed: true, finality: {}},
    {...result(transactionId), restart: true}, null, marker, {restart: true},
  ]) {
    const io = await loadPage()
    await startRecovery(io)
    io.workers[1].message(message)
    await io.checkReport(false)
    assert.equal(io.workers.length, 2)
  }
})
