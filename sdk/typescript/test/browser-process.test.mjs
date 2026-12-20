import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import {setImmediate} from "node:timers/promises"
import {test} from "node:test"
import {runInNewContext} from "node:vm"

const page = new URL("./browser-process.html", import.meta.url)
const html = await readFile(page, "utf8")
const script = html.match(/<script type="module">([\s\S]*?)<\/script>/)?.[1]
assert.ok(script, "expected the Chrome process page's module script")

const runId = "12345678123442348234123456789abc"
const lock = {name: "noctium-writer-" + runId, mode: "exclusive"}
const transactionId = "a".repeat(64)
const marker = {stage: "durableUncertain", transactionId}
const result = {passed: true, finality: {call: {transactionId}}}
const error = workerRestarted => ({passed: false, workerRestarted, error: "browser_recovery_failed"})

async function loadPage(query, {held = [lock], probeLock = lock, deferQuery = false, deferProbe = false} = {}) {
  const location = new URL("http://localhost/browser-process.html?" + query)
  const document = {body: {dataset: {result: "pending"}, textContent: ""}}
  const workers = []
  const reports = []
  const events = []
  const queryGate = Promise.withResolvers()
  const probeGate = Promise.withResolvers()
  class Worker {
    constructor(url, options) {
      assert.equal(options.type, "module")
      this.url = new URL(url, location)
      this.phase = this.url.searchParams.has("resume") ? "recover" : "write"
      workers.push(this)
      events.push("start:" + this.phase)
    }
    terminate() {
      events.push("terminate:" + this.phase)
    }
    message(data) {
      this.onmessage({data})
    }
  }

  const locks = {
    async query() {
      events.push("query:lock")
      if (deferQuery) await queryGate.promise
      events.push("read:lock")
      return {held, pending: []}
    },
    async request(name, options, callback) {
      assert.equal(name, lock.name)
      assert.equal(options.ifAvailable, true)
      assert.equal(options.mode, "exclusive")
      events.push("probe:lock")
      if (deferProbe) await probeGate.promise
      const verified = await callback(probeLock)
      events.push("done:probe")
      return verified
    },
  }
  async function fetch(path, request) {
    assert.equal(new URL(path, location).pathname, "/result")
    assert.equal(request.method, "POST")
    assert.equal(request.headers["Content-Type"], "application/json")
    reports.push(JSON.parse(request.body))
    events.push("post")
    return {ok: true}
  }
  const indexedDB = {deleteDatabase() { events.push("delete:database") }}
  const runtime = {indexedDB, Worker, URL, URLSearchParams, location, document,
    navigator: {locks}, fetch}
  const startup = runInNewContext("(async () => {\n" + script + "\n})()", runtime, {filename: page.pathname})
  await setImmediate()
  return {
    workers, reports, events, finishQuery: queryGate.resolve, finishProbe: probeGate.resolve,
    async report(expected, state) {
      await startup
      await setImmediate()
      assert.deepEqual(reports, [expected])
      assert.equal(document.body.dataset.result, state)
      assert.deepEqual(JSON.parse(document.body.textContent), expected)
      assert.ok(!events.includes("terminate:write"), "only the process controller terminates the writer")
      assert.ok(!events.includes("delete:database"), "the page preserves the profile database")
    },
  }
}

function checkWorker(worker, path, resume = false) {
  assert.equal(worker.url.pathname, path)
  assert.deepEqual(Object.fromEntries(worker.url.searchParams), {
    localnet: "1", report: "1", runId, ...(resume ? {resume: "1"} : {}),
  })
}

test("Chrome write phase reports the exact marker after checking its held lock", async () => {
  const io = await loadPage("phase=write&runId=" + runId, {deferQuery: true})
  assert.equal(io.workers.length, 1)
  checkWorker(io.workers[0], "/interrupt-browser-writer.mjs")
  io.workers[0].message(marker)
  await setImmediate()
  assert.deepEqual(io.events, ["start:write", "query:lock"])
  assert.deepEqual(io.reports, [])
  io.finishQuery()
  await io.report(marker, "durableUncertain")
  assert.deepEqual(io.events, ["start:write", "query:lock", "read:lock", "post"])
})

test("Chrome write phase rejects a second marker while the first lock check is pending", async () => {
  const io = await loadPage("phase=write&runId=" + runId, {deferQuery: true})
  io.workers[0].message(marker)
  await setImmediate()
  io.workers[0].message(marker)
  io.finishQuery()
  await io.report(error(false), "failed")
  assert.deepEqual(io.events, ["start:write", "query:lock", "post", "read:lock"])
})

test("Chrome write phase refuses a missing or crossed exclusive writer lock", async () => {
  for (const held of [[], [{...lock, mode: "shared"}], [{...lock, name: lock.name + "-other"}]]) {
    const io = await loadPage("phase=write&runId=" + runId, {held})
    io.workers[0].message(marker)
    await io.report(error(false), "failed")
    assert.equal(io.workers.length, 1)
    assert.ok(io.events.includes("read:lock"))
    assert.ok(!io.events.includes("probe:lock"))
  }
})

test("Chrome write phase refuses malformed markers and ordinary restarts", async () => {
  for (const message of [
    null, {stage: marker.stage}, {...marker, transactionId: "g".repeat(64)},
    {...marker, transactionId: transactionId + "\n"}, {...marker, unexpected: true},
    {restart: true, transactionId}, result,
  ]) {
    const io = await loadPage("phase=write&runId=" + runId)
    io.workers[0].message(message)
    await io.report(error(false), "failed")
    assert.equal(io.workers.length, 1)
    assert.ok(!io.events.includes("query:lock"))
  }
})

test("Chrome recovery waits for a released writer lock and uses the same run ID", async () => {
  const io = await loadPage("phase=recover&runId=" + runId, {deferProbe: true})
  assert.deepEqual(io.events, ["probe:lock"])
  assert.equal(io.workers.length, 0)
  io.finishProbe()
  await setImmediate()
  assert.deepEqual(io.events, ["probe:lock", "done:probe", "start:recover"])
  assert.equal(io.workers.length, 1)
  checkWorker(io.workers[0], "/witness-smoke.js", true)
  io.workers[0].message(result)
  await io.report({...result, workerRestarted: true, writerLockAvailableOnRestart: true}, "passed")
})

test("Chrome recovery fails closed if the lock probe gives no valid exclusive lock", async () => {
  for (const probeLock of [null, {...lock, name: lock.name + "-other"}, {...lock, mode: "shared"}]) {
    const io = await loadPage("phase=recover&runId=" + runId, {probeLock})
    await io.report(error(false), "failed")
    assert.deepEqual(io.events, ["probe:lock", "done:probe", "post"])
    assert.equal(io.workers.length, 0)
  }
})

test("Chrome recovery refuses malformed finality and ordinary restarts", async () => {
  for (const message of [
    null, marker, {restart: true}, {...result, restart: true}, {...result, passed: "true"},
    {passed: true, finality: {}}, {passed: true, finality: {call: {transactionId: "g".repeat(64)}}},
  ]) {
    const io = await loadPage("phase=recover&runId=" + runId)
    assert.equal(io.workers.length, 1)
    io.workers[0].message(message)
    await io.report(error(true), "failed")
    assert.equal(io.workers.length, 1)
  }
})

test("Chrome rejects invalid process modes and run IDs before starting workers", async () => {
  for (const query of [
    "", "runId=" + runId, "phase=write", "phase=resume&runId=" + runId, "phase=write&runId=fresh",
    "phase=recover&runId=" + runId.toUpperCase(), "phase=write&runId=" + runId + "&phase=recover",
    "phase=recover&runId=" + runId + "&runId=" + "f".repeat(32),
    "phase=write&runId=" + runId + "&unknown=1",
  ]) {
    const io = await loadPage(query)
    await io.report(error(false), "failed")
    assert.deepEqual(io.events, ["post"])
    assert.equal(io.workers.length, 0)
  }
})
