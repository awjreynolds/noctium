import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import {setImmediate} from "node:timers/promises"
import {test} from "node:test"
import {runInNewContext} from "node:vm"

const page = new URL("./accepted-process.html", import.meta.url)
const html = await readFile(page, "utf8")
const script = html.match(/<script type="module">([\s\S]*?)<\/script>/)?.[1]
assert.ok(script, "expected the Accepted process page's module script")

const runId = "12345678123442348234123456789abc"
const lock = {name: "noctium-accepted-" + runId, mode: "exclusive"}
const transactionId = "a".repeat(64)
const marker = {stage: "durableAccepted", first: {passed: true}, second: {transactionId}}
const observed = {event: "Call", transactionId, contractAddress: "b".repeat(64), height: "5",
  blockHash: "c".repeat(64), finalizedHeight: "6", finalizedHash: "d".repeat(64),
  extrinsicHash: "e".repeat(64), extrinsicIndex: 2, contractStateSha256: "f".repeat(64)}
const receipt = {attemptId: "1".repeat(64), transactionId, finalizedHeight: 5n}
const refusals = {crossedIdRefused: true, noRecordRefused: true, staleStateRefused: true, changedParametersRefused: true}
const completed = {passed: true, receipt, observed, refusals}
const error = workerRestarted => ({passed: false, workerRestarted, error: "browser_recovery_failed"})

async function loadPage(query, {held = [lock], probeLock = lock, deferQuery = false, deferProbe = false} = {}) {
  const location = new URL("http://localhost/accepted-process.html?" + query)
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
      this.phase = this.url.searchParams.has("recoverFollowup") ? "recover" :
        this.url.searchParams.has("resume") ? "accepted" : "initial"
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
      assert.ok(!events.includes("terminate:accepted"), "only the process controller terminates the Accepted writer")
      assert.ok(!events.includes("delete:database"), "the page preserves the profile database")
    },
  }
}

function checkWorker(worker, path, params = {}) {
  assert.equal(worker.url.pathname, path)
  assert.deepEqual(Object.fromEntries(worker.url.searchParams), {localnet: "1", report: "1", runId, ...params})
}

async function startAccepted(io) {
  assert.equal(io.workers.length, 1)
  checkWorker(io.workers[0], "/witness-smoke.js")
  io.workers[0].message({restart: true})
  await setImmediate()
  assert.deepEqual(io.events, ["start:initial", "terminate:initial", "start:accepted"])
  assert.equal(io.workers.length, 2)
  checkWorker(io.workers[1], "/accepted-writer.js", {resume: "1"})
  assert.deepEqual(io.reports, [])
}

test("Accepted write phase restarts once and reports acceptance only after checking the writer lock", async () => {
  const io = await loadPage("phase=write&runId=" + runId, {deferQuery: true})
  await startAccepted(io)
  io.workers[1].message(marker)
  await setImmediate()
  assert.deepEqual(io.events.slice(3), ["query:lock"])
  assert.deepEqual(io.reports, [])
  io.finishQuery()
  await io.report(marker, "durableAccepted")
  assert.deepEqual(io.events.slice(3), ["query:lock", "read:lock", "post"])
})

test("Accepted write phase rejects malformed or premature initial results", async () => {
  for (const message of [null, {restart: "true"}, {restart: true, receipt}, marker, {passed: true}]) {
    const io = await loadPage("phase=write&runId=" + runId)
    io.workers[0].message(message)
    await io.report(error(false), "failed")
    assert.equal(io.workers.length, 1)
    assert.ok(!io.events.includes("query:lock"))
  }
})

test("Accepted write phase refuses malformed markers and wrong stages", async () => {
  const controls = [
    {restart: true}, {...marker, stage: "durableUncertain"}, {...marker, raw: receipt},
    {...marker, first: {passed: false}}, {...marker, second: {transactionId: "g".repeat(64)}},
    {...marker, second: {transactionId: transactionId + "\n"}},
  ]
  for (const message of controls) {
    const io = await loadPage("phase=write&runId=" + runId)
    await startAccepted(io)
    io.workers[1].message(message)
    await io.report(error(true), "failed")
    assert.equal(io.workers.length, 2)
    assert.ok(!io.events.includes("query:lock"))
  }
})

test("Accepted write phase refuses an absent or crossed exclusive writer lock", async () => {
  for (const held of [[], [{...lock, mode: "shared"}], [{...lock, name: lock.name + "-other"}]]) {
    const io = await loadPage("phase=write&runId=" + runId, {held})
    await startAccepted(io)
    io.workers[1].message(marker)
    await io.report(error(true), "failed")
    assert.deepEqual(io.events.slice(3), ["query:lock", "read:lock", "post"])
  }
})

test("Accepted recovery probes the lock, starts a fresh follow-up worker, and reports public finality", async () => {
  const io = await loadPage("phase=recover&runId=" + runId, {deferProbe: true})
  assert.deepEqual(io.events, ["probe:lock"])
  assert.equal(io.workers.length, 0)
  io.finishProbe()
  await setImmediate()
  assert.deepEqual(io.events, ["probe:lock", "done:probe", "start:recover"])
  assert.equal(io.workers.length, 1)
  checkWorker(io.workers[0], "/witness-smoke.js", {recoverFollowup: "1"})
  io.workers[0].message(completed)
  await io.report({passed: true, observed, refusals, writerLockAvailableOnRestart: true}, "passed")
})

test("Accepted recovery refuses an unavailable or crossed exclusive lock probe", async () => {
  for (const probeLock of [null, {...lock, name: lock.name + "-other"}, {...lock, mode: "shared"}]) {
    const io = await loadPage("phase=recover&runId=" + runId, {probeLock})
    await io.report(error(false), "failed")
    assert.deepEqual(io.events, ["probe:lock", "done:probe", "post"])
    assert.equal(io.workers.length, 0)
  }
})

test("Accepted recovery refuses restarts, malformed finality, and private fields in public reports", async () => {
  const controls = [
    {restart: true}, marker, {...completed, passed: "true"}, {...completed, receipt: []},
    {...completed, context: "private"}, {...completed, observed: {...observed, attemptId: receipt.attemptId}},
    {...completed, observed: {...observed, height: {value: "5"}}},
    {...completed, observed: {...observed, transactionId: "g".repeat(64)}},
    {...completed, refusals: undefined}, {...completed, refusals: {...refusals, attemptId: receipt.attemptId}},
    ...Object.keys(refusals).map(name => ({...completed, refusals: {...refusals, [name]: "true"}})),
  ]
  for (const message of controls) {
    const io = await loadPage("phase=recover&runId=" + runId)
    assert.equal(io.workers.length, 1)
    io.workers[0].message(message)
    await io.report(error(true), "failed")
    assert.equal(io.workers.length, 1)
  }
})

test("Accepted page refuses invalid modes and run identities before starting workers", async () => {
  for (const query of [
    "", "phase=resume&runId=" + runId, "phase=write&runId=" + runId.toUpperCase(),
    "phase=write&runId=" + runId + "&phase=recover", "phase=recover&runId=" + runId + "&resume=1",
  ]) {
    const io = await loadPage(query)
    await io.report(error(false), "failed")
    assert.deepEqual(io.events, ["post"])
    assert.equal(io.workers.length, 0)
  }
})
