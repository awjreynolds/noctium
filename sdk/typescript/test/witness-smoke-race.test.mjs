import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import {test} from "node:test"
import {runInNewContext} from "node:vm"

const page = new URL("../../web/tests/witness-smoke.html", import.meta.url)
const script = (await readFile(page, "utf8")).match(/<script type="module">([\s\S]*?)<\/script>/)?.[1]
assert.ok(script, "expected the module script of the page")

function race(changes) {
  const location = new URL("http://localhost/witness-smoke.html?localnet&race&report")
  const workers = [], reports = []
  class Worker {
    constructor() { workers.push(this) }
    postMessage() {}
    terminate() {}
  }
  runInNewContext(script, {Worker, URL, URLSearchParams, location,
    document: {body: {dataset: {}}}, crypto: {randomUUID: () => "0"},
    indexedDB: {deleteDatabase() {}}, fetch: (_path, {body}) => reports.push(JSON.parse(body))})
  workers[0].onmessage({data: {restart: true}})
  workers[1].onmessage({data: {stage: "ready"}})
  const shared = {passed: true, receiptSha256: "r", transactionDigest: "t", privateRevision: "r1",
    casCached: 1, reloadedFromCachedReceipt: true, cachedBroadcasts: 0, cachedPrivateCommits: 0, storeRetries: 1}
  const results = {
    a: {...shared, workerId: "a", casCreated: 1, rejectionChecks: true, mismatchedReceiptRejected: true},
    b: {...shared, workerId: "b", casCreated: 0, rejectionChecks: false, mismatchedReceiptRejected: false}}
  workers[1].onmessage({data: {...results.a, ...changes.a}})
  assert.deepEqual(reports, [])
  workers[2].onmessage({data: {...results.b, ...changes.b}})
  assert.equal(reports.length, 1)
  return reports[0]
}

test("the page gives the numbers of each worker under its own name", () => {
  const report = race({a: {cachedBroadcasts: 1, storeRetries: 2}, b: {cachedPrivateCommits: 3, storeRetries: 4}})
  assert.equal(report.passed, true)
  assert.deepEqual(report.workerCounts, {
    a: {broadcasts: 1, privateCommits: 0, storeRetries: 2},
    b: {broadcasts: 0, privateCommits: 3, storeRetries: 4}})
  for (const name of ["cachedBroadcasts", "cachedPrivateCommits", "storeRetries"])
    assert.equal(name in report, false, name)
})

test("a number that one worker did not report stays absent", () => {
  assert.deepEqual(race({b: {storeRetries: undefined}}).workerCounts.b, {broadcasts: 0, privateCommits: 0})
})
