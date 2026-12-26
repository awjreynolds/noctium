// Execute the recovery code emitted for Chrome with controlled storage responses.
import assert from "node:assert/strict"
const check = assert.ok
const scalarFixture = {hostContext: {namespace: "private"}}
const identity = {attemptId: "second", transactionId: "tx2", baseRevision: "r1", contractAddress: "addr"}
const decode = () => ({identity, entries: []})
const loadDeployment = () => ({deploymentAttemptId: "deploy", deployment: {contractAddress: "addr", transactionId: "tx0"}})
const committedAttempts = () => []
const committedJournal = async (journal, ids, namespace, revision, total) => {
  assert.equal(revision, 2n)
  assert.equal(total, "18")
  return JSON.stringify(journal.casCounts)
}
const followupRecord = () => ({revision: 7n, digest: "original", bytes: new Uint8Array(1)})
const asset = () => new Uint8Array(1)
const restoreRetainedTarget = () => ({free() {}})
const checkReobservation = () => {}
const checkTransactionCheckpoint = () => {}
const receiptIdentity = receipt => receipt
const binding = {}
const refusals = {staleStateRefused: true}
const checkRefusedAttempts = ({record, durable}) => {
  assert.equal(record.attemptId, "first")
  assert.equal(typeof durable, "function")
  return refusals
}
let failure
async function recoverFollowupAttempt({journal, pending}) {
  if (pending) {
    if (journal.fault !== "uncached") journal.casCounts.cached++
    if (journal.fault === "duplicate") journal.casCounts.created++
    if (journal.fault === "changed") journal.state.values["cache/last"].value = "19"
  } else if (journal.fault === "terminal") journal.casCounts.cached++
  return {receipt: "same"}
}
async function recover(fault) {
  const journal = {
    fault, casCounts: {created: 0, cached: 0},
    state: {revision: 2n, values: {"cache/last": {value: "18"}}},
    read(key) {
      if (key === "checkpoint") return {attemptId: "first", transactionId: "tx1"}
      if (key === "followup") return {...identity, event: "Call", context: new Uint8Array(1)}
      if (key === "state/private") return this.state
      assert.equal(key, "cas/second")
      if (fault === "missing") return undefined
      const saved = {...identity}
      if (fault === "crossed") saved.contractAddress = "other"
      return {identity: saved, revision: "r2", committed: fault !== "conflict"}
    },
  }
  return recoverFollowup({}, journal, true)
}
const recovered = await recover()
assert.equal(recovered.receipt, "same")
assert.equal(recovered.refusals, refusals)
assert.equal(failure, "browser_followup_failed")
for (const fault of ["missing", "crossed", "conflict", "changed"])
  await assert.rejects(recover(fault), /wrong durable follow-up exchange/, fault)
for (const fault of ["uncached", "duplicate"])
  await assert.rejects(recover(fault), /follow-up recovery changed an earlier commit/, fault)
await assert.rejects(recover("terminal"), /follow-up reload changed the committed result/)

// A real receipt must already exist when the worker signals. Never answer the adapter.
const casOperation = "private_state.compare_exchange.v1"
const second = {transactionId: "tx2"}
let signal, events, accepted, store
const Journal = {open: () => store}
const postMessage = message => {
  events.push("marker")
  signal(message)
}
const navigator = {locks: {request: (name, options, callback) => callback({name, ...options})}}
async function recoverFollowupForWriter(_, journal) {
  await journal.reply({operation: casOperation})
  events.push("returned")
}
async function write(fault) {
  events = []
  const marker = new Promise(resolve => { signal = resolve })
  accepted = {revision: 7n, digest: "original"}
  store = {
    casCounts: {created: 0, cached: 0},
    async reply() {
      await Promise.resolve()
      events.push("write")
      this.casCounts[fault === "cached" ? "cached" : "created"]++
      return {kind: "cas", committed: true, revision: "r2", identity}
    },
    read(key) {
      if (key === "cas/second") return {committed: true, revision: "r2", identity}
      if (key === "state/private") return {revision: 2n, values: {"cache/last": {value: "18"}}}
    },
    close() { events.push("closed") },
  }
  const result = parkExchanged("test", {}, second, "second", fault === "revision" ? {...accepted, revision: 6n} : accepted)
  const message = await Promise.race([marker, result])
  await new Promise(resolve => setImmediate(resolve))
  assert.equal(message.stage, "durableExchanged")
  assert.deepEqual(events, ["write", "marker"])
}
await write()
for (const fault of ["cached", "revision"])
  await assert.rejects(write(fault), /wrong unacknowledged exchange/, fault)
