import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {readFile} from "node:fs/promises"
import {setImmediate} from "node:timers/promises"
import {test} from "node:test"
import {runInNewContext} from "node:vm"

const fragment = new URL("./park-accepted.mjs", import.meta.url)
const pristine = new URL("../../web/tests/transaction-replay.mjs", import.meta.url)
const worker = await readFile(pristine, "utf8")
const kickoff = "run().then(post => postMessage(post), () => postMessage({passed: false, error: failure}))"
assert.ok(worker.trimEnd().endsWith(kickoff))
const declarations = worker.slice(0, worker.lastIndexOf(kickoff)).replace(/^import .*$/gm, "")
const source = declarations + "\n" + await readFile(fragment, "utf8") + "\nparkAccepted"

const runId = "1".repeat(32)
const digest = letter => letter.repeat(64)
const [deployId, callId, followupId, deployTx, callTx, followupTx, contractAddress] =
  "abcdef0".split("").map(digest)
const followupKey = "attempt/" + followupId
const casKey = "cas/" + followupId
const stateKey = "state/noctium"
const lockName = "noctium-accepted-" + runId
const privateData = "fixture-only private journal value"
const encode = data => new TextEncoder().encode(JSON.stringify(data))
const sha256 = bytes => createHash("sha256").update(bytes).digest("hex")

function finality(event, transactionId, height) {
  const blockHash = digest(String(height))
  return {event, transactionId, contractAddress, height: String(height), blockHash,
    finalizedHeight: String(height), finalizedHash: blockHash, extrinsicHash: digest(String(height + 3)),
    extrinsicIndex: 0, contractStateSha256: digest("4")}
}
const deployment = finality("Deploy", deployTx, 2)
const call = finality("Call", callTx, 3)
const followup = finality("Call", followupTx, 4)
const manifestSha256 = digest("7")
const planSha256 = digest("8")
const report = {
  passed: true, manifestSha256, planSha256,
  committedProgressInterrupted: true, stagedWitnessCancelled: true, stagedWitnessRefused: true,
  signingRefused: true,
  acknowledgedHead: null, observedHead: call.finalizedHeight, finalizedHeight: call.height,
  digest: call.contractStateSha256, finality: {deployment, call},
  recovered: true, recoveredTargetReused: true, privateCommits: 1,
  staleRejected: true, stalePrivateRevisionRejected: true, staleJournalRevisionRejected: true,
  lostInitialPersistAcknowledgementRecovered: true, lostPrivateCommitAcknowledgementRecovered: true,
  dropAck: true,
}

function record(attemptId, transactionId, phase, baseRevision) {
  const identity = {attemptId, transactionId, baseRevision, journalDigest: digest("5")}
  const cas = phase === "Accepted" ? null : {identity, revision: "r1", committed: true}
  const bytes = encode({phase, identity, journal: [...encode(privateData)], cas})
  return {phase, revision: phase === "Accepted" ? 3n : 6n, body: digest("6"), digest: sha256(bytes), bytes}
}

function fixture(mutate, heldLock = {name: lockName, mode: "exclusive"}) {
  const checkpoint = (attemptId, receipt, extra = {}) => ({
    attemptId, transactionId: receipt.transactionId, contractAddress, event: receipt.event,
    context: encode(privateData), ...extra,
  })
  const entries = new Map([
    ["deployment", checkpoint(deployId, deployment)],
    ["checkpoint", checkpoint(callId, call, {deployment})],
    ["followup", checkpoint(followupId, followup)],
    ["attempt/" + deployId, record(deployId, deployTx, "Committed", "r0")],
    ["attempt/" + callId, record(callId, callTx, "Committed", "r0")],
    ["cas/" + deployId, {identity: {attemptId: deployId, transactionId: deployTx}, committed: true}],
    ["cas/" + callId, {identity: {attemptId: callId, transactionId: callTx}, committed: true}],
    [followupKey, record(followupId, followupTx, "Accepted", "r1")],
    [stateKey, {revision: 1n, values: {"cache/last": {value: "14"}}}],
  ])
  const resumed = {followup: {attemptId: followupId, receipt: {...followup}}, report: structuredClone(report)}
  mutate?.(entries, resumed)
  const events = []
  const copies = []
  const lockRequested = Promise.withResolvers()
  const lockAvailable = Promise.withResolvers()
  const message = Promise.withResolvers()
  const journal = {
    casCounts: {created: 0, cached: 0},
    async read(key) {
      events.push("read " + key)
      const copy = structuredClone(entries.get(key))
      if (copy?.context) copies.push(copy.context)
      if (copy?.bytes) copies.push(copy.bytes)
      return copy
    },
    close() { events.push("journal closed") },
  }
  const parkAccepted = runInNewContext(source, {
    Journal: {async open(id) { assert.equal(id, runId); events.push("journal opened"); return journal }},
    scalarFixture: {trustedManifestSha256: manifestSha256, hostContext: {namespace: "noctium"}},
    planSha256,
    navigator: {locks: {async request(name, options, hold) {
      assert.equal(name, lockName)
      assert.equal(options.mode, "exclusive")
      events.push("lock requested")
      lockRequested.resolve()
      await lockAvailable.promise
      events.push("lock acquired")
      try { return await hold(heldLock) }
      finally { events.push("lock released") }
    }}},
    postMessage(value) { events.push("posted"); message.resolve(structuredClone(value)) },
    Uint8Array, TextEncoder, TextDecoder, crypto: globalThis.crypto,
  }, {filename: fragment.pathname})
  const result = parkAccepted(resumed, runId)
  const settled = result.then(
    value => { events.push("returned"); return {value} },
    error => { events.push("rejected"); return {error} },
  )
  return {events, copies, lockRequested: lockRequested.promise,
    acquireLock: lockAvailable.resolve, message: message.promise, settled}
}

test("holds the writer lock after durable Accepted with no follow-up CAS", {timeout: 5000}, async () => {
  const run = fixture()
  const ready = await Promise.race([
    run.lockRequested.then(() => "ready"),
    run.settled,
  ])
  assert.equal(ready, "ready", ready.error?.message)
  await setImmediate()
  assert.equal(run.events.at(-1), "lock requested")
  assert.ok(!run.events.includes("posted"))
  for (const key of ["checkpoint", "followup", followupKey, casKey, stateKey])
    assert.ok(run.events.includes("read " + key), key)
  assert.equal(run.events.at(-2), "journal closed")
  assert.ok(run.copies.every(bytes => bytes.every(byte => byte === 0)))

  run.acquireLock()
  const marker = await Promise.race([run.message, run.settled])
  assert.deepEqual(marker, {stage: "durableAccepted", first: report, second: followup})
  assert.ok(!JSON.stringify(marker).includes(privateData))
  await setImmediate()
  assert.deepEqual(run.events.slice(-2), ["lock acquired", "posted"])
})

const faults = [
  ["missing follow-up checkpoint", entries => entries.delete("followup")],
  ["crossed follow-up checkpoint", entries => { entries.get("followup").transactionId = callTx }],
  ["crossed follow-up attempt ID", entries => { entries.get("followup").attemptId = digest("9") }],
  ["missing durable Accepted row", entries => entries.delete(followupKey)],
  ["wrong durable phase", entries => { entries.get(followupKey).phase = "Submitted" }],
  ["invalid durable revision", entries => { entries.get(followupKey).revision = 0n }],
  ["changed durable row digest", entries => { entries.get(followupKey).digest = digest("9") }],
  ["crossed durable row identity", entries => {
    entries.set(followupKey, record(followupId, callTx, "Accepted", "r1"))
  }],
  ["crossed earlier CAS identity", entries => { entries.get("cas/" + callId).identity.transactionId = followupTx }],
  ["early follow-up CAS", entries => { entries.set(casKey, {committed: true}) }],
  ["advanced private state", entries => { entries.get(stateKey).revision = 2n }],
  ["changed private total", entries => { entries.get(stateKey).values["cache/last"].value = "18" }],
  ["crossed finalized follow-up", (_entries, resumed) => { resumed.followup.receipt.transactionId = callTx }],
  ["crossed finalized first call", (_entries, resumed) => { resumed.report.finality.call.transactionId = followupTx }],
  ["missing signing refusal", (_entries, resumed) => { delete resumed.report.signingRefused }],
  ["private field in report", (_entries, resumed) => { resumed.report.privateContext = privateData }],
  ["private field in follow-up receipt", (_entries, resumed) => { resumed.followup.receipt.context = privateData }],
]

for (const [name, fault] of faults) {
  test(`rejects ${name} without a public marker`, {timeout: 5000}, async () => {
    const run = fixture(fault)
    run.acquireLock()
    const outcome = await Promise.race([run.settled, run.message])
    assert.ok(outcome.error, "expected rejection before the public marker")
    assert.ok(!run.events.includes("posted"))
    assert.ok(run.copies.every(bytes => bytes.every(byte => byte === 0)))
  })
}

test("requires the requested exclusive lock before posting Accepted", {timeout: 5000}, async () => {
  for (const held of [null, {name: lockName, mode: "shared"}, {name: lockName + "-other", mode: "exclusive"}]) {
    const run = fixture(undefined, held)
    run.acquireLock()
    const outcome = await Promise.race([run.settled, run.message])
    assert.ok(outcome.error, "expected rejection before the public marker")
    assert.ok(!run.events.includes("posted"))
  }
})
