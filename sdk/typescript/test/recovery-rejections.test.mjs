// Exercise rejected provider promises, preflight errors and retries after the Lean schedules.
import assert from "node:assert/strict"
import { test } from "node:test"
import { entrypoint, integer, noResult, protocolVersions, record, recoveryTransport, SdkError } from "../dist/index.js"

const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "TypedWitness.ScalarWitness", entrypoint: "claim"}
const host = {...protocolVersions, binding, capabilities: ["recover", "read"]}
const state = record({total: integer(256n)})
const client = entrypoint(binding, {
  public: record({}), private: record({}), witnesses: {}, constructor: record({}), result: noResult, state
})
const attemptId = "e".repeat(64), transactionId = "f".repeat(64), contractAddress = "1".repeat(64)
const planSha256 = "5".repeat(64)
const receipt = {attemptId, transactionId, contractAddress,
  finalizedHeight: 7n, finalizedHash: "a".repeat(64), contractStateSha256: "b".repeat(64)}

function fixture() {
  const requests = [], reads = []
  const app = client(host, host.capabilities, recoveryTransport(state, {
    attemptId, transactionId, contractAddress, planSha256,
    recover(id, {signal}) {
      return new Promise((resolve, reject) => requests.push({id, signal, resolve, reject}))
    },
    readCell(request) {
      reads.push(request)
      return {abiVersion: protocolVersions.abiVersion, kind: "cell", value: "14"}
    }
  }))
  function start() {
    const controller = new AbortController()
    const before = requests.length
    const result = app.recover(attemptId, {signal: controller.signal})
    assert.equal(requests.length, before + 1)
    const request = requests[before]
    assert.equal(request.id, transactionId)
    assert.equal(request.signal, controller.signal)
    return {controller, result, ...request}
  }
  async function checkReads(enabled) {
    const before = reads.length
    if (!enabled) {
      await assert.rejects(app.read(), {code: "unavailable_capability"})
      assert.equal(reads.length, before)
      return
    }
    assert.deepEqual(await app.read(), {total: 14n})
    assert.deepEqual(reads.slice(before), [{abiVersion: protocolVersions.abiVersion, name: "total",
      keys: [], planSha256, stateSha256: receipt.contractStateSha256}])
  }
  async function succeed(call = start()) {
    call.resolve({...receipt})
    assert.deepEqual(await call.result, receipt)
    await checkReads(true)
  }
  return {app, requests, start, checkReads, succeed}
}

test("a rejected recovery preserves the exact provider error even when abort races rejection", async () => {
  for (const timing of ["no-abort", "abort-first", "reject-first"]) {
    for (const reason of [new Error("provider"), new SdkError("conflicted", attemptId), {failure: "host"}]) {
      const {start, succeed, checkReads} = fixture()
      await succeed()
      const call = start()
      await checkReads(false)
      const rejected = assert.rejects(call.result, error => error === reason)
      // Both actions run in one turn, before the pending await continuation.
      if (timing === "abort-first") call.controller.abort()
      call.reject(reason)
      if (timing === "reject-first") call.controller.abort()
      await rejected
      await checkReads(false)
      const changed = start()
      changed.resolve({...receipt, finalizedHeight: 8n})
      await assert.rejects(changed.result, {code: "invalid_reply"})
      await checkReads(false)
      await succeed()
    }
  }
})

test("a stale rejection preserves the provider error and leaves the newest read decision alone", async () => {
  for (const staleFirst of [true, false]) {
    const {start, succeed, checkReads} = fixture()
    const old = start(), current = start()
    if (!staleFirst) await succeed(current)
    const reason = new Error("old provider")
    const rejected = assert.rejects(old.result, error => error === reason)
    old.controller.abort()
    old.reject(reason)
    await rejected
    await checkReads(!staleFirst)
    if (staleFirst) await succeed(current)
  }
})

test("a current rejection keeps reads disabled when the superseded callback fulfills", async () => {
  for (const staleFirst of [true, false]) {
    const {start, succeed, checkReads} = fixture()
    await succeed()
    const old = start(), current = start()
    async function fulfillOld() {
      old.resolve({...receipt})
      await assert.rejects(old.result, {code: "uncertain", attemptId})
      await checkReads(false)
    }
    if (staleFirst) await fulfillOld()
    const reason = new Error("current provider")
    current.reject(reason)
    await assert.rejects(current.result, error => error === reason)
    await checkReads(false)
    if (!staleFirst) await fulfillOld()
    await succeed()
  }
})

test("a pre-aborted recovery revokes reads before dispatching a provider", async () => {
  const {app, requests, checkReads, succeed} = fixture()
  await succeed()
  const controller = new AbortController()
  controller.abort()
  await assert.rejects(app.recover(attemptId, {signal: controller.signal}), {code: "uncertain", attemptId})
  assert.equal(requests.length, 1)
  await checkReads(false)
  await succeed()
})

test("a failed latest callback keeps the original finality pinned for the next retry", async () => {
  // The schedule observes disabled reads. A later retry distinguishes a retained
  // pin from a forgotten one even when height or block changes leave state equal.
  const snapshots = [{finalizedHeight: 8n}, {finalizedHash: "c".repeat(64)}, {contractStateSha256: "d".repeat(64)}]
  const crossed = [{attemptId: "2".repeat(64)}, {transactionId: "3".repeat(64)},
    {contractAddress: "4".repeat(64)}, ...snapshots]
  async function checkRetry(staleFirst, cancelled, change, replacement) {
    // Start fresh for each alternative so one failed retry cannot mask another.
    const {start, succeed, checkReads} = fixture()
    await succeed()
    const old = start(), current = start()
    async function settleOld() {
      old.resolve({...receipt})
      await assert.rejects(old.result, {code: "uncertain", attemptId})
      await checkReads(false)
    }
    if (staleFirst) await settleOld()
    if (cancelled) current.controller.abort()
    current.resolve({...receipt, ...change})
    await assert.rejects(current.result, cancelled ? {code: "uncertain", attemptId} : {code: "invalid_reply"})
    await checkReads(false)
    if (!staleFirst) await settleOld()
    const retry = start()
    retry.resolve({...receipt, ...replacement})
    await assert.rejects(retry.result, {code: "invalid_reply"})
    await checkReads(false)
    await succeed()
  }
  // 78 retries span two orders, six invalid or seven cancelled replies and three changed snapshots.
  for (const staleFirst of [true, false]) {
    for (const cancelled of [false, true]) {
      for (const change of cancelled ? [{}, ...crossed] : crossed) {
        for (const replacement of snapshots) await checkRetry(staleFirst, cancelled, change, replacement)
      }
    }
  }
})

test("a recovery refused before dispatch supersedes an older pending success", async () => {
  for (const preAborted of [true, false]) {
    const {app, requests, start, succeed, checkReads} = fixture()
    await succeed()
    const old = start()
    const controller = new AbortController()
    if (preAborted) controller.abort()
    await assert.rejects(app.recover(preAborted ? attemptId : transactionId, {signal: controller.signal}),
      preAborted ? {code: "uncertain", attemptId} : {code: "invalid_value"})
    assert.equal(requests.length, 2)
    await checkReads(false)
    old.resolve({...receipt})
    await assert.rejects(old.result, {code: "uncertain", attemptId})
    await checkReads(false)
    await succeed()
  }
})

test("the first recovered height must be a positive uint64", async () => {
  for (const finalizedHeight of [0n, 1n << 64n]) {
    const {start, checkReads} = fixture()
    const call = start()
    call.resolve({...receipt, finalizedHeight})
    await assert.rejects(call.result, {code: "invalid_reply"})
    await checkReads(false)
  }
})
