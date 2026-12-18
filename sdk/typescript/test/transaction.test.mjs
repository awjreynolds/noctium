import { test } from "node:test"
import assert from "node:assert/strict"
import { SdkError } from "../dist/index.js"
import { approvals, transact } from "../dist/transaction.js"

const profile = "midnight-ledger-9-zkir-3.2.1"
const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const contractAddress = "c".repeat(64)
const event = "Call"
const receipt = {
  transactionId, contractAddress, event, finalizedHeight: "9007199254740993",
  finalizedHash: "d".repeat(64), contractStateSha256: "e".repeat(64)
}
function driver(overrides = {}) {
  const calls = []
  return {
    calls, profile, attemptId, event, contractAddress,
    async checkpoint(id) { calls.push("checkpoint"); assert.equal(id, transactionId) },
    async wait() { assert.fail("unexpected poll") },
    async step(command) {
      calls.push(command)
      const phase = {prepare: "Prepared", submit: "Submitted", restore: "Uncertain",
        observe: "AwaitingCas", commit: "Committed", cancel: "Cancelled"}[command]
      return {
        profile, attemptId, transactionId, event, contractAddress, phase,
        abiVersion: 1, status: "step_done", durableAcknowledged: true,
        ...(["observe", "commit"].includes(command) && {receipt}),
        ...(command === "commit" && {privateCommitted: true, privateAcknowledged: true}),
        ...overrides[command]
      }
    }
  }
}

test("approval binds one Rust request and rejects replay or crossed profile", async () => {
  let count = 0
  const approve = approvals(profile, attemptId, async request => {
    assert.deepEqual(Object.keys(request).sort(), ["attemptId", "capability", "operation", "profile", "requestId"])
    count++
    return true
  })
  const request = {operation: "approval.sign.v1", capability: "wallet", profile, requestId: "9007199254740993"}
  assert.equal(await approve({...request, privateData: "hidden"}), true)
  for (const crossed of [request, {...request, requestId: "2", profile: "other"},
    {...request, requestId: "18446744073709551616"}, {...request, requestId: "07"}])
    await assert.rejects(approve(crossed), {code: "invalid_reply"})
  assert.equal(count, 1)
  assert.equal(await approvals(profile, attemptId, async () => "yes")(request), false)
})

test("persist recovery identity before submit and return only acknowledged finality", async () => {
  const io = driver()
  const verified = await transact(io)
  assert.deepEqual(io.calls, ["prepare", "checkpoint", "submit", "observe", "commit"])
  assert.equal(verified.finalizedHeight, 9007199254740993n)
  assert.equal(verified.attemptId, attemptId)
  for (const commit of [{privateAcknowledged: false}, {privateCommitted: false}, {durableAcknowledged: false}])
    await assert.rejects(transact(driver({commit})), {code: "uncertain", attemptId})
})

test("lost acknowledgement reloads and observes without a second submit", async () => {
  const io = driver({submit: {phase: "Uncertain"}})
  await assert.rejects(transact(io), {code: "uncertain", attemptId})
  assert.deepEqual(io.calls, ["prepare", "checkpoint", "submit"])
  const fresh = driver()
  assert.equal((await transact(fresh, transactionId)).transactionId, transactionId)
  assert.deepEqual(fresh.calls, ["restore", "observe", "commit"])
})

test("crossed identities and partial receipts never reach private commit", async () => {
  for (const observe of [{attemptId: "0".repeat(64)}, {durableAcknowledged: false},
    {receipt: {...receipt, transactionId: "0".repeat(64)}}, {receipt: {...receipt, outcome: "partialSuccess"}},
    {receipt: {...receipt, contractAddress: "other"}}, {phase: "Submitted"}]) {
    const io = driver({observe})
    await assert.rejects(transact(io), {code: "uncertain", attemptId})
    assert.equal(io.calls.includes("commit"), false)
  }
})

test("an inconsistent commit reply leaves the exposed attempt uncertain", async () => {
  for (const recoveredId of [undefined, transactionId]) {
    for (const changed of [undefined, {...receipt, finalizedHeight: "9007199254740992"},
      {...receipt, finalizedHash: attemptId}, {...receipt, contractStateSha256: attemptId},
      {...receipt, transactionId: attemptId}, {...receipt, contractAddress: "other"},
      {...receipt, event: "Deploy"}, {...receipt, outcome: "partialSuccess"}]) {
      const io = driver({commit: {receipt: changed}})
      const phases = []
      await assert.rejects(transact(io, recoveredId, {onProgress: progress => phases.push(progress.phase)}),
        {code: "uncertain", attemptId})
      assert.deepEqual(io.calls, recoveredId ? ["restore", "observe", "commit"] :
        ["prepare", "checkpoint", "submit", "observe", "commit"])
      assert.deepEqual(phases, recoveredId ? ["Accepted"] : ["Prepared", "Submitted", "Accepted"])
    }
  }
})

test("terminal native decisions stay distinct from uncertain finality", async () => {
  for (const phase of ["Conflicted", "Rejected"]) {
    for (const command of ["restore", "observe", "commit"]) {
      const io = driver({[command]: {phase}})
      await assert.rejects(transact(io, transactionId), {code: phase.toLowerCase(), attemptId})
      assert.equal(io.calls.at(-1), command)
      for (const durableAcknowledged of [false, 1, "true", undefined]) {
        const missing = driver({[command]: {phase, durableAcknowledged}})
        await assert.rejects(transact(missing, transactionId), {code: "uncertain", attemptId})
        assert.equal(missing.calls.at(-1), command)
      }
    }
  }
})

test("callback errors cannot report a native terminal outcome", async () => {
  for (const code of ["conflicted", "rejected"]) {
    const fail = () => { throw new SdkError(code, attemptId) }
    for (const phase of ["Prepared", "Submitted", "Accepted", "Committed"]) {
      const io = driver()
      const options = {onProgress: event => { if (event.phase === phase) fail() }}
      await assert.rejects(transact(io, undefined, options), phase === "Prepared"
        ? {code: "provider_failed"} : {code: "uncertain", attemptId})
      if (phase === "Prepared") assert.deepEqual(io.calls, ["prepare", "cancel"])
    }
    const io = driver()
    io.step = fail
    await assert.rejects(transact(io, transactionId), {code: "uncertain", attemptId})
    io.step = () => { throw undefined }
    await assert.rejects(transact(io, transactionId), {code: "uncertain", attemptId})
  }
})

test("async progress failures settle before the next transaction step", async () => {
  for (const [at, last] of [["Prepared", "cancel"], ["Submitted", "submit"],
    ["Accepted", "observe"], ["Committed", "commit"]]) {
    const io = driver()
    const onProgress = async ({phase}) => {
      await Promise.resolve()
      if (phase === at) throw new Error("private callback detail")
    }
    const code = at === "Prepared" ? "provider_failed" : "uncertain"
    await assert.rejects(transact(io, undefined, {onProgress}), {code, message: code})
    assert.equal(io.calls.at(-1), last)
    if (at === "Prepared") assert.deepEqual(io.calls, ["prepare", "cancel"])
  }
})

test("a failed checkpoint cancels before broadcast and redacts provider details", async () => {
  const io = driver()
  for (const error of [Error("private state"), new SdkError("signing_refused"),
    new SdkError("cancelled"), new SdkError("invalid_reply")]) {
    io.calls.length = 0
    io.checkpoint = async () => { throw error }
    await assert.rejects(transact(io), {code: "provider_failed", message: "provider_failed"})
    assert.deepEqual(io.calls, ["prepare", "cancel"])
  }
})

test("receipt reads require matching recovery and reject malformed cells", async () => {
  const { record, integer, recoveryTransport } = await import("../dist/index.js")
  let crossed = false
  let count = 0
  const source = {
    attemptId, transactionId, contractAddress, planSha256: "f".repeat(64),
    async recover() { return {...receipt, finalizedHeight: 8n, attemptId: crossed ? transactionId : attemptId} },
    readCell() { count++; return {abiVersion: 2, kind: "cell", value: "1"} }
  }
  const state = record({amount: integer(256n)})
  assert.throws(() => recoveryTransport(state, {...source, planSha256: ""}), {code: "invalid_value"})
  const transport = recoveryTransport(state, source)
  await assert.rejects(transport.read(), {code: "unavailable_capability"})
  await assert.rejects(transport.recover(transactionId), {code: "invalid_value"})
  await transport.recover(attemptId)
  await assert.rejects(transport.read(), {code: "invalid_reply"})
  crossed = true
  await assert.rejects(transport.recover(attemptId), {code: "invalid_reply"})
  await assert.rejects(transport.read(), {code: "unavailable_capability"})
  assert.equal(count, 1)
})

async function recoveryFixture(recover) {
  const {record, integer, recoveryTransport} = await import("../dist/index.js")
  return recoveryTransport(record({amount: integer(256n)}), {
    attemptId, transactionId, contractAddress, planSha256: "f".repeat(64), recover,
    readCell() { return {abiVersion: 1, kind: "cell", value: "14"} }
  })
}
const finalized = {attemptId, transactionId, contractAddress, finalizedHeight: 8n,
  finalizedHash: receipt.finalizedHash, contractStateSha256: receipt.contractStateSha256}

test("a delayed completion cannot reopen reads after a newer failed recovery", async () => {
  const delayed = Promise.withResolvers()
  let count = 0
  const transport = await recoveryFixture(async () =>
    ++count === 1 ? delayed.promise : {...finalized, transactionId: attemptId})
  const older = transport.recover(attemptId)
  await assert.rejects(transport.recover(attemptId), {code: "invalid_reply"})
  delayed.resolve(finalized)
  await assert.rejects(older, {code: "uncertain", attemptId})
  await assert.rejects(transport.read(), {code: "unavailable_capability"})
})

test("recovery rejects crossed addresses and changing finalized state", async () => {
  for (const patch of [{contractAddress: attemptId}, {contractStateSha256: attemptId},
    {finalizedHeight: 9n}, {finalizedHash: transactionId}]) {
    let current = {...finalized}
    const transport = await recoveryFixture(async () => current)
    const first = await transport.recover(attemptId)
    Object.assign(current, patch)
    await assert.rejects(transport.recover(attemptId), {code: "invalid_reply"})
    assert.deepEqual(first, finalized)
    await assert.rejects(transport.read(), {code: "unavailable_capability"})
  }
  const other = await recoveryFixture(async () => ({...finalized, contractAddress: attemptId}))
  await assert.rejects(other.recover(attemptId), {code: "invalid_reply"})
})

test("abort during recovery suppresses late success and keeps the attempt recoverable", async () => {
  const controller = new AbortController()
  const transport = await recoveryFixture(async () => { controller.abort(); return finalized })
  await assert.rejects(transport.recover(attemptId, {signal: controller.signal}), {code: "uncertain", attemptId})
  await assert.rejects(transport.read(), {code: "unavailable_capability"})
  assert.deepEqual(await transport.recover(attemptId), finalized)
})
