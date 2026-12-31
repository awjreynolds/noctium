import { test } from "node:test"
import assert from "node:assert/strict"
import { getEventListeners } from "node:events"
import { setImmediate } from "node:timers/promises"
import { SdkError } from "../dist/index.js"
import { approvals, transact, transactions } from "../dist/transaction.js"
import { browserAttempt } from "../../web/transaction.mjs"
import { receiptIdentity } from "./proof/scalar-fixture.mjs"

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const contractAddress = "c".repeat(64)
const event = "Call"
const receipt = {
  height: "9007199254740993", blockHash: "d".repeat(64),
  transactionId, contractAddress, event, finalizedHeight: "9007199254740993",
  finalizedHash: "d".repeat(64), contractStateSha256: "e".repeat(64)
}
const subject = {profile, attemptId, contractAddress, event, entrypoint: "claim",
  intentSha256: "9".repeat(64), networkId: "undeployed", maxDust: "1000000"}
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
  const approve = approvals(subject, async request => {
    assert.deepEqual(Object.keys(request).sort(), ["attemptId", "capability", "contractAddress",
      "entrypoint", "event", "intentSha256", "maxDust", "networkId", "operation", "profile", "requestId"])
    count++
    return true
  })
  const request = {...subject, operation: "approval.sign.v1", capability: "wallet", requestId: "9007199254740993"}
  assert.equal(await approve({...request, privateData: "hidden"}), true)
  for (const crossed of [request, {...request, requestId: "2", profile: "other"},
    {...request, requestId: "18446744073709551616"}, {...request, requestId: "07"}])
    await assert.rejects(approve(crossed), {code: "invalid_reply"})
  assert.equal(count, 1)
  assert.equal(await approvals(subject, async () => "yes")(request), false)
})

test("funding and signing require the pending Rust attempt, address and event before approval", async () => {
  for (const operation of ["funding.native.v1", "approval.sign.v1"]) {
    for (const expected of ["Call", "Deploy"]) {
      const seen = []
      const action = {...subject, event: expected, entrypoint: expected === "Call" ? "claim" : null}
      const decide = approvals(action, async request => {
        seen.push(request)
        return true
      })
      const pending = {...action, operation, requestId: "1", capability: "wallet"}
      await assert.rejects(decide({...pending, intentSha256: undefined}), {code: "missing_intent_sha256"})
      await assert.rejects(decide({...pending, intentSha256: transactionId}), {code: "intent_sha256_mismatch"})
      for (const changed of [{attemptId: transactionId}, {contractAddress: transactionId},
        {event: expected === "Call" ? "Deploy" : "Call"}, {attemptId: undefined},
        {contractAddress: undefined}, {event: undefined}]) {
        await assert.rejects(decide({...pending, ...changed}), {code: "invalid_reply"})
      }
      assert.deepEqual(seen, [])
      assert.equal(await decide(pending), true)
      assert.deepEqual(seen, [{...action, operation, requestId: "1", capability: "wallet"}])
      assert.ok(Object.isFrozen(seen[0]))
    }
  }
})

test("browser never releases private wallet arguments for a crossed or replaced request", async () => {
  const encode = value => new TextEncoder().encode(JSON.stringify(value))
  for (const replaced of [false, true]) {
    const effects = []
    let pending = {...subject, attemptId: replaced ? attemptId : transactionId,
      abiVersion: 1, operation: "approval.sign.v1", requestId: "1", capability: "wallet", hasPrivateArguments: true}
    const client = {
      command() {},
      poll: () => encode({busy: !!pending}),
      request: () => encode(pending),
      privateRequest() { effects.push("private"); return new Uint8Array() },
      complete(id, wire) { effects.push([id, JSON.parse(new TextDecoder().decode(wire))]); pending = undefined }
    }
    const attempt = browserAttempt({...subject, client,
      async approve() {
        effects.push("approve")
        pending = {...pending, requestId: "2"}
        return true
      },
      async provider() { effects.push("provider"); throw Error("unexpected provider") }
    })
    await assert.rejects(attempt.submit(), {code: "invalid_reply"})
    assert.deepEqual(effects, replaced ? ["approve"] : [["1", {kind: "failure"}]])
  }
})

test("persist recovery identity before submit and return only acknowledged finality", async () => {
  const io = driver()
  const verified = await transact(io)
  assert.deepEqual(io.calls, ["prepare", "checkpoint", "submit", "observe", "commit"])
  assert.equal(verified.finalizedHeight, 9007199254740993n)
  assert.equal(verified.attemptId, attemptId)
})

test("only boolean true acknowledges submission, recovery, finality and private commit", async () => {
  for (const recoveredId of [undefined, transactionId]) {
    for (const command of [recoveredId ? "restore" : "submit", "observe", "commit"]) {
      const fields = ["durableAcknowledged"]
      if (command === "commit") fields.push("privateCommitted", "privateAcknowledged")
      for (const field of fields) {
        for (const value of [false, undefined, 1, "true", "false"]) {
          const io = driver({[command]: {[field]: value}})
          await assert.rejects(transact(io, recoveredId), {code: "uncertain", attemptId})
          assert.equal(io.calls.at(-1), command)
        }
      }
    }
  }
})

test("later finalized heads preserve inclusion across recovery and stay fixed through commit", async () => {
  const first = await transact(driver())
  const later = {...receipt, finalizedHeight: "9007199254740995", finalizedHash: "f".repeat(64)}
  const observe = {receipt: later}
  const restored = await transact(driver({observe, commit: {receipt: later}}), transactionId)
  assert.deepEqual(restored, first)
  for (const patch of [{height: "9007199254740994"}, {blockHash: attemptId},
    {finalizedHeight: "9007199254740996"}, {finalizedHash: attemptId}]) {
    const commit = {receipt: {...later, ...patch}}
    await assert.rejects(transact(driver({observe, commit}), transactionId), {code: "uncertain", attemptId})
  }
  for (const patch of [{height: undefined}, {height: "0"}, {height: "01"}, {height: "9007199254740996"},
    {blockHash: undefined}, {blockHash: later.finalizedHash}, {height: later.finalizedHeight},
    {finalizedHash: "f".repeat(63)}, {contractStateSha256: "e".repeat(63)},
    {finalizedHeight: "18446744073709551616"}, {finalizedHeight: "00"}]) {
    const io = driver({observe: {receipt: {...later, ...patch}}})
    await assert.rejects(transact(io, transactionId), {code: "uncertain", attemptId})
    assert.equal(io.calls.includes("commit"), false)
  }
})

test("an attempt with no receipt is observed again and never committed", async () => {
  for (const recoveredId of [undefined, transactionId]) {
    for (const phase of ["Submitted", "Uncertain"]) {
      const io = driver()
      const step = io.step
      let waits = 0
      io.wait = async () => { waits++ }
      io.step = async command => {
        const status = await step(command)
        return command === "observe" && !waits ? {...status, phase, receipt: undefined} : status
      }
      const phases = []
      const result = await transact(io, recoveredId, {onProgress: event => {
        // Acceptance names a finalized receipt, so the first observation cannot report it.
        if (event.phase === "Accepted") assert.equal(waits, 1)
        phases.push(event.phase)
      }})
      assert.equal(result.transactionId, transactionId)
      assert.deepEqual(io.calls.slice(-3), ["observe", "observe", "commit"])
      assert.deepEqual(phases.slice(-2), ["Accepted", "Committed"])
    }
  }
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

test("a recorded partial acceptance says that the guaranteed part applied", async () => {
  const partial = {phase: "PartiallyAccepted", receipt: {...receipt, outcome: "partialSuccess", segments: {0: true, 1: false}}}
  for (const recoveredId of [undefined, transactionId]) {
    for (const command of recoveredId ? ["restore", "observe"] : ["observe"]) {
      const io = driver({[command]: partial}), phases = []
      await assert.rejects(transact(io, recoveredId, {onProgress: ({phase}) => { phases.push(phase) }}),
        {code: "failed_in_part", attemptId, guaranteedPartApplied: true})
      assert.equal(io.calls.at(-1), command)
      assert.ok(!phases.includes("Accepted"))
      for (const durableAcknowledged of [false, 1, "true", undefined]) {
        const missing = driver({[command]: {...partial, durableAcknowledged}})
        await assert.rejects(transact(missing, recoveredId), {code: "uncertain", attemptId})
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

test("aborting prepared progress cancels before the recovery checkpoint or broadcast", async () => {
  const io = driver()
  const controller = new AbortController()
  await assert.rejects(transact(io, undefined, {
    signal: controller.signal,
    async onProgress() { await Promise.resolve(); controller.abort() }
  }), {code: "cancelled", attemptId: undefined})
  assert.deepEqual(io.calls, ["prepare", "cancel"])
})

test("settled progress releases its listener after success or failure without an abort", async () => {
  for (const fail of [false, true]) {
    const {signal} = new AbortController()
    const result = transact(driver(), undefined, {
      signal,
      async onProgress() {
        if (fail) throw new Error("private callback detail")
      }
    })
    if (fail) await assert.rejects(result, {code: "provider_failed"})
    else assert.equal((await result).transactionId, transactionId)
    assert.equal(getEventListeners(signal, "abort").length, 0)
  }
})

test("abort releases held progress without waiting for a late reply", {timeout: 5000}, async () => {
  for (const recoveredId of [undefined, transactionId]) {
    const phases = recoveredId ? ["Accepted", "Committed"] : ["Prepared", "Submitted", "Accepted", "Committed"]
    for (const at of phases) {
      for (const settle of ["resolve", "reject"]) {
        const io = driver()
        const controller = new AbortController()
        const started = Promise.withResolvers()
        const held = Promise.withResolvers()
        const seen = []
        const result = transact(io, recoveredId, {
          signal: controller.signal,
          onProgress({phase}) {
            seen.push(phase)
            if (phase === at) {
              started.resolve()
              return held.promise
            }
          }
        })
        await started.promise
        assert.equal(getEventListeners(controller.signal, "abort").length, 1)
        controller.abort()
        await assert.rejects(result, at === "Prepared"
          ? {code: "cancelled", attemptId: undefined} : {code: "uncertain", attemptId})
        const expected = recoveredId ? ["restore"] :
          at === "Prepared" ? ["prepare", "cancel"] : ["prepare", "checkpoint", "submit"]
        if (at === "Accepted" || at === "Committed") expected.push("observe")
        if (at === "Committed") expected.push("commit")
        assert.deepEqual(io.calls, expected)
        assert.equal(getEventListeners(controller.signal, "abort").length, 0)
        held[settle](new Error("private callback detail"))
        await setImmediate()
        assert.deepEqual(io.calls, expected)
        assert.deepEqual(seen, phases.slice(0, phases.indexOf(at) + 1))
      }
    }
  }
})

test("prepared cancellation requires a matching durable native acknowledgement", async () => {
  const failed = {status: "step_error", phase: "Cancelled", durableAcknowledged: false}
  for (const cancel of [{phase: "Prepared"}, {phase: "Rejected"}, {phase: "Conflicted"},
    {status: "step_error"}, {attemptId: transactionId}, {transactionId: attemptId},
    {contractAddress: "other"}, {profile: "other"}, {event: "Deploy"}, {abiVersion: 2},
    {...failed, transactionId: attemptId}, {...failed, phase: "Prepared"},
    ...[false, undefined, 1, "true", "false"].map(durableAcknowledged => ({durableAcknowledged}))]) {
    const io = driver({cancel})
    const controller = new AbortController()
    await assert.rejects(transact(io, undefined, {
      signal: controller.signal, onProgress() { controller.abort() }
    }), {code: "provider_failed", message: "provider_failed", attemptId: undefined})
    assert.deepEqual(io.calls, ["prepare", "cancel"])
  }
})

test("a cancellation callback error cannot substitute for durable cancellation", async () => {
  const io = driver()
  const step = io.step
  io.step = async command => {
    const status = await step(command)
    if (command === "cancel") throw new SdkError("cancelled", attemptId)
    return status
  }
  const controller = new AbortController()
  await assert.rejects(transact(io, undefined, {
    signal: controller.signal, onProgress() { controller.abort() }
  }), {code: "provider_failed", message: "provider_failed", attemptId: undefined})
  assert.deepEqual(io.calls, ["prepare", "cancel"])
})

test("a failed cancellation write retries persistence once without broadcasting", async () => {
  const failed = {status: "step_error", phase: "Cancelled", durableAcknowledged: false}
  for (const [retry, code] of [[{}, "cancelled"], [failed, "provider_failed"],
    [{transactionId: attemptId}, "provider_failed"], [{durableAcknowledged: "true"}, "provider_failed"]]) {
    const io = driver()
    const controller = new AbortController()
    io.checkpoint = async () => { io.calls.push("checkpoint"); controller.abort() }
    const step = io.step
    let first = true
    io.step = async command => {
      const status = await step(command)
      if (command !== "cancel") return status
      const patch = first ? failed : retry
      first = false
      return {...status, ...patch}
    }
    await assert.rejects(transact(io, undefined, {signal: controller.signal}), {code, message: code})
    assert.deepEqual(io.calls, ["prepare", "checkpoint", "cancel", "cancel"])
  }
})

test("aborting observation or progress stops before commit and leaves late commits recoverable", async () => {
  for (const recoveredId of [undefined, transactionId]) {
    for (const at of ["observe", "Accepted", "commit", "Committed"]) {
      const controller = new AbortController()
      const io = driver()
      const step = io.step
      io.step = async command => {
        const status = await step(command)
        if (command === at) controller.abort()
        return status
      }
      const phases = []
      await assert.rejects(transact(io, recoveredId, {
        signal: controller.signal,
        async onProgress({phase}) {
          phases.push(phase)
          await Promise.resolve()
          if (phase === at) controller.abort()
        }
      }), {code: "uncertain", attemptId})
      const committed = at === "commit" || at === "Committed"
      const prefix = recoveredId ? ["restore"] : ["prepare", "checkpoint", "submit"]
      assert.deepEqual(io.calls, [...prefix, "observe", ...(committed ? ["commit"] : [])])
      assert.equal(phases.includes("Accepted"), at !== "observe")
      assert.equal(phases.includes("Committed"), at === "Committed")

      const retry = driver(committed ? {restore: {phase: "Committed"}, observe: {phase: "Committed"}} : {})
      const result = await transact(retry, transactionId)
      assert.equal(result.attemptId, attemptId)
      assert.equal(result.transactionId, transactionId)
      assert.deepEqual(retry.calls, ["restore", "observe", "commit"])
    }
  }
})

test("an abort just after accepted progress settles still stops before commit", async () => {
  for (const recoveredId of [undefined, transactionId]) {
    const controller = new AbortController()
    const {signal} = controller
    let accepted = false
    const io = driver()
    await assert.rejects(transact(io, recoveredId, {
      signal: {
        get aborted() { return signal.aborted },
        addEventListener(...args) { signal.addEventListener(...args) },
        // The driver releases its listener once the callback settles. Abort in that gap.
        removeEventListener(...args) {
          signal.removeEventListener(...args)
          if (accepted) controller.abort()
        }
      },
      onProgress({phase}) { accepted = phase === "Accepted" }
    }), {code: "uncertain", attemptId})
    assert.equal(accepted, true)
    assert.equal(io.calls.at(-1), "observe")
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

test("first recovery requires a positive uint64 inclusion height before unlocking reads", async () => {
  for (const finalizedHeight of [-1n, 0n, 1n << 64n]) {
    const invalid = {...finalized, finalizedHeight}
    const transport = await recoveryFixture(async () => invalid)
    await assert.rejects(transport.recover(attemptId), {code: "invalid_reply"})
    await assert.rejects(transport.read(), {code: "unavailable_capability"})
    assert.throws(() => receiptIdentity(invalid), /invalid receipt identity/)
  }
  for (const finalizedHeight of [1n, (1n << 64n) - 1n]) {
    const valid = {...finalized, finalizedHeight}
    const transport = await recoveryFixture(async () => valid)
    assert.deepEqual(await transport.recover(attemptId), valid)
    assert.equal(JSON.parse(receiptIdentity(valid))[3], String(finalizedHeight))
  }
})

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

test("submit holds the transaction until completion and then releases recovery", async () => {
  const host = driver()
  const attempt = transactions(host)
  const first = attempt.submit()
  await assert.rejects(attempt.submit(), {code: "transaction_busy"})
  await assert.rejects(attempt.recover(transactionId), {code: "transaction_busy"})
  await first
  assert.deepEqual(host.calls, ["prepare", "checkpoint", "submit", "observe", "commit"])
  await attempt.recover(transactionId)
  assert.deepEqual(host.calls.slice(5), ["restore", "observe", "commit"])
})

test("abort stops a pending checkpoint and cancels before submission", {timeout: 1000}, async () => {
  const io = driver()
  const controller = new AbortController()
  io.checkpoint = async () => {
    io.calls.push("checkpoint")
    queueMicrotask(() => controller.abort())
    return new Promise(() => {})
  }
  await assert.rejects(transact(io, undefined, {signal: controller.signal}), {code: "cancelled"})
  assert.deepEqual(io.calls, ["prepare", "checkpoint", "cancel"])
  assert.equal(getEventListeners(controller.signal, "abort").length, 0)
})

test("abort stops the wait between observations", {timeout: 1000}, async () => {
  const io = driver({observe: {phase: "Submitted", receipt: undefined}})
  const controller = new AbortController()
  io.wait = () => {
    queueMicrotask(() => controller.abort())
    return new Promise(() => {})
  }
  await assert.rejects(transact(io, transactionId, {signal: controller.signal}), {code: "uncertain", attemptId})
  assert.deepEqual(io.calls, ["restore", "observe"])
})
