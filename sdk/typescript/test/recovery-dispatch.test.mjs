import assert from "node:assert/strict"
import { once } from "node:events"
import { test } from "node:test"
import { isMainThread, parentPort, Worker } from "node:worker_threads"

// Both the source tree and the installed SDK place host adapters beside typescript/.
const root = new URL("../../", import.meta.resolve("@noctium/sdk"))
const identity = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", attemptId: "a".repeat(64),
  contractAddress: "b".repeat(64), event: "Call"}
const transactionId = "c".repeat(64)
const wire = value => Buffer.from(JSON.stringify(value))

async function uncertainSubmit(adapter) {
  const commands = []
  let status
  const client = {
    command(name) {
      commands.push(name)
      if (commands.length > 2) throw Error("Attempt already prepared")
      status = wire({...identity, abiVersion: 1, transactionId, status: "step_done",
        phase: name === "prepare" ? "Prepared" : "Uncertain", durableAcknowledged: true})
      return status
    },
    poll: () => status,
    request: () => Buffer.alloc(0),
    recoveryContext: () => Buffer.alloc(0)
  }
  const attempt = adapter({...identity, client, checkpoint() {}})
  for (let i = 0; i < 2; i++)
    await assert.rejects(attempt.submit(), {code: "uncertain", attemptId: identity.attemptId})
  assert.deepEqual(commands, ["prepare", "submit"])
}

async function probe(adapter) {
  await uncertainSubmit(adapter)
  const calls = []
  let reply
  const client = {
    advance() { calls.push("restore"); return reply },
    command(name) {
      calls.push(name)
      throw Error("stop at first command")
    },
    poll() { calls.push("restore"); return reply },
    request() { return JSON.parse(reply).status === "need_host" ? reply : Buffer.alloc(0) },
    resolve() { calls.push("resolve"); throw Error("unexpected service call") },
    transactionRequest() { calls.push("transaction"); return Buffer.alloc(0) }
  }
  const attempt = adapter({...identity, client,
    async approve() { calls.push("approve"); return false },
    async provider() { calls.push("provider"); throw Error("unexpected provider") },
    async checkpoint() { calls.push("checkpoint") }
  })
  for (const args of [[], [undefined], [undefined, {}], [null], [""], ["c".repeat(63)],
    [transactionId.toUpperCase()], [{toString: () => transactionId}]]) {
    await assert.rejects(attempt.recover(...args), {code: "invalid_reply"})
    assert.deepEqual(calls, [])
  }

  // Check the deliberate fresh path reaches the probe, so a missing command is observable.
  await assert.rejects(attempt.submit(), {code: "provider_failed"})
  assert.deepEqual(calls.splice(0), ["prepare"])

  // Even a well-formed transaction ID must not permit a submission request during restore.
  reply = wire({...identity, abiVersion: 1, status: "need_host", requestId: "1",
    operation: "chain.submit.v1", hasPrivateArguments: false})
  await assert.rejects(attempt.recover(transactionId), {code: "uncertain", attemptId: identity.attemptId})
  assert.deepEqual(calls.splice(0), ["restore"])
  for (const phase of ["Submitted", "Uncertain", "AwaitingCas", "Committed"]) {
    reply = wire({...identity, abiVersion: 1, status: "step_done", busy: false, phase,
      durableAcknowledged: true, transactionId})
    await assert.rejects(attempt.recover(transactionId), {code: "uncertain", attemptId: identity.attemptId})
    assert.deepEqual(calls.splice(0), ["restore", "observe"])
    await assert.rejects(attempt.recover("d".repeat(64)), {code: "uncertain", attemptId: identity.attemptId})
    assert.deepEqual(calls.splice(0), ["restore"])
  }
  // Restoring a cancelled attempt reports uncertain, as proofs/SDKTransactionSurface.lean states.
  for (const phase of ["Prepared", "Cancelled", "PartiallyAccepted", "Conflicted", "Rejected"]) {
    reply = wire({...identity, abiVersion: 1, status: "step_done", busy: false, phase,
      durableAcknowledged: true, transactionId})
    const code = {PartiallyAccepted: "failed_in_part", Conflicted: "conflicted", Rejected: "rejected"}[phase] ?? "uncertain"
    await assert.rejects(attempt.recover(transactionId), {code, attemptId: identity.attemptId,
      ...(phase === "PartiallyAccepted" && {guaranteedPartApplied: true})})
    assert.deepEqual(calls.splice(0), ["restore"])
  }
}

if (isMainThread) {
  test("browser recovery never starts a new attempt", async () => {
    await probe((await import(new URL("web/transaction.mjs", root))).browserAttempt)
  })
  test("native recovery never starts a new attempt", {timeout: 10000}, async t => {
    const worker = new Worker(new URL(import.meta.url))
    t.after(() => worker.terminate())
    let completed = false
    worker.once("message", value => { completed = value })
    const [code] = await once(worker, "exit")
    assert.equal(code, 0)
    assert.equal(completed, true)
  })
} else {
  await probe((await import(new URL("node/transaction.mjs", root))).nativeAttempt)
  parentPort.postMessage(true)
}
