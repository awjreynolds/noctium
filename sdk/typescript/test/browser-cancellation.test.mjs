import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {test} from "node:test"
import {browserAttempt} from "../../web/transaction.mjs"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", attemptId: "a".repeat(64),
  contractAddress: "c".repeat(64), event: "Call"}
const persist = "journal.persist.v1"
const identity = {attemptId: binding.attemptId, transactionId: "b".repeat(64),
  baseRevision: "r0", journalDigest: "d".repeat(64)}
const record = encode({identity, phase: "Cancelled", private: "sentinel"})
const ack = {kind: "persisted", identity, revision: "1",
  recordSha256: createHash("sha256").update(record).digest("hex")}

// Exercise the JS adapter's request/reply boundary. The Rust driver test
// cancellation_racing_completed_preparation_retries_undurable_terminal_record
// checks the native transitions represented by these poll results.
function replay({operation = persist, command = "cancel", failTwice = false, retryRequested = false} = {}) {
  const commands = [], completions = [], privateBuffers = [], wireBuffers = []
  const controller = new AbortController()
  let pending, status
  const client = {
    command(name) {
      commands.push(name)
      status = {...binding, transactionId: identity.transactionId, abiVersion: 1,
        phase: "Prepared", status: "step_done", durableAcknowledged: false}
      if (name === command) pending = {abiVersion: 1, profile: binding.profile,
        operation, requestId: String(commands.length), hasPrivateArguments: true}
    },
    poll: () => encode(pending ?? status),
    request: () => pending ? encode(pending) : new Uint8Array(),
    recoveryContext: () => new Uint8Array(1),
    privateRequest: () => command === "submit" ? encode({identity, phase: "Persisted"}) : record.slice(),
    complete(requestId, wire) {
      const reply = JSON.parse(new TextDecoder().decode(wire))
      completions.push({requestId, reply})
      wireBuffers.push(wire)
      if (command === "submit") {
        // A second request must come from the pending Rust command, never a JS resubmission.
        pending = retryRequested && requestId === "2" ? {...pending, requestId: "3"} : undefined
        status.status = "step_error"
        return
      }
      pending = undefined
      status.phase = "Cancelled"
      status.durableAcknowledged = reply.kind === "persisted"
      status.status = status.durableAcknowledged ? "step_done" : "step_error"
    }
  }
  const journal = {
    async reply(request, bytes) {
      privateBuffers.push(bytes)
      if (failTwice || privateBuffers.length === 1) throw new Error("private IndexedDB error")
      return ack
    }
  }
  const attempt = browserAttempt({...binding, client, journal, checkpoint: async () => {}})
  const result = attempt.submit(command === "submit" ? {} :
    {signal: controller.signal, onProgress() { controller.abort() }})
  return {commands, completions, privateBuffers, wireBuffers, result}
}

test("browser cancellation returns journal failures on the pending request and retries once", async () => {
  for (const failTwice of [false, true]) {
    const io = replay({failTwice})
    const code = failTwice ? "provider_failed" : "cancelled"
    await assert.rejects(io.result, {code, message: code})
    assert.deepEqual(io.commands, ["prepare", "cancel", "cancel"])
    assert.deepEqual(io.completions, [
      {requestId: "2", reply: {kind: "failure"}},
      {requestId: "3", reply: failTwice ? {kind: "failure"} : ack}
    ])
    assert.equal(io.privateBuffers.length, 2)
    for (const bytes of [...io.privateBuffers, ...io.wireBuffers]) assert.ok(bytes.every(byte => byte === 0))
  }
})

test("browser submit returns each persistence failure without reissuing submit", async () => {
  for (const retryRequested of [false, true]) {
    const io = replay({command: "submit", failTwice: true, retryRequested})
    await assert.rejects(io.result, {code: "uncertain", attemptId: binding.attemptId})
    assert.deepEqual(io.commands, ["prepare", "submit"])
    const ids = retryRequested ? ["2", "3"] : ["2"]
    assert.deepEqual(io.completions, ids.map(requestId => ({requestId, reply: {kind: "failure"}})))
    assert.equal(io.privateBuffers.length, ids.length)
    for (const bytes of [...io.privateBuffers, ...io.wireBuffers]) assert.ok(bytes.every(byte => byte === 0))
  }
  for (const operation of ["journal.load.v1", "private_state.compare_exchange.v1"]) {
    const io = replay({command: "submit", operation})
    await assert.rejects(io.result, {code: "uncertain", attemptId: binding.attemptId})
    assert.deepEqual(io.commands, ["prepare", "submit"])
    assert.deepEqual(io.completions, [])
    assert.equal(io.privateBuffers.length, 1)
    assert.ok(io.privateBuffers[0].every(byte => byte === 0))
  }
})

test("browser cancellation translation excludes unrelated journal operations and commands", async () => {
  for (const options of [{operation: "journal.load.v1"}, {operation: "private_state.compare_exchange.v1"},
    {command: "prepare"}]) {
    const io = replay(options)
    await assert.rejects(io.result, {code: "provider_failed", message: "provider_failed"})
    assert.deepEqual(io.commands, options.command ? ["prepare"] : ["prepare", "cancel"])
    assert.deepEqual(io.completions, [])
    assert.equal(io.privateBuffers.length, 1)
    assert.ok(io.privateBuffers[0].every(byte => byte === 0))
  }
})

for (const mode of ["submit", "observe", "recover", "journal"]) {
  test("abort ends a pending browser wait during " + mode, {timeout: 1000}, async () => {
    const commands = []
    const controller = new AbortController()
    const command = mode === "submit" ? "submit" : "observe"
    const operation = mode === "journal" ? persist : "chain." + command + ".v1"
    const client = {
      command(name) { commands.push(name) },
      poll: () => encode({...binding, abiVersion: 1, status: "step_done", durableAcknowledged: true,
        transactionId: identity.transactionId, phase: commands.at(-1) === "prepare" ? "Prepared" : "Submitted"}),
      request: () => commands.at(-1) === command ?
        encode({operation, profile: binding.profile, abiVersion: 1, requestId: "1"}) : new Uint8Array(),
      recoveryContext: () => new Uint8Array(),
      transactionRequest: () => new Uint8Array()
    }
    const requests = []
    function hold(name) {
      requests.push(name)
      queueMicrotask(() => controller.abort())
      return new Promise(() => {})
    }
    const attempt = browserAttempt({...binding, client, checkpoint() {}, provider: hold,
      journal: {reply: request => hold(request.operation)}})
    const options = {signal: controller.signal}
    const result = mode === "recover" ? attempt.recover(identity.transactionId, options) : attempt.submit(options)
    await assert.rejects(result, {code: "uncertain", attemptId: binding.attemptId})
    assert.deepEqual(requests, [operation])
    assert.deepEqual(commands, mode === "recover" ? ["observe"] :
      mode === "submit" ? ["prepare", "submit"] : ["prepare", "submit", "observe"])
  })
}
