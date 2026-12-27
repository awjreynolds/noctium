import assert from "node:assert/strict"
import {test} from "node:test"
import {browserAttempt} from "../../web/transaction.mjs"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", attemptId: "a".repeat(64),
  contractAddress: "c".repeat(64), event: "Call"}
const transactionId = "b".repeat(64)
const block = "e".repeat(64)
const receipt = {...binding, transactionId, height: "8", blockHash: block,
  finalizedHeight: "8", finalizedHash: block, contractStateSha256: "d".repeat(64)}
const load = "journal.load.v1"
const cas = "private_state.compare_exchange.v1"
const persist = "journal.persist.v1"
const schemas = {[load]: "native.trusted-record.v1", [cas]: "native.cas-receipt.v1",
  [persist]: "native.durable-ack.v1"}
const casReply = {kind: "cas", committed: true, revision: "r1", identity: {
  attemptId: binding.attemptId, transactionId, baseRevision: "r0", journalDigest: "f".repeat(64)
}}

// The pending request only settles when the adapter delivers a correlated reply.
// No provider exception is turned into another command or retried by JavaScript.
function recoverWithJournalFailure(failedOperation, failedCommand, pause) {
  const commands = [], requests = [], completions = [], privateBuffers = [], wireBuffers = []
  let pending = [], nextId = 1
  let status = {...binding, transactionId, abiVersion: 1, status: "step_done",
    phase: "Submitted", durableAcknowledged: true}
  function request(operation) {
    return {abiVersion: 1, status: "need_host", profile: binding.profile, operation, capability: "store",
      schema: schemas[operation], requestId: String(nextId++), hasPrivateArguments: true}
  }
  if (failedCommand === "restore") pending = [request(failedOperation)]
  const client = {
    command(name) {
      assert.equal(pending.length, 0, "a pending Rust request prevents reload")
      commands.push(name)
      if (name === "observe") {
        status = {...status, phase: "AwaitingCas", receipt}
        if (failedCommand === "observe") pending = [request(failedOperation)]
      } else if (name === "commit") pending = failedOperation === load ? [request(load)] : [request(cas), request(persist)]
      else if (name === "reload") pending = [request(load)]
      else assert.fail("unexpected command")
    },
    request() { return pending.length ? encode(pending[0]) : new Uint8Array() },
    poll() { return encode(pending[0] ?? status) },
    privateRequest() {
      return pending[0].operation === load ? new TextEncoder().encode(binding.attemptId) :
        encode({identity: casReply.identity, private: "journal payload"})
    },
    complete(requestId, wire) {
      assert.equal(requestId, pending[0]?.requestId)
      const reply = decode(wire)
      completions.push({requestId, reply})
      wireBuffers.push(wire)
      pending.shift()
      if (reply.kind === "failure") {
        pending = []
        status = {...status, status: "step_error", durableAcknowledged: false}
      }
    }
  }
  const attempt = browserAttempt({...binding, client, journal: {
    async reply(metadata, bytes) {
      const {operation, requestId} = metadata
      if (operation === load) assert.equal(new TextDecoder().decode(bytes), binding.attemptId)
      else assert.deepEqual(decode(bytes).identity, casReply.identity)
      requests.push({operation, requestId})
      privateBuffers.push(bytes)
      if (pause) await pause()
      if (operation === failedOperation) throw Error("private IndexedDB failure")
      assert.equal(operation, cas)
      return casReply
    }
  }})
  return {attempt, result: attempt.recover(transactionId), client, commands, requests, completions,
    privateBuffers, wireBuffers}
}

for (const [command, operations, commands] of [
  ["restore", [load], []],
  ["observe", [persist], ["observe"]],
  ["commit", [cas], ["observe", "commit"]],
  ["commit", [cas, persist], ["observe", "commit"]],
]) {
  const operation = operations.at(-1)
  test(`browser ${command} settles rejected ${operation} and allows reload`, async () => {
    const run = recoverWithJournalFailure(operation, command)
    await assert.rejects(run.result, {code: "uncertain", attemptId: binding.attemptId, message: "uncertain"})
    assert.deepEqual(run.commands, commands)
    assert.deepEqual(run.requests, operations.map((operation, i) => ({operation, requestId: String(i + 1)})))
    const replies = operations.length === 2 ? [casReply, {kind: "failure"}] : [{kind: "failure"}]
    assert.deepEqual(run.completions, replies.map((reply, i) => ({reply, requestId: String(i + 1)})))
    assert.equal(run.client.request().byteLength, 0)
    run.client.command("reload")
    const reload = decode(run.client.request())
    assert.equal(reload.operation, load)
    assert.ok(run.requests.every(request => request.requestId !== reload.requestId))
    for (const bytes of [...run.privateBuffers, ...run.wireBuffers])
      assert.ok(bytes.every(byte => byte === 0))
  })
}

test("crossed journal operations never complete a different recovery request", async () => {
  for (const [command, operation] of [
    ["restore", cas], ["restore", persist], ["observe", load], ["observe", cas], ["commit", load]
  ]) {
    const run = recoverWithJournalFailure(operation, command)
    await assert.rejects(run.result, {code: "uncertain", attemptId: binding.attemptId})
    assert.deepEqual(run.requests, [{operation, requestId: "1"}])
    assert.deepEqual(run.completions, [])
    assert.equal(decode(run.client.request()).operation, operation)
    assert.equal(run.privateBuffers.length, 1)
    assert.ok(run.privateBuffers[0].every(byte => byte === 0))
  }
})

test("a paused private write refuses overlapping recovery and submit before dispatch", {timeout: 3000}, async () => {
  const entered = Promise.withResolvers()
  const release = Promise.withResolvers()
  const run = recoverWithJournalFailure(cas, "commit", () => {
    entered.resolve()
    return release.promise
  })
  await entered.promise
  const busy = {name: "SdkError", code: "transaction_busy", message: "transaction_busy"}
  const overlapping = run.attempt.recover(transactionId)
  assert.equal(run.requests.length, 1)
  await assert.rejects(overlapping, busy)
  await assert.rejects(run.attempt.submit(), busy)
  assert.deepEqual(run.commands, ["observe", "commit"])
  assert.deepEqual(run.requests, [{operation: cas, requestId: "1"}])
  assert.deepEqual(run.completions, [])
  release.resolve()
  await assert.rejects(run.result, {code: "uncertain"})
  await assert.rejects(run.attempt.recover(""), {code: "invalid_reply"})
})
