import assert from "node:assert/strict"
import {test} from "node:test"
import {browserAttempt} from "../../web/transaction.mjs"
import {submitPreparedMaintenance, transact} from "../dist/transaction.js"

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const attemptId = "a".repeat(64), contractAddress = "b".repeat(64), transactionId = "c".repeat(64)
const identity = {profile, attemptId, contractAddress, event: "Call"}
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const done = (phase, extra) => ({...identity, abiVersion: 1, status: "step_done", busy: false, transactionId, phase,
  durableAcknowledged: true, ...extra})

function driver(phases) {
  const calls = []
  return {...identity, calls, async checkpoint() {}, async wait() {},
    async step(command) { calls.push(command); return done(phases[command]) }}
}

test("a pool refusal after submit is uncertain and keeps the attempt recoverable", async () => {
  const io = driver({prepare: "Prepared", submit: "Rejected"})
  await assert.rejects(transact(io), {code: "uncertain", attemptId})
  assert.deepEqual(io.calls, ["prepare", "submit"])
  const prepared = {...driver({restore: "Prepared", submit: "Rejected"}), event: "Maintain"}
  prepared.step = async command => ({...done(command === "restore" ? "Prepared" : "Rejected"), event: "Maintain"})
  await assert.rejects(submitPreparedMaintenance(prepared, transactionId), {code: "uncertain", attemptId})
})

test("a correlated rejection from observation or a restored record stays final", async () => {
  await assert.rejects(transact(driver({prepare: "Prepared", submit: "Submitted", observe: "Rejected"})),
    {code: "rejected", attemptId})
  await assert.rejects(transact(driver({restore: "Rejected"}), transactionId), {code: "rejected", attemptId})
})

test("the browser reports an application's submit refusal to Rust as uncertain", async () => {
  for (const status of ["rejected", "uncertain", "broadcast"]) {
    const submit = encode({abiVersion: 1, status: "need_host", profile, operation: "chain.submit.v1",
      requestId: "9", capability: "chain", schema: "native.submission.v1", hasPrivateArguments: false})
    const replies = []
    let pending, phase
    const client = {
      command(name) { phase = name === "prepare" ? "Prepared" : "Uncertain"; pending = name === "submit" ? submit : undefined },
      poll: () => encode(done(phase, {busy: pending !== undefined})),
      request: () => pending ?? new Uint8Array(),
      transactionRequest: () => new Uint8Array(),
      recoveryContext: () => new Uint8Array(),
      complete(id, wire) { assert.equal(id, "9"); replies.push(decode(wire)); pending = undefined }
    }
    let reads = 0
    const attempt = browserAttempt({...identity, client, checkpoint() {}, approve: assert.fail,
      provider: async () => ({kind: "submitted", get status() { return reads++ ? "rejected" : status }})})
    await assert.rejects(attempt.submit(), {code: "uncertain", attemptId})
    assert.deepEqual(replies, [{kind: "submitted", status: status === "rejected" ? "uncertain" : status}])
  }
})
