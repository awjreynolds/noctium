import assert from "node:assert/strict"
import {test} from "node:test"
import {noResult, protocolVersions, SdkError} from "../dist/index.js"
import {openRecoveryHost, openTransactionHost} from "../dist/transaction-host.js"
import {transact} from "../dist/transaction.js"
import {closeNativeClient} from "../../node/transaction.mjs"

const [attemptId, transactionId, contractAddress, planSha256] = ["a", "b", "c", "d"].map(c => c.repeat(64))
const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "Vault", entrypoint: "claim"}
const generated = {binding, result: noResult}
const metadata = {...protocolVersions, binding, contractAddress}
const receipt = {attemptId, transactionId, contractAddress, finalizedHeight: 7n,
  finalizedHash: "e".repeat(64), contractStateSha256: "f".repeat(64)}
const refused = () => Object.assign(new Error("private native diagnostic"), {status: 3})
const redacted = (code, id) => error => {
  assert.equal(error.code, code)
  assert.equal(error.attemptId, id)
  assert.equal(error.cause, undefined)
  assert.ok(!error.stack.includes("private native diagnostic"))
  return true
}

function handle(effects) {
  let acknowledged = false
  return {acknowledge() { acknowledged = true }, close() {
    effects.push("detach")
    if (!acknowledged) throw refused()
  }}
}
function freshHost(effects, client, submit = async () => receipt) {
  const attempt = {...client, attemptId, result: null, transaction: {submit}}
  return openTransactionHost(generated, {metadata, openDeployment: async () => attempt,
    openCall: async () => attempt, close() { effects.push("worker closed") }})
}

test("a transaction host keeps an attempt whose detach was refused and retries it on close", async () => {
  const effects = []
  const client = handle(effects)
  const host = freshHost(effects, client)
  await assert.rejects(host.transport.deploy({}), redacted("uncertain", attemptId))
  await assert.rejects(host.transport.deploy({}), {code: "unavailable_capability"})
  // The second refusal must not close the worker over a live native handle.
  await assert.rejects(host.close(), redacted("uncertain", attemptId))
  assert.deepEqual(effects, ["detach", "detach"])
  await assert.rejects(host.transport.deploy({}), {code: "unavailable_capability"})
  client.acknowledge()
  await host.close()
  await host.close()
  assert.deepEqual(effects, ["detach", "detach", "detach", "worker closed"])
})

test("a refused detach does not hide the submission's own failure", async () => {
  const effects = []
  const client = handle(effects)
  const host = freshHost(effects, client, async () => { throw new SdkError("conflicted") })
  await assert.rejects(host.transport.deploy({}), redacted("conflicted", attemptId))
  client.acknowledge()
  await host.close()
  assert.deepEqual(effects, ["detach", "detach", "worker closed"])
})

test("an attempt refused before dispatch is also kept, without claiming an uncertain broadcast", async () => {
  const effects = []
  const controller = new AbortController()
  const attempt = {...handle(effects), attemptId, result: null,
    transaction: {submit: () => assert.fail("dispatched after abort")}}
  const host = openTransactionHost(generated, {metadata, openCall: assert.fail,
    openDeployment: async () => { controller.abort(); return attempt }, close() { effects.push("worker closed") }})
  await assert.rejects(host.transport.deploy({}, {signal: controller.signal}), redacted("cancelled"))
  await assert.rejects(host.close(), redacted("provider_failed"))
  attempt.acknowledge()
  await host.close()
  assert.deepEqual(effects, ["detach", "detach", "detach", "worker closed"])
})

test("a worker that fails to close can be closed again", async () => {
  let attempts = 0
  let ready = false
  const host = openTransactionHost(generated, {metadata, openCall: assert.fail, openDeployment: assert.fail,
    close() { attempts++; if (!ready) throw refused() }})
  await assert.rejects(host.close(), redacted("provider_failed"))
  ready = true
  await host.close()
  await host.close()
  assert.equal(attempts, 2)
})

test("a recovery host keeps its restored handle until detach succeeds", async () => {
  const effects = []
  let opened = 0
  const attempt = {...handle(effects), readCell() { assert.fail("read a retired handle") },
    identity: {attemptId, transactionId, contractAddress, planSha256},
    transaction: {recover: async () => receipt}}
  const state = {fields: {}, decode: value => value}
  const host = openRecoveryHost({binding, state}, {metadata, attemptId,
    async openRecovery() { opened++; return attempt }, close() { effects.push("worker closed") }})
  await host.transport.recover(attemptId)
  await assert.rejects(host.transport.recover(attemptId), redacted("provider_failed"))
  assert.equal(opened, 1)
  await assert.rejects(host.transport.read(), {code: "unavailable_capability"})
  await assert.rejects(host.close(), redacted("provider_failed"))
  assert.deepEqual(effects, ["detach", "detach", "detach"])
  attempt.acknowledge()
  await host.close()
  assert.deepEqual(effects, ["detach", "detach", "detach", "detach", "worker closed"])
})

function nativeClient({pending, reload = ["journal.load.v1"], detachable = false, missing = false, unwritten = false} = {}) {
  const actions = [], wire = value => Buffer.from(JSON.stringify(value))
  const need = operation => ({status: "need_host", operation})
  let queue = pending ? [need(pending), {status: "step_error"}] : [{status: "step_error"}]
  return {actions,
    close() {
      actions.push("detach")
      if (!detachable) throw refused()
    },
    command(name) {
      actions.push(name)
      if (name === "discard") {
        if (!unwritten || queue[0].error !== "noctium_client_NoRecord") throw refused()
        detachable = true
        return wire({status: "step_done"})
      }
      queue = [...reload.map(need), missing
        ? {status: "step_error", error: "noctium_client_NoRecord"} : {status: "step_done"}]
      return wire(queue[0])
    },
    advance: () => wire(queue[0]),
    resolve(bytes, localnet, options) {
      const {operation} = JSON.parse(bytes)
      assert.equal(localnet, "localnet")
      assert.equal(options, undefined)
      actions.push(operation)
      queue.shift()
      detachable = queue[0].status === "step_done"
      return wire(queue[0])
    },
    reportServiceFailure(bytes) {
      actions.push("failed " + JSON.parse(bytes).operation)
      queue.shift()
      return wire(queue[0])
    }
  }
}

test("closing a Node client reloads its journal record when that makes detach legal", () => {
  const clean = nativeClient({detachable: true})
  closeNativeClient(clean, "localnet")
  assert.deepEqual(clean.actions, ["detach"])
  const refusedOnce = nativeClient()
  closeNativeClient(refusedOnce, "localnet")
  assert.deepEqual(refusedOnce.actions, ["detach", "reload", "journal.load.v1", "detach"])
})

test("closing a Node client never performs a pending wallet or chain request", () => {
  for (const pending of ["chain.submit.v1", "approval.sign.v1", "funding.native.v1", "journal.persist.v1"]) {
    const client = nativeClient({pending})
    closeNativeClient(client, "localnet")
    assert.deepEqual(client.actions, ["detach", "failed " + pending, "reload", "journal.load.v1", "detach"])
  }
  const crossed = nativeClient({reload: ["chain.submit.v1"]})
  assert.throws(() => closeNativeClient(crossed, "localnet"), {status: 3})
  assert.ok(!crossed.actions.includes("chain.submit.v1"))
})

test("a Node client that still cannot detach reports it and other close failures are not retried", () => {
  const stuck = nativeClient({missing: true})
  assert.throws(() => closeNativeClient(stuck, "localnet"), {status: 3})
  assert.deepEqual(stuck.actions, ["detach", "reload", "journal.load.v1", "discard", "detach"])
  const broken = {close() { throw Object.assign(new Error("panic"), {status: 6}) },
    command: assert.fail, advance: assert.fail}
  assert.throws(() => closeNativeClient(broken, "localnet"), {status: 6})
})

test("a failed first snapshot leaves no record for the transaction host to reload", async () => {
  const effects = []
  const client = nativeClient({missing: true, unwritten: true})
  const subject = {profile: binding.profile, attemptId, contractAddress, event: "Deploy"}
  const host = freshHost(effects, {close: () => closeNativeClient(client, "localnet")}, () => transact({
    ...subject,
    async checkpoint(id) { effects.push("checkpoint"); assert.equal(id, transactionId) },
    async step(command) {
      effects.push(command)
      const prepared = {...subject, abiVersion: 1, transactionId, phase: "Prepared", busy: false, durableAcknowledged: false}
      if (command === "prepare") return {...prepared, status: "step_done"}
      return {...prepared, status: "step_error", error: "noctium_client_Network"}
    }
  }))
  await assert.rejects(host.transport.deploy({}), redacted("uncertain", attemptId))
  await host.close()
  assert.deepEqual(client.actions, ["detach", "reload", "journal.load.v1", "discard", "detach"])
  assert.deepEqual(effects, ["prepare", "checkpoint", "submit", "worker closed"])
})
