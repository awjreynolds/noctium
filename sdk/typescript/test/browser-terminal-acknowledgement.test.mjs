import assert from "node:assert/strict"
import {registerHooks} from "node:module"
import {test} from "node:test"

const worker = new URL("../../web/tests/transaction-replay.mjs", import.meta.url)
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const imports = new Map([
  ["./noctium_witness.js", "export default null; export const AuthenticatedWitness = null, BrowserClient = null, BrowserContractTarget = null"],
  ["./browser-localnet.js", "export const chainParameters = null, Journal = null, providerReply = null"],
  ["./transaction.mjs", "export const browserAttempt = null, proveTransaction = null, witnessInterrupted = Symbol()"],
  ["./TypedWitness.ScalarWitness.claim.js", "export const binding = null"],
  ["./recover.js", "export const openRecoveryHost = null, recoverClaim = null"],
  ["./app.js", "export const openTransactionHost = null, protocolVersions = null, runContinuation = null, runFresh = null"],
  ["./scalar-fixture.mjs", "export const changedParameters = null, scalarFixture = null, planSha256 = null, receiptIdentity = null"]
])

async function loadProbe(t) {
  const hook = registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL === worker.href && imports.has(specifier))
        return {url: "data:text/javascript," + encodeURIComponent(imports.get(specifier)), shortCircuit: true}
      return next(specifier, context)
    },
    load(url, context, next) {
      const loaded = next(url, context)
      if (url !== worker.href) return loaded
      // Expose the exact helper in Node without editing or slicing the browser worker.
      const source = Buffer.from(loaded.source).toString("utf8")
      return {...loaded, source: source + "\nexport {rejectCrossedTerminalAcknowledgements}\n"}
    }
  })
  const startup = Promise.withResolvers()
  const before = Object.getOwnPropertyDescriptor(globalThis, "postMessage")
  const fetch = t.mock.method(globalThis, "fetch", async () => { throw Error("replay disabled") })
  Object.defineProperty(globalThis, "postMessage", {configurable: true, value: startup.resolve})
  try {
    const {rejectCrossedTerminalAcknowledgements} = await import(worker.href)
    assert.deepEqual(await startup.promise, {passed: false, error: "browser_setup_failed"})
    assert.equal(fetch.mock.callCount(), 1)
    return rejectCrossedTerminalAcknowledgements
  } finally {
    fetch.mock.restore()
    if (before) Object.defineProperty(globalThis, "postMessage", before)
    else delete globalThis.postMessage
    hook.deregister()
  }
}

const failed = {
  status: "step_error", error: "noctium_client_Persistence", phase: "Committed",
  attemptId: "attempt", transactionId: "transaction", privateCommitted: true, privateRevision: "r1",
  privateAcknowledged: false, durableAcknowledged: false,
  receipt: {transactionId: "transaction", blockHash: "block", height: "8"}
}
const cas = {identity: {attemptId: failed.attemptId, transactionId: failed.transactionId},
  revision: "r1", committed: true}
const identityStatus = {...failed, error: "noctium_client_Identity"}
const values = {"cache/last": {value: "14"}}
const applied = {revision: 4n, cas, values: JSON.stringify(values)}
const retained = {requestId: "10", digest: "0".repeat(64), revision: "5", body: "b".repeat(64)}
const genuine = {kind: "persisted", identity: cas.identity, revision: retained.revision,
  recordSha256: retained.digest}
const record = {phase: "Committed", cas}

function fixture({requestChange = {}, replyChange = {}, statusChange = {}, storedChange = {},
  leavePending = false, detachAfterReply = false} = {}) {
  let pending
  const commands = [], completions = [], buffers = [], writes = []
  function keep(bytes) {
    buffers.push(bytes)
    return bytes
  }
  const client = {
    detachable() { return detachAfterReply && completions.length > 0 },
    command(name) {
      assert.equal(name, "commit")
      assert.equal(pending, undefined)
      commands.push(name)
      pending = {operation: "journal.persist.v1", hasPrivateArguments: true, requestId: String(10 + commands.length),
        expectedRevision: "4", immutableDigest: retained.body, ...requestChange}
    },
    request() { return pending ? encode(pending) : new Uint8Array() },
    privateRequest() { return keep(encode(record)) },
    complete(id, wire) {
      assert.equal(id, pending.requestId)
      completions.push({id, reply: decode(keep(wire))})
      if (!leavePending) pending = undefined
      return encode({...identityStatus, ...statusChange})
    }
  }
  const journal = {
    casCounts: {created: 1, cached: 1},
    async reply(request, bytes) {
      assert.deepEqual(request, pending)
      assert.deepEqual(decode(bytes), record)
      writes.push(request.expectedRevision)
      return {...genuine, ...replyChange}
    },
    async read(key) {
      if (key === "cas/attempt") return cas
      if (key === "state/noctium") return {revision: 1n, values}
      assert.equal(key, "attempt/attempt")
      return {phase: "Committed", revision: 5n, bytes: keep(encode(record)), digest: retained.digest, ...storedChange}
    }
  }
  return {client, journal, commands, completions, buffers, writes}
}

test("browser terminal persistence crosses one acknowledgement field per request", {timeout: 5000}, async t => {
  const probe = await loadProbe(t)
  const good = fixture()
  await probe(good.client, good.journal, applied, retained, failed)
  assert.deepEqual(good.commands, ["commit", "commit"])
  assert.deepEqual(good.writes, ["4", "4"])
  assert.deepEqual(good.completions, [
    {id: "11", reply: {...genuine, revision: "4"}},
    {id: "12", reply: {...genuine, recordSha256: "1" + "0".repeat(63)}}
  ])
  assert.equal(good.buffers.length, 6)
  for (const bytes of good.buffers) assert.ok(bytes.every(byte => byte === 0))

  for (const [name, change, delivered, usedBuffers, reason] of [
    ["old request ID", {requestChange: {requestId: retained.requestId}}, 0, 0, "unexpected terminal acknowledgement probe"],
    ["changed expected revision", {requestChange: {expectedRevision: "5"}}, 0, 0, "unexpected terminal acknowledgement probe"],
    ["changed genuine reply", {replyChange: {revision: "6"}}, 0, 1, "probe changed terminal acknowledgement"],
    ["accepted reply", {statusChange: {status: "step_done"}}, 1, 2, "crossed terminal acknowledgement escaped"],
    ["private acknowledgement", {statusChange: {privateAcknowledged: true}}, 1, 2, "crossed terminal acknowledgement escaped"],
    ["durable acknowledgement", {statusChange: {durableAcknowledged: true}}, 1, 2, "crossed terminal acknowledgement escaped"],
    ["detachable client", {detachAfterReply: true}, 1, 2, "crossed terminal acknowledgement escaped"],
    ["pending mailbox", {leavePending: true}, 1, 2, "crossed terminal acknowledgement escaped"],
    ["changed receipt", {statusChange: {receipt: {...failed.receipt, height: "9"}}}, 1, 2, "crossed terminal acknowledgement escaped"],
    ["changed durable digest", {storedChange: {digest: "2".repeat(64)}}, 1, 3, "crossed terminal acknowledgement changed durable state"]
  ]) {
    await t.test(name, async () => {
      const bad = fixture(change)
      await assert.rejects(probe(bad.client, bad.journal, applied, retained, failed), {message: reason})
      assert.deepEqual(bad.commands, ["commit"])
      assert.equal(bad.completions.length, delivered)
      assert.equal(bad.buffers.length, usedBuffers)
      for (const bytes of bad.buffers) assert.ok(bytes.every(byte => byte === 0))
    })
  }
})
