import assert from "node:assert/strict"
import {getEventListeners, once} from "node:events"
import {test} from "node:test"
import {setImmediate} from "node:timers/promises"
import {isMainThread, parentPort, Worker} from "node:worker_threads"
import {nativeAttempt} from "../../node/transaction.mjs"
import {browserAttempt} from "../../web/transaction.mjs"
import {SdkError} from "../dist/index.js"
import {approvals} from "../dist/transaction.js"

const identity = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", event: "Call",
  attemptId: "a".repeat(64), contractAddress: "b".repeat(64),
  entrypoint: "claim", intentSha256: "9".repeat(64), networkId: "undeployed", maxDust: "1000000"}
const operations = ["funding.native.v1", "approval.sign.v1"]
const refusedReplies = new Map([
  ["refuse", false], ["text", "true"], ["number", 1], ["object", {approved: true}],
  ["missing", undefined], ["rejected", null]
])
const encode = value => Buffer.from(JSON.stringify(value))

// Stop at a pending Rust wallet request. No provider, signing payload, journal
// or checkpoint should be reached after cancellation or explicit refusal.
async function probe(adapter, operation, mode, cancelReply = {}) {
  const controller = new AbortController()
  const {signal} = controller
  // Abort after a true decision wins the race, as the shared layer hands
  // control back to the adapter. The adapter still needs its own final check.
  const atHandoff = {
    get aborted() { return signal.aborted },
    addEventListener: signal.addEventListener.bind(signal),
    removeEventListener(...args) { signal.removeEventListener(...args); controller.abort() }
  }
  const wire = encode({...identity, operation, abiVersion: 1, status: "need_host",
    requestId: "7", capability: "wallet", hasPrivateArguments: true})
  const actions = []
  let pending = false
  let staged = true
  let status = encode({busy: false})
  const client = {
    command(command) {
      actions.push(command)
      if (command === "cancel") {
        assert.equal(pending, true)
        pending = false
        staged = false
        status = encode({abiVersion: 1, profile: identity.profile, contractAddress: identity.contractAddress,
          status: "cancelled", phase: "Cancelled", busy: false, ...cancelReply})
        return status
      }
      assert.equal(command, "prepare")
      pending = true
      if (mode === "before") controller.abort()
      return wire
    },
    reportServiceFailure(bytes) {
      assert.deepEqual(bytes, wire)
      pending = false
      actions.push("failure")
    },
    poll: () => pending ? wire : status,
    request: () => pending ? wire.slice() : Buffer.alloc(0),
    complete(id, bytes) {
      assert.equal(id, "7")
      assert.deepEqual(JSON.parse(Buffer.from(bytes).toString()), {kind: "failure"})
      pending = false
      actions.push("failure")
    },
    privateRequest() { actions.push("private"); throw Error("unexpected private read") },
    resolve() { actions.push("wallet"); throw Error("unexpected wallet effect") }
  }
  const decision = Promise.withResolvers()
  const attempt = adapter({...identity, client,
    async approve(request) {
      actions.push(request.operation)
      if (mode === "pending") return decision.promise
      if (mode === "handoff") return true
      if (mode === "rejected") throw Error("private approval details")
      if (refusedReplies.has(mode)) return refusedReplies.get(mode)
      controller.abort()
      if (mode === "throw") throw Error("private approval details")
      return mode === "allow"
    },
    async provider() { actions.push("wallet"); throw Error("unexpected provider") },
    async checkpoint() { actions.push("checkpoint") }
  })
  const result = attempt.submit({signal: mode === "handoff" ? atHandoff : signal})
  if (mode === "pending") {
    assert.deepEqual(actions, ["prepare", operation])
    controller.abort()
  }
  const refused = refusedReplies.has(mode)
  const code = refused ? "signing_refused" : Object.keys(cancelReply).length ? "provider_failed" : "cancelled"
  await assert.rejects(result, {code, message: code})
  assert.equal(pending, false)
  assert.equal(staged, refused)
  assert.equal(getEventListeners(signal, "abort").length, 0)
  decision.resolve(true)
  await setImmediate()
  assert.deepEqual(actions, ["prepare", ...(mode === "before" ? [] : [operation]), refused ? "failure" : "cancel"])
}

async function probeLateWallet() {
  for (const operation of operations) {
    for (const mode of ["fulfilled", "rejected", "abort_and_throw", "encode_abort", "encode_abort_throw",
      "encode_error", "false_cancellation"]) {
      const controller = new AbortController()
      const {signal} = controller
      const request = encode({...identity, operation, abiVersion: 1, status: "need_host",
        requestId: "7", capability: "wallet", hasPrivateArguments: true})
      const closed = encode({abiVersion: 1, profile: identity.profile, contractAddress: identity.contractAddress,
        status: "cancelled", phase: "Cancelled", busy: false})
      const started = Promise.withResolvers()
      const wallet = Promise.withResolvers()
      const bytes = Uint8Array.of(7)
      const commands = []
      let pending = false
      const replies = []
      const attempt = browserAttempt({...identity, client: {
        command(command) {
          commands.push(command)
          pending = command === "prepare"
        },
        poll: () => pending ? request : closed,
        request: () => pending ? request.slice() : Buffer.alloc(0),
        privateRequest: () => bytes,
        transactionRequest: () => new Uint8Array(),
        complete(id, reply) {
          assert.equal(id, "7")
          replies.push(JSON.parse(Buffer.from(reply).toString()))
          pending = false
        }
      }, async approve() { return true }, provider(name, transaction, args, approved) {
        assert.equal(name, operation)
        assert.equal(transaction, undefined)
        assert.equal(approved, true)
        assert.deepEqual(args, Uint8Array.of(7))
        started.resolve()
        if (mode === "abort_and_throw") {
          controller.abort()
          throw Error("private wallet failure")
        }
        if (mode.startsWith("encode_")) return {
          toJSON() {
            if (mode !== "encode_error") controller.abort()
            if (mode !== "encode_abort") throw Error("private encoding failure")
            return {kind: "signed"}
          }
        }
        if (mode === "false_cancellation") throw new SdkError("cancelled")
        return wallet.promise
      }})
      const result = attempt.submit({signal})
      await started.promise
      assert.deepEqual(commands, ["prepare"])
      const cancelled = mode !== "false_cancellation" && mode !== "encode_error"
      if (mode === "fulfilled" || mode === "rejected") controller.abort()
      const code = cancelled ? "cancelled" : "provider_failed"
      await assert.rejects(result, {code, message: code})
      assert.deepEqual(commands, cancelled ? ["prepare", "cancel"] : ["prepare"])
      const expectedReplies = cancelled ? [] : [{kind: "failure"}]
      assert.deepEqual(replies, expectedReplies)
      assert.equal(pending, false)
      assert.deepEqual(bytes, Uint8Array.of(0))
      assert.equal(getEventListeners(signal, "abort").length, 0)
      if (mode === "rejected") wallet.reject(Error("private wallet failure"))
      else if (mode === "fulfilled") wallet.resolve({kind: "signed"})
      await setImmediate()
      assert.deepEqual(replies, expectedReplies)
    }
  }
}

if (isMainThread) {
  test("both adapters stop before funding or signing on cancellation or invalid approval", {timeout: 10000}, async t => {
    // The native adapter accepts only worker threads.
    const worker = new Worker(new URL(import.meta.url))
    t.after(() => worker.terminate())
    let checked = 0
    worker.on("message", count => { checked = count })
    const [code] = await once(worker, "exit")
    assert.equal(code, 0)
    assert.equal(checked, 56)
  })

  test("browser abort interrupts a pending wallet service and discards late replies", {timeout: 10000}, probeLateWallet)

  test("only a started approval consumes the request ID, including after abort", async () => {
    for (const operation of operations) {
      const request = {...identity, operation, requestId: "9", capability: "wallet"}
      const controller = new AbortController()
      let calls = 0
      const decide = approvals(identity, async () => {
        calls++
        controller.abort()
        return true
      })
      await assert.rejects(decide(request, AbortSignal.abort()), {code: "cancelled"})
      assert.equal(calls, 0)
      await assert.rejects(decide(request, controller.signal), {code: "cancelled"})
      await assert.rejects(decide(request), {code: "invalid_reply"})
      assert.equal(calls, 1)
    }
  })
} else {
  let checked = 0
  for (const adapter of [nativeAttempt, browserAttempt]) {
    for (const operation of operations) {
      for (const mode of ["before", "pending", "allow", "deny", "throw", "handoff", ...refusedReplies.keys()]) {
        await probe(adapter, operation, mode)
        checked++
      }
      for (const cancelReply of [{status: "step_error"}, {contractAddress: "c".repeat(64)}]) {
        await probe(adapter, operation, "pending", cancelReply)
        checked++
      }
    }
  }
  parentPort.postMessage(checked)
}
