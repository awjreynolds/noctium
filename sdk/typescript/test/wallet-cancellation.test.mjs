import assert from "node:assert/strict"
import {getEventListeners, once} from "node:events"
import {test} from "node:test"
import {setImmediate} from "node:timers/promises"
import {isMainThread, parentPort, Worker} from "node:worker_threads"
import {nativeAttempt} from "../../node/transaction.mjs"
import {browserAttempt} from "../../web/transaction.mjs"
import {approvals} from "../dist/transaction.js"

const identity = {profile: "midnight-ledger-9-zkir-3.2.1", event: "Call",
  attemptId: "a".repeat(64), contractAddress: "b".repeat(64)}
const operations = ["funding.native.v1", "approval.sign.v1"]
const encode = value => Buffer.from(JSON.stringify(value))

// Stop at a pending Rust wallet request. No provider, signing payload, journal
// or checkpoint should be reached after cancellation or explicit refusal.
async function probe(adapter, operation, mode) {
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
  const client = {
    command(command) {
      actions.push(command)
      pending = true
      if (mode === "before") controller.abort()
      return wire
    },
    reportServiceFailure(bytes) {
      assert.deepEqual(bytes, wire)
      pending = false
      actions.push("failure")
    },
    poll: () => encode({busy: pending}),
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
      if (mode === "refuse") return false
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
  const code = mode === "refuse" ? "signing_refused" : "cancelled"
  await assert.rejects(result, {code, message: code})
  assert.equal(pending, false)
  assert.equal(getEventListeners(signal, "abort").length, 0)
  decision.resolve(true)
  await setImmediate()
  assert.deepEqual(actions, mode === "before" ? ["prepare", "failure"] : ["prepare", operation, "failure"])
}

if (isMainThread) {
  test("wallet cancellation settles both adapters before funding or signing", {timeout: 10000}, async t => {
    // The native adapter accepts only worker threads.
    const worker = new Worker(new URL(import.meta.url))
    t.after(() => worker.terminate())
    let checked = 0
    worker.on("message", count => { checked = count })
    const [code] = await once(worker, "exit")
    assert.equal(code, 0)
    assert.equal(checked, 28)
  })

  test("only a started approval consumes the request ID, including after abort", async () => {
    const {profile, attemptId, contractAddress, event} = identity
    for (const operation of operations) {
      const request = {...identity, operation, requestId: "9", capability: "wallet"}
      const controller = new AbortController()
      let calls = 0
      const decide = approvals(profile, attemptId, async () => {
        calls++
        controller.abort()
        return true
      }, contractAddress, event)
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
      for (const mode of ["before", "pending", "allow", "deny", "throw", "handoff", "refuse"]) {
        await probe(adapter, operation, mode)
        checked++
      }
    }
  }
  parentPort.postMessage(checked)
}
