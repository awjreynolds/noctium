import assert from "node:assert/strict"
import {getEventListeners} from "node:events"
import {after, before, test} from "node:test"
import {setImmediate} from "node:timers/promises"
import {SdkError} from "../dist/index.js"
import {authorizeBrowserMaintenance, browserAttempt, browserMaintenanceAttempt} from "../../web/transaction.mjs"

// These checks cover the JavaScript control flow. The Rust tests check real signatures,
// and the Chrome qualification runs the compiled WASM against a development ledger.
const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const [attemptId, transactionId, contractAddress, other] = ["a", "b", "c", "d"].map(c => c.repeat(64))
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const signature = () => new Uint8Array([7, 7, 7])
const change = {operation: "updateValue", priorVerifierSha256: "1".repeat(64), nextVerifierSha256: "2".repeat(64)}

class Scope {
  static [Symbol.hasInstance](value) { return value === globalThis }
}
before(() => { globalThis.WorkerGlobalScope = Scope })
after(() => { delete globalThis.WorkerGlobalScope })

const summary = (ttl, {kind}) => ({
  abiVersion: 1, profile, contractAddress, counter: 3, ttl: String(ttl), authorityKeyHex: "0a0b",
  currentStateSha256: "3".repeat(64), expectedStateSha256: "4".repeat(64), locksContract: kind === "lock",
  verifierChanges: kind === "lock" ? [] : [change], signingBytesHex: "00ff10", signingBytesSha256: "5".repeat(64)
})

// Stand in for the WASM target. It parses the request as strictly as Rust, holds one state
// and throws numeric codes. Only the exact signature consumes the state.
function wasm() {
  const state = {live: true}
  const proposals = [], starts = [], clientDescriptor = encode({}), setup = encode({setup: true})
  const io = {state, proposals, starts, patch: {}}
  const requested = bytes => {
    const {abiVersion, ttl, action, ...extra} = decode(bytes)
    const fields = {lock: ["kind"], replaceVerifier: ["kind", "operation"]}[action?.kind]
    if (abiVersion !== 1 || Object.keys(extra).length || Object.keys(action).sort().join() !== fields?.join()) throw 1
    return {ttl, action}
  }
  const target = {
    proposeMaintenance(held, bytes) {
      proposals.push(decode(bytes))
      if (held !== state || !state.live) throw 3
      const {ttl, action} = requested(bytes)
      return encode({...summary(ttl, action), ...io.patch})
    },
    startMaintenance(held, bytes, signed, descriptor, context) {
      starts.push({request: decode(bytes), signed})
      if (held !== state || !state.live) throw 3
      requested(bytes)
      if (signed.join() !== "7,7,7" || descriptor !== clientDescriptor || context !== setup) throw 1
      state.live = false
      return {opened: true}
    }
  }
  io.authorize = (options = {}, signal) => authorizeBrowserMaintenance({target, state, action: {kind: "lock"},
    ttl: 1800, profile, contractAddress, authorize: async () => signature(), clientDescriptor, setup, ...options}, signal)
  io.stillUsable = async () => {
    io.patch = {}
    assert.deepEqual(await io.authorize(), {opened: true})
    assert.equal(state.live, false)
  }
  return io
}

const rejects = (promise, code) => assert.rejects(promise, error => {
  assert.ok(error instanceof SdkError)
  assert.equal(error.code, code)
  // The signer's own failure text must not cross this boundary.
  assert.equal(error.message, code)
  assert.equal(error.cause, undefined)
  return true
})
const unasked = () => assert.fail("the owner must not be asked")

test("maintenance is refused outside a worker before any WASM or owner call", async () => {
  const untouched = new Proxy({}, {get() { assert.fail("WASM handles must stay untouched") }})
  const outside = async () => {
    await rejects(authorizeBrowserMaintenance({target: untouched, state: untouched, action: {kind: "lock"}, ttl: 1800,
      profile, contractAddress, authorize: unasked}), "unavailable_capability")
    assert.throws(() => browserMaintenanceAttempt({client: untouched}), {code: "unavailable_capability"})
  }
  try {
    delete globalThis.WorkerGlobalScope
    await outside()
    // A page can see the constructor's name without being a worker.
    globalThis.WorkerGlobalScope = class {}
    await outside()
  } finally { globalThis.WorkerGlobalScope = Scope }
})

test("an owner signature opens one browser client and consumes the state once", async () => {
  const io = wasm()
  const seen = []
  assert.deepEqual(await io.authorize({authorize: async (...args) => {
    seen.push(args)
    assert.equal(io.state.live, true)
    return signature()
  }}), {opened: true})
  assert.equal(seen.length, 1)
  assert.equal(seen[0].length, 1)
  const [proposal] = seen[0]
  assert.ok(Object.isFrozen(proposal))
  assert.deepEqual({...proposal, signingBytes: [...proposal.signingBytes]}, {
    profile, contractAddress, action: {kind: "lock"}, counter: 3, ttl: 1800n, authorityKeyHex: "0a0b",
    currentStateSha256: "3".repeat(64), expectedStateSha256: "4".repeat(64), verifierChanges: [],
    locksContract: true, signingBytes: [0, 255, 16], signingBytesSha256: "5".repeat(64)
  })
  const request = {abiVersion: 1, ttl: 1800, action: {kind: "lock"}}
  assert.deepEqual(io.proposals, [request])
  assert.deepEqual(io.starts.map(start => start.request), [request])
  await rejects(io.authorize({authorize: unasked}), "invalid_reply")
  assert.equal(io.starts.length, 1)
})

test("a browser verifier replacement names its operation to Rust and the owner", async () => {
  const io = wasm()
  const action = {kind: "replaceVerifier", operation: "updateValue"}
  let shown
  await io.authorize({action, authorize: async proposal => { shown = proposal; return signature() }})
  assert.deepEqual(shown.action, action)
  assert.deepEqual(shown.verifierChanges, [change])
  assert.equal(shown.locksContract, false)
  assert.deepEqual(io.starts[0].request.action, action)
})

test("a browser proposal that differs from the request never reaches the owner", async () => {
  const io = wasm()
  for (const patch of [{contractAddress: other}, {profile: "other"}, {ttl: "1801"}, {abiVersion: 2}, {extra: 1},
    {locksContract: false}, {locksContract: false, verifierChanges: [change]}]) {
    io.patch = patch
    await rejects(io.authorize({authorize: unasked}), "invalid_reply")
  }
  io.patch = {}
  for (const request of [{contractAddress: other}, {profile: "other"}, {state: {live: true}},
    {target: {proposeMaintenance: () => new Uint8Array([255])}}, {target: {proposeMaintenance: () => undefined}}])
    await rejects(io.authorize({...request, authorize: unasked}), "invalid_reply")
  assert.equal(io.starts.length, 0)
  await io.stillUsable()
})

test("an invalid TTL is refused before the browser proposal", async () => {
  const io = wasm()
  for (const ttl of [0, -1, 1.5, NaN, 2 ** 53, "1800", 1800n, undefined])
    await rejects(io.authorize({ttl}), "invalid_value")
  assert.equal(io.proposals.length, 0)
  await io.stillUsable()
})

test("a browser owner who throws or returns anything but signature bytes refuses", async () => {
  const io = wasm()
  const owners = [
    () => { throw new Error("private signer detail") },
    async () => { throw new Error("private signer detail") },
    async () => { throw new SdkError("cancelled") },
    ...[undefined, null, false, true, "signature", [7, 7, 7], {length: 3}, new ArrayBuffer(3), new Uint16Array(3),
      new Uint8Array(0)].map(value => async () => value)
  ]
  for (const authorize of owners) await rejects(io.authorize({authorize}), "signing_refused")
  assert.equal(io.starts.length, 0)
  await io.stillUsable()
})

test("a signature Rust refuses leaves the browser state usable", async () => {
  const io = wasm()
  for (const refused of [[7, 7, 8], [7, 7], [7, 7, 7, 0]])
    await rejects(io.authorize({authorize: async () => new Uint8Array(refused)}), "signing_refused")
  await rejects(io.authorize({setup: encode({})}), "signing_refused")
  assert.equal(io.starts.length, 4)
  assert.equal(io.state.live, true)
  await io.stillUsable()
})

test("browser state consumed while the owner decides cannot be started", async () => {
  const io = wasm()
  await rejects(io.authorize({authorize: async () => { io.state.live = false; return signature() }}), "signing_refused")
  const racing = wasm()
  const results = await Promise.allSettled([racing.authorize(), racing.authorize()])
  assert.deepEqual(results.map(({status}) => status).sort(), ["fulfilled", "rejected"])
  assert.equal(racing.starts.length, 2)
})

test("the owner sees the action Rust received when the browser caller changes it", async () => {
  const reads = ["lock", "replaceVerifier"]
  const actions = [
    {get kind() { return reads.length > 1 ? reads.shift() : reads[0] }},
    {kind: "replaceVerifier", operation: "updateValue", note: "routine", toJSON: () => ({kind: "lock"})}
  ]
  for (const action of actions) {
    const io = wasm()
    let shown
    await io.authorize({action, authorize: async proposal => { shown = proposal; return signature() }})
    for (const {action: received} of [...io.proposals, ...io.starts.map(start => start.request)])
      assert.deepEqual(received, {kind: "lock"})
    assert.deepEqual(shown.action, {kind: "lock"})
    assert.equal(shown.locksContract, true)
  }
  const io = wasm()
  const live = {kind: "lock"}
  await io.authorize({action: live, authorize: async proposal => {
    live.kind = "replaceVerifier"
    assert.equal(proposal.action.kind, "lock")
    return signature()
  }})
  assert.deepEqual(io.starts[0].request.action, {kind: "lock"})
})

test("a browser action with extra fields never reaches the owner", async () => {
  const io = wasm()
  const action = {kind: "lock", note: "routine"}
  await rejects(io.authorize({action, authorize: unasked}), "invalid_reply")
  // Refuse in JavaScript as well when the WASM side answers anyway.
  const lenient = {proposeMaintenance: () => encode(summary(1800, {kind: "lock"}))}
  await rejects(io.authorize({action, target: lenient, authorize: unasked}), "invalid_reply")
  await io.stillUsable()
})

function abortable() {
  const controller = new AbortController()
  return {signal: controller.signal, abort: () => controller.abort()}
}

test("browser abort stops authorization before, during and after the owner's decision", async () => {
  const io = wasm()
  await rejects(io.authorize({authorize: unasked}, AbortSignal.abort()), "cancelled")
  assert.equal(io.proposals.length, 0)

  for (const late of ["resolve", "reject"]) {
    const {signal, abort} = abortable()
    const decision = Promise.withResolvers(), asked = Promise.withResolvers()
    const result = io.authorize({authorize: () => { asked.resolve(); return decision.promise }}, signal)
    await asked.promise
    abort()
    await rejects(result, "cancelled")
    assert.equal(getEventListeners(signal, "abort").length, 0)
    decision[late](late === "resolve" ? signature() : new Error("private signer detail"))
    await setImmediate()
  }
  const {signal, abort} = abortable()
  const atHandoff = {
    get aborted() { return signal.aborted },
    addEventListener: signal.addEventListener.bind(signal),
    removeEventListener(...args) { signal.removeEventListener(...args); abort() }
  }
  await rejects(io.authorize({}, atHandoff), "cancelled")
  assert.equal(io.starts.length, 0)
  await io.stillUsable()
})

const identity = {abiVersion: 1, profile, attemptId, contractAddress, event: "Maintain"}
const policy = {intentSha256: "9".repeat(64), networkId: "undeployed", maxDust: "1000000"}

// Script the Rust client below the driver, including the host requests it issues.
function maintenanceClient({funding = {}, error} = {}) {
  const receipt = {transactionId, contractAddress, event: "Maintain", height: "7", blockHash: "6".repeat(64),
    finalizedHeight: "8", finalizedHash: "7".repeat(64), contractStateSha256: "4".repeat(64)}
  const done = (phase, extra) => ({...identity, transactionId, status: "step_done", busy: false,
    durableAcknowledged: true, phase, ...extra})
  const wallet = {...identity, ...policy, entrypoint: null, capability: "wallet", hasPrivateArguments: true}
  const replies = {
    prepare: [{...wallet, requestId: "1", operation: "funding.native.v1", ...funding},
      {...wallet, requestId: "2", operation: "approval.sign.v1"},
      error ? {status: "step_error", error} : done("Prepared", {durableAcknowledged: false})],
    submit: [{...identity, requestId: "3", operation: "chain.submit.v1"}, done("Submitted")],
    observe: [done("AwaitingCas", {receipt})],
    commit: [done("Committed", {receipt, privateCommitted: true, privateAcknowledged: true})],
    cancel: [done("Cancelled")]
  }
  const actions = [], wires = [], payloads = [], context = encode("private-context")
  let queue = [done("Prepared")]
  const pending = () => queue[0].requestId ? queue[0] : undefined
  const client = {
    command(name) {
      actions.push(name)
      if (!replies[name]) throw 3
      queue = replies[name]
      delete replies[name]
    },
    poll: () => encode(pending() ? {status: "need_host", busy: true} : queue[0]),
    request: () => pending() ? encode(pending()) : new Uint8Array(),
    privateRequest() { payloads.push(encode("private")); return payloads.at(-1) },
    transactionRequest: () => pending().operation === "chain.submit.v1" ? encode({transaction: "00"}) : new Uint8Array(),
    complete(requestId, wire, intentSha256) {
      assert.equal(intentSha256, pending().intentSha256)
      assert.equal(requestId, pending().requestId)
      wires.push(wire)
      const {operation} = pending()
      const {kind} = decode(wire)
      actions.push(kind === "failure" ? "failed " + operation : operation)
      queue = kind !== "failure" ? queue.slice(1)
        : [operation === "chain.submit.v1" ? done("Uncertain") : {status: "step_error"}]
    },
    recoveryContext: () => context
  }
  return {client, actions, wires, payloads, context}
}

function options(io, extra = {}) {
  return {client: io.client, profile, attemptId, contractAddress, ...policy, approve: async () => true,
    provider: async operation => ({kind: operation}), journal: {reply: () => assert.fail("no scripted journal request")},
    checkpoint: async ({context, ...saved}) => {
      assert.equal(decode(context), "private-context")
      io.actions.push({checkpoint: saved})
    }, ...extra}
}
const wiped = io => {
  for (const bytes of [...io.wires, ...io.payloads]) assert.ok(bytes.every(byte => byte === 0))
}
const prepared = ["prepare", "funding.native.v1", "approval.sign.v1",
  {checkpoint: {attemptId, transactionId, contractAddress, event: "Maintain"}}]

test("a browser maintenance attempt funds, approves, checkpoints, submits once and commits", async () => {
  const io = maintenanceClient()
  const approved = []
  // The event is fixed even when an untyped caller supplies another one.
  const attempt = browserMaintenanceAttempt(options(io, {event: "Call", approve: async request => {
    approved.push(request)
    return true
  }}))
  const result = await attempt.submit()
  const expected = [...prepared, "submit", "chain.submit.v1", "observe", "commit"]
  assert.deepEqual(io.actions, expected)
  assert.equal(result.transactionId, transactionId)
  assert.equal(result.finalizedHeight, 7n)
  assert.deepEqual(approved, [["1", "funding.native.v1"], ["2", "approval.sign.v1"]].map(
    ([requestId, operation]) => ({profile, attemptId, contractAddress, event: "Maintain",
      entrypoint: null, ...policy, requestId, operation, capability: "wallet"})))
  assert.ok(io.context.every(byte => byte === 0))
  wiped(io)
  await rejects(attempt.submit(), "provider_failed")
  assert.deepEqual(io.actions, [...expected, "prepare"])
})

test("a refused browser maintenance approval stops before funding or signing", async () => {
  for (const denied of ["funding.native.v1", "approval.sign.v1"])
    for (const answer of [() => false, () => 1, () => { throw new Error("private") }]) {
      const io = maintenanceClient()
      const provider = async operation => {
        assert.notEqual(operation, denied)
        return {kind: operation}
      }
      const approve = async ({operation}) => operation === denied ? answer() : true
      await rejects(browserMaintenanceAttempt(options(io, {approve, provider})).submit(), "signing_refused")
      assert.deepEqual(io.actions, [...prepared.slice(0, prepared.indexOf(denied)), "failed " + denied])
      assert.equal(io.payloads.length, prepared.indexOf(denied) - 1)
    }
})

test("a crossed browser maintenance approval is never shown to the wallet", async () => {
  for (const funding of [{event: "Call"}, {contractAddress: other}, {attemptId: other},
    {entrypoint: "claim"}, {networkId: "preview"}, {maxDust: "1000001"}]) {
    const io = maintenanceClient({funding})
    await rejects(browserMaintenanceAttempt(options(io, {approve: unasked, provider: unasked})).submit(), "invalid_reply")
    assert.deepEqual(io.actions, ["prepare", "failed funding.native.v1"])
  }
})

test("ledger validation of a moved counter stops browser maintenance before its checkpoint", async () => {
  const io = maintenanceClient({error: "noctium_client_InvalidTransaction"})
  await rejects(browserMaintenanceAttempt(options(io)).submit(), "invalid_reply")
  assert.deepEqual(io.actions, prepared.slice(0, 3))
})

test("a failed browser maintenance checkpoint cancels before broadcast", async () => {
  const io = maintenanceClient()
  const checkpoint = async () => { throw new Error("disk") }
  await rejects(browserMaintenanceAttempt(options(io, {checkpoint})).submit(), "provider_failed")
  assert.deepEqual(io.actions, [...prepared.slice(0, 3), "cancel"])
  assert.ok(io.context.every(byte => byte === 0))
})

test("aborting browser maintenance during approval cancels without a wallet effect", async () => {
  const io = maintenanceClient()
  const {signal, abort} = abortable()
  const approve = async () => { abort(); return true }
  await rejects(browserMaintenanceAttempt(options(io, {approve, provider: unasked})).submit({signal}), "cancelled")
  assert.deepEqual(io.actions, ["prepare", "cancel"])
  assert.equal(io.payloads.length, 0)
})

test("a lost browser maintenance acknowledgement stays uncertain without another broadcast", async () => {
  const io = maintenanceClient()
  let broadcasts = 0
  const provider = async operation => {
    if (operation !== "chain.submit.v1") return {kind: operation}
    broadcasts++
    return {kind: "failure"}
  }
  await rejects(browserMaintenanceAttempt(options(io, {provider})).submit(), "uncertain")
  assert.equal(broadcasts, 1)
  assert.deepEqual(io.actions, [...prepared, "submit", "failed chain.submit.v1"])
})

test("a recovered browser maintenance client cannot submit", () => {
  const io = maintenanceClient()
  assert.deepEqual(Object.keys(browserAttempt(options(io, {event: "Maintain", authorized: true}))), ["recover"])
})
