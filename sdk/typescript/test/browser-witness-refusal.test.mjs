import assert from "node:assert/strict"
import {registerHooks} from "node:module"
import {test} from "node:test"
import {SdkError} from "../dist/index.js"
import {proveRetainedTransaction} from "../../web/transaction.mjs"

const worker = new URL("../../web/tests/transaction-replay.mjs", import.meta.url)
const adapter = new URL("../../web/transaction.mjs", import.meta.url)
const stubs = new Map([
  ["./noctium_witness.js", "export default null; export const AuthenticatedWitness = null, BrowserClient = null, BrowserContractTarget = null"],
  ["./browser-localnet.js", "export const Journal = null, providerReply = null"],
  ["./TypedWitness.ScalarWitness.claim.js", "export const binding = null"],
  ["./recover.js", "export const recoverClaim = null"],
  ["./app.js", "export const runFresh = null"],
  ["./k7.mjs", "export const k7 = null, planSha256 = null, receiptIdentity = null"]
])

async function loadProbe(t) {
  const hook = registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL === worker.href) {
        if (specifier === "./transaction.mjs") return {url: adapter.href, shortCircuit: true}
        if (stubs.has(specifier)) return {url: "data:text/javascript," + encodeURIComponent(stubs.get(specifier)), shortCircuit: true}
      }
      return next(specifier, context)
    },
    load(url, context, next) {
      const loaded = next(url, context)
      if (url !== worker.href) return loaded
      return {...loaded, source: Buffer.from(loaded.source).toString("utf8") +
        "\nexport {beginRetainedWitness, checkWitnessRefusal}\n"}
    }
  })
  const startup = Promise.withResolvers()
  const fetch = t.mock.method(globalThis, "fetch", async () => { throw Error("replay disabled") })
  globalThis.postMessage = startup.resolve
  try {
    const probes = await import(worker.href)
    assert.deepEqual(await startup.promise, {passed: false, error: "browser_setup_failed"})
    return probes
  } finally {
    fetch.mock.restore()
    delete globalThis.postMessage
    hook.deregister()
  }
}

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const attemptId = "a".repeat(64)
const namespace = "noctium"
const key = "cache/last"
const schema = "UIntRange<256>"
const cache = {name: "cache", operation: "private_state.read.v1", capability: "private",
  resultType: schema, parameters: [], privateKey: key}
const lookup = {name: "lookup", operation: "noctium.lookup.v1", capability: "lookup",
  resultType: schema, parameters: [{name: "seed", type: schema}]}
const binding = {profile: "test", contract: "ScalarWitness", entrypoint: "claim"}
const config = {binding, k: 7, ttl: 800, proofParametersSha256: "c".repeat(64), srs: Uint8Array.of(1),
  hostContext: {attemptId, namespace},
  manifest: encode({entries: [{role: "plan"}, {role: "witnessControl"}]}),
  payloads: [encode({contractName: binding.contract, entrypoint: binding.entrypoint}), encode({witnesses: [cache, lookup]})]}
const failed = {abiVersion: 1, status: "failed", error: {code: "execution_rejected"}}
const claim = {public: {expected: "14"}, private: {seed: "7"}}

function retainedWitness(config, state, trace, {schedule = [cache, cache, lookup], noStage = false,
  crossed = false, repeated = false, wrongResume = false, wrongAdvance = false, refusing = true,
  ready = {abiVersion: 2, status: "ready"}, completed = {abiVersion: 1, status: "completed"},
  buffers = [], statusExtra, advanceBytes, makePrivateBytes = encode, failureBytes, failedBytes} = {}) {
  let pending, step = 0, refused = false
  return {
    advance() {
      if (refused) return failedBytes ?? encode(wrongAdvance ? {...failed, extra: "unexpected"} : failed)
      if (advanceBytes) return advanceBytes
      const signature = schedule[step]
      if (!signature) return encode(completed)
      const {name, operation, capability, parameters} = signature
      pending = {name, operation, capability, protocolVersion: 2, attemptId: config.hostContext.attemptId,
        requestId: repeated ? "1" : String(step + 1)}
      return encode({abiVersion: 1, status: "need_host", request: {...pending, arguments: parameters, schema}, ...statusExtra})
    },
    privateRequest() {
      const args = pending.name === "cache" ? {key} : {seed: "7"}
      const invocationWrites = noStage && pending.name === "lookup" ? {} : {[key]: {type: schema, value: "1"}}
      const requestId = crossed && pending.name === "lookup" ? "9" : pending.requestId
      const bytes = makePrivateBytes({...pending, requestId, namespace, arguments: args, invocationWrites})
      buffers.push(bytes)
      return bytes
    },
    resume(bytes) {
      const {name, ...identity} = pending
      buffers.push(bytes)
      const reply = decode(bytes)
      if (refusing && name === "lookup") {
        assert.deepEqual(reply, {...identity, schema, outcome: "error", error: {code: "provider_failed"}})
        trace.push("refused")
        refused = true
        return failureBytes ?? encode(wrongResume ? {...failed, abiVersion: 2} : failed)
      }
      assert.deepEqual(reply, {...identity, schema, outcome: "value", value: name === "cache" ? "1" : "14"})
      trace.push("resumed")
      ++step
      return ready instanceof Uint8Array ? ready : encode(ready)
    },
    cancelToState() {
      assert.equal(refused, true)
      trace.push("cancelled")
      return state
    },
    prepareProof() {
      trace.push("prepared")
      assert.equal(refusing, false)
      return {async proveLocally() { trace.push("proved"); return "success" }, free() { trace.push("proof freed") }}
    },
    free() { trace.push("freed") }
  }
}

async function checkAdapterRejection(options, expectedTrace, bufferCount) {
  const trace = [], buffers = []
  const witness = retainedWitness(config, undefined, trace, {refusing: false, buffers, ...options})
  const observed = {...witness, privateRequest() {
    trace.push("private")
    return witness.privateRequest()
  }}
  await assert.rejects(proveRetainedTransaction(observed, config, {...claim, async respond(name) {
    trace.push(name)
    if (options.refusing && name === "lookup") throw new SdkError("provider_failed")
    return "1"
  }}), {code: "invalid_reply", message: "invalid_reply"})
  assert.deepEqual(trace, expectedTrace)
  assert.equal(buffers.length, bufferCount)
  for (const bytes of buffers) assert.ok(bytes.every(byte => byte === 0))
}

test("browser adapter rejects a duplicate request before the second private read", async () => {
  await checkAdapterRejection({schedule: [cache, cache], repeated: true}, ["private", "cache", "resumed"], 2)
})

test("browser adapter rejects extra status fields before reading private bytes", async () => {
  await checkAdapterRejection({statusExtra: {extra: true}}, [], 0)
})

const malformedReply = () => encode("private sentinel").slice(0, -1)

test("browser adapter redacts malformed private replies and erases their bytes", async () => {
  await checkAdapterRejection({makePrivateBytes: malformedReply}, ["private"], 1)
  await checkAdapterRejection({schedule: [lookup], makePrivateBytes(request) {
    const bytes = encode({...request, arguments: {seed: "x"}})
    bytes[bytes.lastIndexOf(0x78)] = 0xff
    return bytes
  }}, ["private"], 1)
})

test("browser adapter redacts malformed progress and failure replies", async () => {
  await checkAdapterRejection({advanceBytes: malformedReply()}, [], 0)
  for (const key of ["failureBytes", "failedBytes"])
    await checkAdapterRejection({schedule: [lookup], refusing: true, [key]: malformedReply()},
      ["private", "lookup", "refused"], 2)
})

test("browser adapter requires the typed success acknowledgement before advancing", async () => {
  for (const ready of [
    {abiVersion: 1, status: "ready"},
    {abiVersion: 2, status: "accepted"},
    {abiVersion: 2, status: "ready", extra: true},
    new TextEncoder().encode("not json"),
  ]) await checkAdapterRejection({schedule: [cache, cache], ready}, ["private", "cache", "resumed"], 2)
})

test("browser adapter rejects exposed witness results before proof preparation", async () => {
  for (const completed of [
    {abiVersion: 1, status: "completed", result: null},
    {abiVersion: 1, status: "completed", result: "14"},
    {abiVersion: 1, status: "completed", result: null, extra: true},
  ]) await checkAdapterRejection({schedule: [], completed}, [], 0)
})

async function replay(probe, {effect = () => {}, ...options} = {}) {
  const trace = [], records = new Map()
  const journal = {casCounts: {created: 0, cached: 0}, async read(record) { return records.get(record) }}
  const refusal = new SdkError("provider_failed")
  const expectedState = {free() { trace.push("state freed") }}
  const witness = retainedWitness(config, expectedState, trace, options)
  try {
    const result = await probe(witness, config, {...claim,
      async respond(name) {
        trace.push(name)
        if (name === "cache") return "1"
        effect(records, journal)
        throw refusal
      }}, journal)
    assert.equal(result.refusal, refusal)
    assert.equal(result.state, expectedState)
    return {trace, state: result.state}
  } catch (error) {
    assert.equal(trace.includes("prepared"), false, "refused invocation entered WASM proof preparation")
    throw error
  } finally { witness.free() }
}

test("Chrome replay requires staged witness refusal without proof preparation or durable writes", async t => {
  const {beginRetainedWitness, checkWitnessRefusal: probe} = await loadProbe(t)
  await t.test("requires two cache replies and the actual staged lookup", async () => {
    assert.deepEqual((await replay(probe)).trace,
      ["cache", "resumed", "cache", "resumed", "lookup", "refused", "cancelled", "freed"])
    for (const options of [{schedule: [cache, lookup]}, {noStage: true}, {crossed: true}, {repeated: true}])
      await assert.rejects(replay(probe, options), /skipped callbacks/)
  })
  await t.test("requires native refusal on resume and reobservation", async () => {
    for (const options of [{wrongResume: true}, {wrongAdvance: true}])
      await assert.rejects(replay(probe, options), /skipped callbacks/)
  })
  await t.test("blocks proof preparation when WASM reports early completion", async () => {
    await assert.rejects(replay(probe, {schedule: [cache, cache]}), /skipped callbacks/)
  })
  await t.test("detects durable changes after a valid lookup refusal", async () => {
    for (const record of ["state/" + namespace, "attempt/" + attemptId, "cas/" + attemptId, "checkpoint"])
      await assert.rejects(replay(probe, {effect: records => records.set(record, {revision: 1n})}), /changed durable state/)
    await assert.rejects(replay(probe, {effect: (_, journal) => ++journal.casCounts.created}), /changed durable state/)
  })
  await t.test("starts the fresh witness from the exact state returned by cancellation", async () => {
    const {trace, state} = await replay(probe)
    const fresh = {...config, hostContext: {namespace, attemptId: "b".repeat(64)}}
    let begin
    const target = {beginWitness(current, descriptor, srs, inputs) {
      assert.equal(current, state)
      assert.deepEqual(decode(descriptor), {abiVersion: 1, operation: "claim", k: 7, ttl: 800,
        proofParametersSha256: config.proofParametersSha256})
      assert.equal(srs, config.srs)
      assert.deepEqual(decode(inputs), {abiVersion: 1, hostContext: fresh.hostContext, inputs: {expected: "14", seed: "7"}})
      begin = inputs
      return retainedWitness(fresh, state, trace, {refusing: false, schedule: [cache, cache, lookup, cache, lookup]})
    }}
    const witness = beginRetainedWitness(target, state, fresh, claim)
    assert.ok(begin.every(byte => byte === 0))
    assert.equal(await proveRetainedTransaction(witness, fresh, {...claim, async respond(name) {
      return name === "cache" ? "1" : "14"
    }}), "success")
    assert.deepEqual(trace.slice(-3), ["prepared", "proved", "proof freed"])
  })
})
