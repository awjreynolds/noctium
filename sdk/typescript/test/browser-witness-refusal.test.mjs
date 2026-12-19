import assert from "node:assert/strict"
import {registerHooks} from "node:module"
import {test} from "node:test"
import {SdkError} from "../dist/index.js"

const worker = new URL("../../web/tests/transaction-replay.mjs", import.meta.url)
const adapter = new URL("../../web/transaction.mjs", import.meta.url)
const stubs = new Map([
  ["./noctium_witness.js", `export default null; export const BrowserClient = null;
    export class AuthenticatedWitness { constructor() { return globalThis.refusalWitness } }`],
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
      return {...loaded, source: Buffer.from(loaded.source).toString("utf8") + "\nexport {checkWitnessRefusal}\n"}
    }
  })
  const startup = Promise.withResolvers()
  const fetch = t.mock.method(globalThis, "fetch", async () => { throw Error("replay disabled") })
  globalThis.postMessage = startup.resolve
  try {
    const {checkWitnessRefusal} = await import(worker.href)
    assert.deepEqual(await startup.promise, {passed: false, error: "browser_setup_failed"})
    return checkWitnessRefusal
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
const config = {binding, hostContext: {attemptId, namespace},
  manifest: encode({entries: [{role: "plan"}, {role: "witnessControl"}]}),
  payloads: [encode({contractName: binding.contract, entrypoint: binding.entrypoint}), encode({witnesses: [cache, lookup]})]}

async function replay(probe, {schedule = [cache, cache, lookup], noStage = false, crossed = false, repeated = false,
  effect = () => {}} = {}) {
  const trace = [], records = new Map()
  const journal = {casCounts: {created: 0, cached: 0}, async read(record) { return records.get(record) }}
  const refusal = new SdkError("provider_failed")
  let pending, step = 0
  globalThis.refusalWitness = {
    advance() {
      const signature = schedule[step]
      if (!signature) return encode({abiVersion: 1, status: "completed"})
      const {name, operation, capability, parameters} = signature
      pending = {name, operation, capability, protocolVersion: 2, attemptId, requestId: repeated ? "1" : String(step + 1)}
      return encode({abiVersion: 1, status: "need_host", request: {...pending, arguments: parameters, schema}})
    },
    privateRequest() {
      const args = pending.name === "cache" ? {key} : {seed: "7"}
      const invocationWrites = noStage && pending.name === "lookup" ? {} : {[key]: {value: "1"}}
      const requestId = crossed && pending.name === "lookup" ? "9" : pending.requestId
      return encode({...pending, requestId, namespace, arguments: args, invocationWrites})
    },
    resume(bytes) {
      assert.equal(decode(bytes).requestId, pending.requestId)
      trace.push("resumed")
      ++step
      return encode({status: "ready"})
    },
    prepareProof() { trace.push("prepared"); throw refusal },
    free() { trace.push("freed") }
  }
  try {
    const result = await probe(config, {public: {expected: "14"}, private: {seed: "7"},
      async respond(name) {
        trace.push(name)
        if (name === "cache") return "1"
        effect(records, journal)
        throw refusal
      }}, journal)
    assert.equal(result, refusal)
    return trace
  } catch (error) {
    assert.equal(trace.includes("prepared"), false, "refused invocation entered WASM proof preparation")
    throw error
  } finally { delete globalThis.refusalWitness }
}

test("Chrome replay requires staged witness refusal without proof preparation or durable writes", async t => {
  const probe = await loadProbe(t)
  await t.test("requires two cache replies and the actual staged lookup", async () => {
    assert.deepEqual(await replay(probe), ["cache", "resumed", "cache", "resumed", "lookup", "freed"])
    for (const options of [{schedule: [cache, lookup]}, {noStage: true}, {crossed: true}, {repeated: true}])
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
})
