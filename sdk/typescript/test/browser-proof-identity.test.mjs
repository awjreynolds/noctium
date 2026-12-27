// Exercise the browser worker directly. Replace only its WASM import so the
// public and private halves of one Rust request can be varied independently.
import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { registerHooks } from "node:module"
import { test } from "node:test"
import { scalarFixture } from "./proof/scalar-fixture.mjs"

const worker = new URL("../../web/proof-worker.mjs", import.meta.url)
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const artifact = suffix => readFileSync(new URL(
  "../../../runtime/tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim." + suffix, import.meta.url))
const config = {
  chainParameters: Uint8Array.of(1), srs: Uint8Array.of(2), state: {},
  manifest: encode({entries: [{role: "plan"}, {role: "witnessControl"}]}),
  payloads: [artifact("impact.json"), artifact("witness.control.json")],
  binding: {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "TypedWitness.ScalarWitness", entrypoint: "claim"}
}
const attemptId = "a".repeat(64)
const other = "b".repeat(64)
const identity = {protocolVersion: 2, requestId: "9007199254740993", attemptId,
  name: "lookup", operation: "noctium.lookup.v1", capability: "lookup"}
const request = {...identity, schema: "UIntRange<256>", arguments: [{name: "seed", type: "UIntRange<256>"}]}
const hidden = {...identity, namespace: "noctium", arguments: {seed: "7"}, invocationWrites: {"cache/last": {value: "1"}}}

test("browser proof callback requires the authenticated signature and one public, private and startup identity", async t => {
  const stub = "data:text/javascript," + encodeURIComponent(
    "export default async function init() {}\nexport class AuthenticatedWitness { constructor(...args) { return self.create(args) } }")
  const hook = registerHooks({
    resolve(name, context, next) {
      if (name === "./noctium_witness.js" && context.parentURL?.startsWith(worker.href + "?"))
        return {url: stub, shortCircuit: true}
      return next(name, context)
    }
  })
  t.after(() => {
    hook.deregister()
    delete globalThis.self
    delete globalThis.close
    delete globalThis.postMessage
  })
  let nonce = 0
  async function start(publicChange = {}, privateChange = {}, startup = attemptId, refusal) {
    const messages = []
    const bytes = encode({...hidden, ...privateChange})
    const effects = []
    globalThis.self = {create(args) {
      const [, manifest, payloads, chainParameters, srs, initial, begin] = args
      assert.equal(args.length, 7)
      assert.deepEqual([manifest, payloads, chainParameters, srs],
        [config.manifest, config.payloads, config.chainParameters, config.srs])
      assert.deepEqual(JSON.parse(new TextDecoder().decode(initial)), {state: config.state})
      assert.equal(JSON.parse(new TextDecoder().decode(begin)).abiVersion, 1)
      if (refusal) throw refusal
      return self.runtime
    }, runtime: {
      advanceTransaction() { return encode({abiVersion: 1, status: "need_host", request: {...request, ...publicChange}}) },
      privateRequest() { effects.push("private"); return bytes },
      resume() { effects.push("resume") },
      free() { effects.push("free") }
    }}
    globalThis.close = () => effects.push("close")
    globalThis.postMessage = message => messages.push(message)
    await import(worker.href + "?test=" + ++nonce)
    await self.onmessage({data: {kind: "start", config: {...config, hostContext: {...scalarFixture.hostContext, attemptId: startup}}}})
    if (effects.includes("private")) assert.ok(bytes.every(value => value === 0))
    return {messages, effects}
  }

  const error = {kind: "error", code: "invalid_reply"}
  for (const changed of [{attemptId: other}, {attemptId: undefined}, {name: "cache"},
    {protocolVersion: 1}, {operation: "private_state.read.v1"}, {capability: "private"}, {schema: "Bool"},
    {arguments: []}, {arguments: [{name: "seed", type: "Bool"}]},
    {arguments: [{name: "other", type: "UIntRange<256>"}]},
    {arguments: [{...request.arguments[0], value: "7"}]}]) {
    const publicMismatch = await start(changed)
    assert.deepEqual(publicMismatch, {messages: [error], effects: ["free", "close"]})
  }
  for (const requestId of [undefined, 1, "01", "0", "18446744073709551616"]) {
    assert.deepEqual(await start({requestId}, {requestId}), {messages: [error], effects: ["free", "close"]})
  }
  // Two matching tokens from another attempt must not reach the callback.
  assert.deepEqual(await start({}, {}, other), {messages: [error], effects: ["free", "close"]})
  for (const changed of [{attemptId: other}, {attemptId: undefined}, {requestId: "1"}, {name: "cache"},
    {protocolVersion: 1}, {namespace: "other"}, {operation: "private_state.read.v1"}, {capability: "private"},
    {arguments: {wrong: "7"}}, {arguments: {seed: "7", extra: "private"}}, {arguments: []}]) {
    assert.deepEqual(await start({}, changed), {messages: [error], effects: ["private", "free", "close"]})
  }

  const cache = {name: "cache", operation: "private_state.read.v1", capability: "private"}
  const read = key => start({...cache, arguments: []}, {...cache, arguments: {key}})
  assert.deepEqual(await read("cache/other"), {messages: [error], effects: ["private", "free", "close"]})
  const accepted = await read("cache/last")
  assert.equal(accepted.messages[0].kind, "witness")
  await self.onmessage({data: {kind: "reply", attemptId, requestId: "1", value: "1"}})
  assert.deepEqual(accepted.messages[1], error)
  assert.deepEqual(accepted.effects, ["private", "free", "close"])

  const {messages, effects} = await start()
  const {requestId, operation, capability} = request
  assert.deepEqual(messages, [{kind: "witness", name: "lookup", args: {seed: "7"},
    request: {attemptId, requestId, operation, capability}}])
  await self.onmessage({data: {kind: "reply", requestId, attemptId: other, value: "14"}})
  assert.deepEqual(messages[1], error)
  assert.deepEqual(effects, ["private", "free", "close"])

  for (const fields of [{}, {abiVersion: 2}, {abiVersion: 1, result: "14"}]) {
    const run = await start()
    self.runtime.advanceTransaction = () => encode({...fields, status: "completed"})
    await self.onmessage({data: {kind: "reply", requestId, attemptId, value: "14"}})
    assert.deepEqual(run.messages, [messages[0], error])
    assert.deepEqual(run.effects, ["private", "resume", "free", "close"])
  }

  // A valid reply must preserve the full decimal request ID and the selected result schema.
  const valid = await start()
  let reply, raw
  self.runtime.resume = bytes => {
    raw = bytes
    reply = JSON.parse(new TextDecoder().decode(bytes))
  }
  self.runtime.advanceTransaction = () => encode({abiVersion: 1, status: "completed"})
  self.runtime.prepareProof = () => ({
    proveLocally: async () => ({intentSha256: () => "9".repeat(64), deploymentIntentSha256: () => other, publicIntent: () => Uint8Array.of(9), free() {}}),
    free() {}
  })
  await self.onmessage({data: {kind: "reply", requestId, attemptId, value: "14"}})
  assert.deepEqual(reply, {attemptId, requestId, operation, capability, schema: request.schema,
    protocolVersion: 2, outcome: "value", value: "14"})
  assert.ok(raw.every(byte => byte === 0))
  assert.deepEqual(valid.messages.map(message => message.kind), ["witness", "proving", "verified"])
  assert.equal(valid.messages.at(-1).deploymentIntentSha256, other)
  assert.equal(valid.messages.at(-1).intentSha256, "9".repeat(64))
  assert.deepEqual(valid.effects, ["private", "free", "close"])

  for (const [status, code] of [[8, "invalid_value"], [1, "artifact_mismatch"]])
    assert.deepEqual(await start({}, {}, attemptId, status), {messages: [{kind: "error", code}], effects: ["close"]})
})

test("the browser host asks for the chain parameters once in every proof", async t => {
  const workers = []
  let intentSha256 = "9".repeat(64)
  globalThis.Worker = class {
    constructor(url) {
      assert.equal(url.href, worker.href)
      workers.push(this)
      this.messages = []
    }
    postMessage(message) {
      this.messages.push(message)
      this.onmessage({data: {kind: "verified", intentSha256, deploymentIntentSha256: other, publicIntent: Uint8Array.of(9)}})
    }
    terminate() { this.terminated = true }
  }
  const sdk = new URL("../dist/index.js", import.meta.url).href
  const hook = registerHooks({resolve: (name, context, next) =>
    name === "@noctium/sdk" ? {url: sdk, shortCircuit: true} : next(name, context)})
  t.after(() => { hook.deregister(); delete globalThis.Worker })
  const {openProofHost} = await import("../../web/proof.mjs")
  const options = {...scalarFixture, ...config}
  for (const chainParameters of [undefined, Uint8Array.of(1), "chain"])
    assert.throws(() => openProofHost({...options, chainParameters}), {code: "invalid_value"})
  const answers = [
    [() => undefined, "invalid_value"], [() => new Uint8Array(), "invalid_value"], [() => [1], "invalid_value"],
    [() => "chain", "invalid_value"], [() => { throw Error("private") }, "provider_failed"],
    [async () => { throw Error("private") }, "provider_failed"], [() => Uint8Array.of(1)], [async () => Uint8Array.of(2)]
  ]
  let reads = 0
  const {transport} = openProofHost({...options, chainParameters: () => answers[reads++][0]()})
  for (const [index, [, code]] of answers.entries()) {
    const proving = transport.prove({public: {}, private: {}, respond: () => assert.fail("no witness")})
    if (code) await assert.rejects(proving, error => error.code === code && error.message === code && !("cause" in error))
    else assert.deepEqual(await proving, {deploymentIntentSha256: other, intentSha256: "9".repeat(64), publicIntent: Uint8Array.of(9), result: null})
    const sent = workers[index].messages.map(message => message.config.chainParameters)
    assert.deepEqual(sent, code ? [] : [Uint8Array.of(index - 5)])
    assert.equal(reads, index + 1)
    assert.ok(workers[index].terminated)
  }
  const host = openProofHost({...options, chainParameters: () => Uint8Array.of(1)})
  for (const [digest, code] of [[undefined, "missing_intent_sha256"], ["A".repeat(64), "intent_sha256_mismatch"]]) {
    intentSha256 = digest
    await assert.rejects(host.transport.prove({public: {}, private: {}}), {code, message: code})
  }
})
