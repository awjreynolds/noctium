import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {test} from "node:test"
import {proveTransaction} from "../../web/transaction.mjs"
import {scalarFixture} from "./proof/scalar-fixture.mjs"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const artifact = suffix => readFileSync(new URL(
  "../../../runtime/tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim." + suffix, import.meta.url))
const proved = {intentSha256: () => "9".repeat(64), deploymentIntentSha256: () => undefined, free() { assert.fail("a successful proof was freed") }}
const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "TypedWitness.ScalarWitness", entrypoint: "claim"}
const attemptId = "a".repeat(64)
const other = "b".repeat(64)
const schema = "UIntRange<256>"
const lookup = {protocolVersion: 2, requestId: "9007199254740993", attemptId,
  name: "lookup", operation: "noctium.lookup.v1", capability: "lookup"}
const cache = {...lookup, requestId: "1", name: "cache", operation: "private_state.read.v1", capability: "private"}

// Use the real adapter and generated signatures. Vary the two WASM request
// halves independently and observe exactly when private data leaves the host.
function replay({identity = lookup, publicChange, privateChange, startup, abiVersion = 1,
  completion = {abiVersion: 1}} = {}) {
  const read = identity === cache
  const request = {...identity, schema, arguments: read ? [] : [{name: "seed", type: schema}], ...publicChange}
  const hidden = {...identity, namespace: "noctium", arguments: read ? {key: "cache/last"} : {seed: "7"},
    invocationWrites: {"cache/last": {value: "1"}}, ...privateChange}
  const config = {...scalarFixture, binding, hostContext: {...scalarFixture.hostContext, attemptId, ...startup},
    manifest: encode({entries: [{role: "witnessControl"}, {role: "plan"}]}),
    payloads: [artifact("witness.control.json"), artifact("impact.json")]}
  const effects = [], buffers = []
  let callback, reply
  const witness = {
    advanceTransaction() { return encode(reply ? {status: "completed", ...completion} : {abiVersion, status: "need_host", request}) },
    privateRequest() {
      effects.push("private")
      const bytes = encode(hidden)
      buffers.push(bytes)
      return bytes
    },
    resume(bytes) {
      effects.push("resume")
      buffers.push(bytes)
      reply = decode(bytes)
      return encode({abiVersion: 2, status: "ready"})
    },
    prepareProof() {
      effects.push("prepare")
      return {proveLocally: async () => proved, free() { effects.push("proof.free") }}
    }
  }
  const result = proveTransaction(witness, config, {
    async respond(...args) {
      effects.push("callback")
      callback = args
      return read ? "1" : "14"
    }
  }).finally(() => {
    for (const bytes of buffers) assert.ok(bytes.every(byte => byte === 0))
  })
  return {result, effects, observed: () => ({callback, reply})}
}

test("browser transaction dispatches only the authenticated key or named arguments", async () => {
  for (const identity of [cache, lookup]) {
    const run = replay({identity})
    assert.deepEqual(await run.result, {proved, intentSha256: "9".repeat(64), result: null})
    const {name, requestId, operation, capability} = identity
    const args = identity === cache ? {key: "cache/last"} : {seed: "7"}
    assert.deepEqual(run.observed(), {
      callback: [name, args, {attemptId, requestId, operation, capability}],
      reply: {protocolVersion: 2, outcome: "value", value: identity === cache ? "1" : "14",
        attemptId, requestId, operation, capability, schema}
    })
    assert.deepEqual(run.effects, ["private", "callback", "resume", "prepare", "proof.free"])
  }
})

test("browser transaction verifies the completion ABI before preparing a proof", async () => {
  for (const completion of [{}, {abiVersion: 2}]) {
    const run = replay({completion})
    await assert.rejects(run.result, {code: "invalid_reply", message: "invalid_reply"})
    assert.deepEqual(run.effects, ["private", "callback", "resume"])
  }
})

async function reject(changes, privateRead = false) {
  const run = replay(changes)
  await assert.rejects(run.result, {code: "invalid_reply", message: "invalid_reply"})
  assert.deepEqual(run.effects, privateRead ? ["private"] : [])
}

test("browser transaction rejects crossed public signatures before reading private bytes", async () => {
  await reject({abiVersion: 2})
  await reject({startup: {attemptId: other}})
  await reject({startup: {namespace: "bad/path"}, privateChange: {namespace: "bad/path"}})
  for (const change of [{protocolVersion: 1}, {attemptId: other}, {name: "cache"}, {name: "missing"},
    {operation: cache.operation}, {capability: cache.capability}, {schema: "Bool"}, {arguments: []},
    {arguments: [{name: "wrong", type: schema}]}, {arguments: [{name: "seed", type: "Bool"}]},
    {arguments: [{name: "seed", type: schema, value: "7"}]}, {arguments: [null]}])
    await reject({publicChange: change, privateChange: change})
  for (const requestId of [undefined, 1, "0", "01", "18446744073709551616"])
    await reject({publicChange: {requestId}, privateChange: {requestId}})
})

test("browser transaction rejects crossed private requests before callback and resume", async () => {
  for (const privateChange of [{protocolVersion: 1}, {attemptId: other}, {namespace: "other"}, {name: "cache"},
    {requestId: "1"}, {operation: cache.operation}, {capability: cache.capability}, {arguments: {wrong: "7"}},
    {arguments: {seed: "7", extra: "private"}}, {arguments: null}])
    await reject({privateChange}, true)
  for (const args of [{}, {key: "cache/other"}, {key: "cache/last", seed: "7"}])
    await reject({identity: cache, privateChange: {arguments: args}}, true)
})

test("browser proof and transaction adapters forbid raw witness advancement", () => {
  const raw = /\.\s*advance\s*\(/
  assert.match("witness.advance()", raw)
  for (const path of ["transaction.mjs", "proof-worker.mjs", "tests/transaction-replay.mjs"]) {
    const source = readFileSync(new URL("../../web/" + path, import.meta.url), "utf8")
    assert.doesNotMatch(source, raw, path)
  }
})
