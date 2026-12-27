import assert from "node:assert/strict"
import {test} from "node:test"
import {proveTransaction, witnessInterrupted} from "../../web/transaction.mjs"
import {SdkError} from "../dist/index.js"

const secret = "private witness text"
const attemptId = "a".repeat(64), namespace = "noctium"
const operation = "noctium.lookup.v1", capability = "lookup", schema = "Field"
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const config = {
  binding: {contract: "Claim", entrypoint: "claim", profile: "profile"}, hostContext: {attemptId, namespace},
  manifest: encode({entries: [{role: "plan"}, {role: "witnessControl"}]}),
  payloads: [encode({contractName: "Claim", entrypoint: "claim", returns: []}),
    encode({witnesses: [{name: "lookup", operation, capability, resultType: schema, parameters: []}]})]
}
const failed = {abiVersion: 1, status: "failed", error: {code: "execution_rejected"}}

function witness(replies) {
  let resumed = false
  return {
    advanceTransaction: () => encode(resumed ? failed : {abiVersion: 1, status: "need_host", request: {attemptId, requestId: "1",
      name: "lookup", operation, capability, schema, protocolVersion: 2, arguments: []}}),
    privateRequest: () => encode({protocolVersion: 2, namespace, attemptId, requestId: "1", name: "lookup",
      operation, capability, arguments: {}}),
    resume(bytes) { replies.push(decode(bytes)); resumed = true; return encode(failed) },
    prepareProof: assert.fail, free() {}
  }
}

const sdkError = (code, change = {}) => Object.assign(new SdkError(code), change)
const hostile = new Proxy(new SdkError("invalid_reply"), {getOwnPropertyDescriptor() { throw Error(secret) }})
const cases = [
  [() => Error(secret), "provider_failed"],
  [() => secret, "provider_failed"],
  [() => undefined, "provider_failed"],
  [() => hostile, "provider_failed"],
  [() => sdkError("invalid_reply"), "invalid_reply"],
  [() => sdkError("invalid_value"), "invalid_value"],
  [() => sdkError("provider_failed"), "provider_failed"],
  [() => sdkError("invalid_value", {cause: secret}), "invalid_value"],
  [() => sdkError("invalid_reply", {message: secret}), "provider_failed"],
  [() => sdkError("invalid_reply", {code: secret}), "provider_failed"],
  // A callback cannot report a chain outcome or its own approval decision.
  ...["rejected", "uncertain", "conflicted", "cancelled", "signing_refused"].map(code =>
    [() => sdkError(code), "provider_failed"]),
  [() => Object.defineProperty(Error(secret), "code", {get() { return "provider_failed" }}), "provider_failed"]
]

function checkRedacted(original, code) {
  return error => {
    assert.notEqual(error, original)
    assert.equal(error.name, "SdkError")
    assert.equal(error.message, code)
    assert.equal(error.code, code)
    assert.equal(error.cause, undefined)
    assert.ok(!error.stack.includes(secret))
    assert.deepEqual(Reflect.ownKeys(error).sort(), Reflect.ownKeys(new SdkError(code)).sort())
    return true
  }
}

test("a browser witness exposes only a fixed code for a failed callback", async () => {
  for (const [make, code] of cases) {
    const replies = []
    const original = make()
    await assert.rejects(proveTransaction(witness(replies), config, {respond() { throw original }}),
      checkRedacted(original, code))
    // Only a provider failure is reported to Rust. It carries no diagnostic.
    assert.deepEqual(replies.map(reply => reply.error), code === "provider_failed" ? [{code}] : [])
  }
})

const unserializable = [{toJSON() { throw Error(secret) }}, 5n]

test("a browser witness exposes only a fixed code for a value that cannot be serialized", async () => {
  for (const value of unserializable) {
    const replies = []
    const provider = {public: {}, private: {}, respond: async () => value}
    await assert.rejects(proveTransaction(witness(replies), config, provider), checkRedacted(value, "invalid_reply"))
    assert.deepEqual(replies, [])
  }
})

test("a browser witness exposes only a fixed code when Rust refuses a value", async () => {
  const refusing = {...witness([]), resume() { throw Error(secret) }}
  await assert.rejects(proveTransaction(refusing, config, {respond: async () => "5"}),
    checkRedacted(undefined, "invalid_reply"))
})

test("a value that aborts while it is serialized interrupts the witness", async () => {
  for (const toJSON of [() => { throw Error(secret) }, () => "5"]) {
    const abort = new AbortController(), replies = []
    const value = {toJSON() { abort.abort(); return toJSON() }}
    await assert.rejects(proveTransaction(witness(replies), config, {respond: async () => value}, abort.signal),
      error => error === witnessInterrupted)
    assert.deepEqual(replies, [])
  }
})
