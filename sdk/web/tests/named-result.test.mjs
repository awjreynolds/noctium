import assert from "node:assert/strict"
import test from "node:test"
import {protocolVersions, SdkError} from "../../typescript/dist/index.js"
import {proveTransaction} from "../transaction.mjs"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const attemptId = "a".repeat(64)
const binding = {contract: "Counter", entrypoint: "run"}

function config(returns = [{name: "answer", type: "string"}], witnesses = [], returnViews) {
  const manifest = encode({entries: [{role: "plan"}, {role: "witnessControl"}]})
  const plan = {contractName: binding.contract, entrypoint: binding.entrypoint, returns}
  if (returnViews !== undefined) plan.returnViews = returnViews
  const payloads = [
    encode(plan),
    encode({witnesses})
  ]
  return {binding, manifest, payloads,
    hostContext: {attemptId, namespace: "test"}}
}

function completedWitness(proved, counts = {}) {
  proved.intentSha256 = () => "1".repeat(64)
  proved.deploymentIntentSha256 = () => undefined
  return {
    advanceTransaction() {
      counts.advances = (counts.advances ?? 0) + 1
      return encode({abiVersion: protocolVersions.abiVersion, status: "completed"})
    },
    prepareProof() {
      counts.prepares = (counts.prepares ?? 0) + 1
      return {
        async proveLocally() { return proved },
        free() { counts.proofFrees = (counts.proofFrees ?? 0) + 1 }
      }
    }
  }
}

async function rejectsCode(promise, code) {
  await assert.rejects(promise, error => error instanceof SdkError && error.code === code)
}

test("a call without declared returns has the wire result null and reads no private result", async () => {
  const counts = {}
  const proved = {privateCallResult() { throw Error("must not read result") }, free() { throw Error("freed") }}
  const output = await proveTransaction(completedWitness(proved, counts), config([]), {respond() {}})
  assert.equal(output.proved, proved)
  assert.equal(output.result, null)
  assert.deepEqual(counts, {advances: 1, prepares: 1, proofFrees: 1})
})

test("composite return views replace their physical fields in the result shape", async () => {
  const resultBytes = encode({point: {x: "1", y: "2"}})
  const proved = {privateCallResult: () => resultBytes, free() { throw Error("successful proof was freed") }}
  const settings = config([{name: "x", type: "string"}, {name: "y", type: "string"}], [],
    [{name: "point", fields: ["x", "y"]}])
  const output = await proveTransaction(completedWitness(proved), settings, {respond() {}})
  assert.equal(output.proved, proved)
  assert.deepEqual(output.result, {point: {x: "1", y: "2"}})
  assert.ok(resultBytes.every(byte => byte === 0))
})

test("unnamed, duplicate, and malformed return declarations fail before witness advancement", async t => {
  for (const [name, returns, views] of [
    ["empty name", [{name: "", type: "string"}], undefined],
    ["missing name", [{type: "string"}], undefined],
    ["returns that are not a list", {answer: "string"}, undefined],
    ["duplicate names", [{name: "answer", type: "string"}, {name: "answer", type: "string"}], undefined],
    ["unknown view field", [{name: "answer", type: "string"}], [{name: "answerView", fields: ["missing"]}]]
  ]) {
    await t.test(name, async () => {
      const counts = {}
      const witness = completedWitness({}, counts)
      await rejectsCode(proveTransaction(witness, config(returns, [], views), {respond() {}}),
        "artifact_mismatch")
      assert.deepEqual(counts, {})
    })
  }
})

test("named result returns the proved call and exact result object, then wipes result bytes", async () => {
  const counts = {}
  const resultBytes = encode({answer: "14"})
  const proved = {
    privateCallResult() { return resultBytes },
    free() { counts.provedFrees = (counts.provedFrees ?? 0) + 1 }
  }
  const output = await proveTransaction(completedWitness(proved, counts), config(), {respond() {}})
  assert.equal(output.proved, proved)
  assert.deepEqual(output.result, {answer: "14"})
  assert.ok(resultBytes.every(byte => byte === 0), "private result bytes were not wiped")
  assert.equal(counts.proofFrees, 1)
  assert.equal(counts.provedFrees ?? 0, 0, "successful proved call should remain caller-owned")
})

test("malformed result JSON, missing fields, and extra fields fail and free the proved call", async t => {
  for (const [name, raw] of [
    ["malformed JSON", "{"],
    ["missing result field", JSON.stringify({other: "14"})],
    ["extra result field", JSON.stringify({answer: "14", extra: true})]
  ]) {
    await t.test(name, async () => {
      const counts = {}
      const resultBytes = new TextEncoder().encode(raw)
      const proved = {
        privateCallResult() { return resultBytes },
        free() { counts.provedFrees = (counts.provedFrees ?? 0) + 1 }
      }
      await rejectsCode(proveTransaction(completedWitness(proved, counts), config(), {respond() {}}),
        "invalid_reply")
      assert.ok(resultBytes.every(byte => byte === 0), "malformed result bytes were not wiped")
      assert.equal(counts.proofFrees, 1)
      assert.equal(counts.provedFrees, 1)
    })
  }
})

test("result accessor errors free the proved call and proof", async () => {
  const counts = {}
  const failure = Error("result read failed")
  const proved = {
    privateCallResult() { throw failure },
    free() { counts.provedFrees = (counts.provedFrees ?? 0) + 1 }
  }
  await assert.rejects(proveTransaction(completedWitness(proved, counts), config(), {respond() {}}),
    error => error === failure)
  assert.equal(counts.proofFrees, 1)
  assert.equal(counts.provedFrees, 1)
})

test("provider refusal resumes the witness as failed and never prepares a proof", async () => {
  const signature = {name: "lookup", operation: "provider.lookup.v1", capability: "lookup",
    resultType: "text", parameters: []}
  const settings = config([{name: "answer", type: "string"}], [signature])
  const hidden = encode({protocolVersion: protocolVersions.witnessProtocolVersion, namespace: "test", attemptId,
    requestId: "1", name: signature.name, operation: signature.operation, capability: signature.capability,
    arguments: {}})
  const counts = {privateBytes: hidden}
  let advanced = 0
  const witness = {
    advanceTransaction() {
      advanced++
      return encode(advanced === 1 ? {abiVersion: protocolVersions.abiVersion, status: "need_host",
        request: {protocolVersion: protocolVersions.witnessProtocolVersion, attemptId, requestId: "1", name: signature.name,
          operation: signature.operation, capability: signature.capability, schema: signature.resultType,
          arguments: []}} : {abiVersion: protocolVersions.abiVersion, status: "failed",
            error: {code: "execution_rejected"}})
    },
    privateRequest() { return hidden },
    resume(bytes) {
      const reply = decode(bytes)
      assert.equal(reply.outcome, "error")
      assert.equal(reply.error.code, "provider_failed")
      counts.refused = true
      return encode({abiVersion: protocolVersions.abiVersion, status: "failed", error: {code: "execution_rejected"}})
    },
    prepareProof() { counts.prepares = (counts.prepares ?? 0) + 1; throw Error("must not prepare proof") }
  }
  // The provider's own error can hold private text, so the caller must get a new one.
  const providerFailure = Object.assign(new SdkError("provider_failed"), {detail: "private text"})
  await assert.rejects(proveTransaction(witness, settings,
    {respond: async () => { throw providerFailure }}), error => {
    assert.ok(error instanceof SdkError)
    assert.notEqual(error, providerFailure)
    assert.equal(error.code, "provider_failed")
    assert.equal(error.message, "provider_failed")
    assert.equal(Object.hasOwn(error, "detail"), false)
    return true
  })
  assert.equal(counts.refused, true)
  assert.equal(counts.prepares ?? 0, 0)
  assert.ok(hidden.every(byte => byte === 0), "private witness arguments were not wiped")
})

test("abort during proof frees both owners without requesting private results", async () => {
  const counts = {}
  const controller = new AbortController()
  const proved = {
    privateCallResult() { counts.read = true; return encode({answer: "14"}) },
    free() { counts.provedFrees = (counts.provedFrees ?? 0) + 1 }
  }
  const witness = completedWitness(proved, counts)
  const prepareProof = witness.prepareProof
  witness.prepareProof = () => ({...prepareProof(), async proveLocally() { controller.abort(); return proved }})
  await rejectsCode(proveTransaction(witness, config(), {}, controller.signal), "cancelled")
  assert.deepEqual(counts, {advances: 1, prepares: 1, proofFrees: 1, provedFrees: 1})
})
