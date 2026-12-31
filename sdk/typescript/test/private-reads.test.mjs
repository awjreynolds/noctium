import assert from "node:assert/strict"
import {randomBytes} from "node:crypto"
import {test} from "node:test"
import {protocolVersions} from "../dist/index.js"
import {driveNativeWitness} from "../../node/transaction.mjs"
import {proveTransaction} from "../../web/transaction.mjs"
import {binding, client, schema} from "./generated/PrivateReads.WalletReads.advance.ts"

const operation = "private_state.read.v1"
const namespace = "noctium"
const attemptId = "a".repeat(64)
const cells = ["first", "second", "secret"]
const names = cells.map(cell => `private_state.read.PrivateReads.Wallet.${cell}.v1`)
const providers = names.map((input, index) => ({
  input, operation, capability: schema.witnesses[input].capability,
  arguments: {key: "noctium/PrivateReads.Wallet/" + cells[index]}
}))
const context = {namespace, attemptId, providers, operations: [
  {operation, argumentSchema: {key: "Key"}, resultSchema: "SourceCellType"}
]}
const wire = value => Buffer.from(JSON.stringify(value))

function invocation(fault, browser = false) {
  const key = randomBytes(32)
  const values = [3n, 7n, key]
  const calls = []
  const buffers = []
  const replies = []
  let cursor = 0
  let failed = false
  const ids = ["5", fault === "repeated" ? "5" : fault === "reordered" ? "4" : "9", "10"]
  const request = () => ({
    attemptId, requestId: ids[cursor], operation, capability: providers[cursor].capability,
    schema: cursor === 2 ? "Bytes<32>" : "UIntRange<256>"
  })
  const ready = new Error("all reads completed")
  const witness = {
    advanceTransaction() {
      const status = JSON.parse(this.advance())
      if (status.request) Object.assign(status.request, {protocolVersion: 2, name: names[cursor], arguments: []})
      return wire(status)
    },
    prepareProof() { throw ready },
    advance() {
      if (failed) return wire({abiVersion: 1, status: "failed"})
      if (cursor === names.length) return wire({abiVersion: 1, status: "completed"})
      return wire({abiVersion: 1, status: "need_host", request: request()})
    },
    privateRequest() {
      const {schema, ...identity} = request()
      const {input, arguments: args} = providers[cursor]
      if (fault === "crossed" && cursor === 1) identity.requestId = ids[0]
      const bytes = wire({...identity, namespace, protocolVersion: 2, name: input, arguments: args})
      buffers.push(bytes)
      return bytes
    },
    resume(bytes) {
      buffers.push(bytes)
      const {value, outcome, error, ...identity} = JSON.parse(new TextDecoder().decode(bytes))
      assert.deepEqual(identity, {...request(), protocolVersion: 2})
      if (outcome === "error") {
        assert.deepEqual(error, {code: "provider_failed"})
        failed = true
      } else {
        assert.equal(outcome, "value")
        assert.ok(cursor === 2 ? value.kind === "bytes" && key.equals(Buffer.from(value.values)) :
          value === String(values[cursor]))
        replies.push(ids[cursor++])
      }
      return browser ? wire({abiVersion: 2, status: "ready"}) : wire({abiVersion: 1, status: "accepted"})
    }
  }
  const witnesses = Object.fromEntries(names.map((name, index) => [name, async (args, request) => {
    calls.push(index)
    assert.equal(Object.keys(args).length, 0)
    assert.equal(request.requestId, ids[index])
    if (index === 1 && fault === "missing") return undefined
    if (index === 2 && fault === "mistyped") return values[1]
    return values[index]
  }]))
  const host = {...protocolVersions, binding, capabilities: ["prove"]}
  const app = client(host, host.capabilities, {async prove(input) {
    if (browser) {
      const signatures = providers.map(({input, capability, arguments: args}, index) => ({
        name: input, operation, capability, privateKey: args.key, parameters: [],
        resultType: index === 2 ? "Bytes<32>" : "UIntRange<256>"
      }))
      const config = {binding, hostContext: context,
        manifest: wire({entries: [{role: "plan"}, {role: "witnessControl"}]}),
        payloads: [wire({contractName: binding.contract, entrypoint: binding.entrypoint}), wire({witnesses: signatures})]}
      await assert.rejects(proveTransaction(witness, config, input), error => error === ready)
    } else await driveNativeWitness(witness, context, input)
    return {intentSha256: "b".repeat(64), result: null}
  }})
  return {calls, replies, async run() {
    try { await app.prove({public: {expected: 3n}, private: {}, witnesses}) }
    finally {
      key.fill(0)
      assert.ok(buffers.every(bytes => bytes.every(byte => byte === 0)))
    }
  }}
}

for (const adapter of ["Node", "browser"]) test(`${adapter} routes generated reads with their own values, types and IDs`, async () => {
  const call = invocation(undefined, adapter === "browser")
  await call.run()
  assert.deepEqual(call.calls, [0, 1, 2])
  assert.deepEqual(call.replies, ["5", "9", "10"])
})

for (const [fault, code, calls, replies] of [
  ["crossed", "invalid_reply", 1, 1],
  ["repeated", "invalid_reply", 1, 1],
  ["reordered", "invalid_reply", 1, 1],
  ["missing", "invalid_value", 2, 1],
  ["mistyped", "invalid_value", 3, 2]
]) {
  test(`generated client stops at a ${fault} private read`, async () => {
    const call = invocation(fault)
    await assert.rejects(call.run(), {code, message: code})
    assert.equal(call.calls.length, calls)
    assert.equal(call.replies.length, replies)
  })
}
