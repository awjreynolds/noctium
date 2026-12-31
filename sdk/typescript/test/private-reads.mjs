import assert from "node:assert/strict"
import {randomBytes} from "node:crypto"
import {schema} from "./generated/PrivateReads.WalletReads.advance.ts"

const operation = "private_state.read.v1"
const namespace = "noctium"
const cells = ["first", "second", "secret"]
const names = cells.map(cell => `private_state.read.PrivateReads.Wallet.${cell}.v1`)
const providers = names.map((input, index) => ({
  input, operation, capability: schema.witnesses[input].capability,
  arguments: {key: "noctium/PrivateReads.Wallet/" + cells[index]}
}))
const operations = [
  {operation, argumentSchema: {key: "Key"}, resultSchema: "SourceCellType"}
]
const wire = value => Buffer.from(JSON.stringify(value))

export function privateReads(attemptId, {fault, browser = false, onRead, count = names.length} = {}) {
  const context = {namespace, attemptId, providers, operations}
  const key = randomBytes(32)
  const values = [3n, 7n, key]
  const calls = []
  const buffers = []
  const replies = []
  const accepted = []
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
      if (cursor === count) return wire({abiVersion: 1, status: "completed"})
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
        accepted.push(value)
        replies.push(ids[cursor++])
      }
      return browser ? wire({abiVersion: 2, status: "ready"}) : wire({abiVersion: 1, status: "accepted"})
    }
  }
  const witnesses = Object.fromEntries(names.map((name, index) => [name, async (args, request) => {
    calls.push(index)
    onRead?.(index)
    assert.equal(Object.keys(args).length, 0)
    assert.equal(request.requestId, ids[index])
    if (index === 1 && fault === "missing") return undefined
    if (index === 2 && fault === "mistyped") return values[1]
    return values[index]
  }]))
  return {calls, replies, values: accepted, witness, context, providers, wire, ready,
    input: {public: {expected: 3n}, private: {}, witnesses},
    close() {
      key.fill(0)
      assert.ok(buffers.every(bytes => bytes.every(byte => byte === 0)))
    }}
}
