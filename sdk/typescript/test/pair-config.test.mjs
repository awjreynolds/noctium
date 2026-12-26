import assert from "node:assert/strict"
import {test} from "node:test"
import {
  pairConfig, pairHostContext, pairKey, pairNamespace, pairPlanSha256, pairSchema
} from "./proof/pair-config.mjs"

const manifestPin = "05539d4d5eab3c198e2d4862269b1948aa960e9d29e8c5cb67cf6678350ba666"
const pairOperation = "noctium.pair.v1"

test("PairWitness config matches the authenticated funded fixture", () => {
  assert.equal(pairKey, "cache/last")
  assert.equal(pairNamespace, "noctium")
  assert.equal(pairSchema, "Aggregate:t0")
  assert.equal(pairPlanSha256, "def263d2c95246fc5fa6bea50f363823be14f4edda1781365345607e20b9bb92")

  const context = pairHostContext()
  assert.deepEqual(context, {
    protocolVersion: 1,
    namespace: pairNamespace,
    baseRevision: "r0",
    capabilities: [
      {id: "private", namespace: pairNamespace, keyPrefix: "cache/", operations: ["private_state.stage.v1"]},
      {id: "commit", namespace: pairNamespace, keyPrefix: "cache/",
        operations: ["private_state.compare_exchange.v1"]},
      {id: "pair", namespace: pairNamespace, keyPrefix: "lookup/", operations: [pairOperation]}
    ],
    operations: [
      {operation: pairOperation, argumentSchema: {request: pairSchema}, resultSchema: pairSchema}
    ],
    providers: [
      {input: "pair", operation: pairOperation, capability: "pair", arguments: {}}
    ],
    commitCapability: "commit"
  })
})

test("PairWitness config pins the bundle and proof parameters with fresh state", () => {
  const startedAt = Math.floor(Date.now() / 1000)
  const config = pairConfig(manifestPin)
  const endedAt = Math.floor(Date.now() / 1000)

  assert.equal(config.trustedManifestSha256, manifestPin)
  assert.equal(config.proofParametersSha256,
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd")
  assert.equal(config.k, 9)
  assert.ok(config.ttl >= startedAt + 1800 && config.ttl <= endedAt + 1800)
  assert.deepEqual(config.state, {total: "0"})
  assert.deepEqual(config.hostContext, pairHostContext())

  config.state.total = "mutated"
  assert.deepEqual(pairConfig(manifestPin).state, {total: "0"})
})

test("PairWitness host context carries the funded call identity and revision", () => {
  const attemptId = "a".repeat(64)
  const context = pairHostContext({attemptId, baseRevision: "r1"})
  assert.equal(context.attemptId, attemptId)
  assert.equal(context.baseRevision, "r1")
  assert.equal(context.namespace, pairNamespace)
  assert.equal(context.providers[0].input, "pair")
})

test("PairWitness config rejects malformed manifest digests", () => {
  for (const pin of [undefined, null, "", "a".repeat(63), "g".repeat(64), "A".repeat(64)]) {
    assert.throws(() => pairConfig(pin), /missing verified pair manifest digest/)
  }
})
