import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { readFile } from "node:fs/promises"
import { resolve, join } from "node:path"
import { pathToFileURL } from "node:url"

const matrixPath = process.env.NOCTIUM_SCALAR_MATRIX
assert.ok(matrixPath, "set NOCTIUM_SCALAR_MATRIX to the Lean matrix TSV")
const matrix = await readFile(matrixPath)
assert.equal(createHash("sha256").update(matrix).digest("hex"),
  "d26499c1c3597c4fc2af77dc6eaf347a94977083edf213abf5b4f831a980c9f5", "wrong Lean callback matrix")
const rows = matrix.toString("utf8").trimEnd().split("\n")
const samples = [0, 1, 14, 255]
assert.equal(rows.length, samples.length ** 2 * 32, "matrix size")

assert.ok(process.argv[2], "pass the prepared SDK directory")
const fixture = resolve(process.argv[2])
const wasm = join(fixture, "node_modules/@noctium/sdk/web")
const load = path => import(pathToFileURL(resolve(path)))
const { scalarFixture } = await load("sdk/typescript/test/proof/scalar-fixture.mjs")
const { AuthenticatedWitness, initSync } = await load(join(wasm, "noctium_witness.js"))
initSync({ module: await readFile(join(wasm, "noctium_witness_bg.wasm")) })
const { binding, client } = await load(join(fixture, "TypedWitness.ScalarWitness.claim.ts"))
const bundle = join(fixture, "web/bundle")
const manifest = await readFile(join(bundle, "manifest.json"))
assert.equal(createHash("sha256").update(manifest).digest("hex"), scalarFixture.trustedManifestSha256)
const payloads = await Promise.all(JSON.parse(manifest).entries.map(entry => readFile(join(bundle, entry.path))))
const srs = await readFile(join(fixture, "web/srs"))
const chainParameters = await readFile(new URL(
  "../../../runtime/tests/fixtures/ledger-parameters/development.params", import.meta.url))
const encode = value => Buffer.from(JSON.stringify(value))
function decode(bytes) {
  try { return JSON.parse(new TextDecoder().decode(bytes)) }
  finally { bytes.fill(0) }
}
const descriptor = encode({ abiVersion: 1, profile: binding.profile,
  trustedManifestSha256: scalarFixture.trustedManifestSha256, proofParametersSha256: scalarFixture.proofParametersSha256,
  k: scalarFixture.k, ttl: scalarFixture.ttl })
const host = { binding, sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, capabilities: ["prove"] }
const read = { name: "cache", operation: "private_state.read.v1", capability: "private" }
const lookup = { name: "lookup", operation: "noctium.lookup.v1", capability: "lookup" }
const routes = [read, read, lookup, read, lookup]

async function replay(expected, seed, replies, attemptId) {
  const initial = encode({ state: { total: String(seed) } })
  const hostContext = { ...scalarFixture.hostContext, attemptId }
  const trace = []
  const record = (name, args) => {
    trace.push({ name, args })
    return BigInt(replies[trace.length - 1])
  }
  let status
  const app = client(host, ["prove"], {
    async prove(call) {
      const begin = encode({ abiVersion: 1, inputs: { ...call.public, ...call.private }, hostContext })
      const witness = new AuthenticatedWitness(descriptor, manifest, payloads, chainParameters, srs, initial, begin)
      begin.fill(0)
      try {
        const seen = new Set()
        for (;;) {
          const step = decode(witness.advance())
          assert.equal(step.abiVersion, 1)
          if (step.status === "completed" || step.status === "failed") {
            status = step.status
            break
          }
          assert.equal(step.status, "need_host")
          const { name, attemptId: requestedAttempt, requestId, operation, capability, schema, protocolVersion } = step.request
          assert.equal(requestedAttempt, attemptId)
          assert.equal(protocolVersion, 2)
          assert.equal(schema, "UIntRange<256>")
          assert.match(requestId, /^[1-9][0-9]*$/)
          assert.ok(!seen.has(requestId), "repeated request ID")
          seen.add(requestId)
          const route = routes[trace.length]
          assert.deepEqual({ name, operation, capability }, route)
          const hidden = decode(witness.privateRequest())
          assert.deepEqual(hidden.invocationWrites, { "cache/last": { type: schema, value: "1" } })
          for (const key of ["requestId", "attemptId", "operation", "capability", "name", "protocolVersion"]) {
            assert.equal(hidden[key], step.request[key], key)
          }
          assert.deepEqual(hidden.arguments, route === read ? { key: "cache/last" } : { seed: String(seed) })
          const request = { attemptId, requestId, operation, capability }
          const value = await call.respond(name, hidden.arguments, request)
          const wire = encode({ ...request, schema, protocolVersion, outcome: "value", value })
          let accepted
          try {
            accepted = decode(witness.resume(wire))
          } catch (error) {
            assert.equal(error, 4, "unexpected control ABI error")
            assert.deepEqual(decode(witness.advance()), step, "rejected reply changed the pending request")
            assert.deepEqual(decode(witness.privateRequest()), hidden, "rejected reply changed private state")
            status = "waiting"
            break
          } finally { wire.fill(0) }
          assert.deepEqual(accepted, { abiVersion: 2, status: "ready" })
        }
      } finally { witness.free() }
      return { result: null }
    }
  })
  await app.prove({ public: { expected: BigInt(expected) }, private: { seed: BigInt(seed) }, witnesses: {
    cache: args => record("cache", args),
    lookup: args => record("lookup", args)
  } })
  assert.deepEqual(trace, routes.slice(0, trace.length).map(route => ({ name: route.name,
    args: route === read ? {} : { seed: BigInt(seed) } })))
  return [status, trace.length]
}

let index = 0
const counts = { waiting: 0, failed: 0, completed: 0 }
for (const expected of samples) {
  for (const seed of samples) {
    for (let mask = 0; mask < 32; mask++) {
      const fields = rows[index].split("\t")
      const replies = [1, 1, expected, 1, expected].map((value, bit) => (value + ((mask >> bit) & 1)) % 256)
      const label = `expected=${expected}, seed=${seed}, mask=${mask}`
      assert.equal(fields.length, 10, label)
      assert.deepEqual(fields.slice(0, 8), [expected, seed, mask, ...replies].map(String), label)
      const [status, count] = await replay(expected, seed, replies, (++index).toString(16).padStart(64, "0"))
      assert.deepEqual([status, String(count)], fields.slice(8), label)
      counts[status]++
    }
  }
}
console.log(JSON.stringify({ rows: index, ...counts }))
