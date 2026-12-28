import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { readFile } from "node:fs/promises"
import { resolve, join } from "node:path"
import { pathToFileURL } from "node:url"
import { loadPairBinding } from "./load-pair-binding.mjs"
import { scalarFixture } from "./proof/scalar-fixture.mjs"

const [fixturePath, bundlesPath] = process.argv.slice(2)
assert.ok(fixturePath && bundlesPath && process.argv.length === 4,
  "pass the prepared SDK directory and the pinned pair bundle directory")
const matrixPath = process.env.NOCTIUM_PAIR_MATRIX
assert.ok(matrixPath, "set NOCTIUM_PAIR_MATRIX to the Lean pair matrix TSV")

const digest = bytes => createHash("sha256").update(bytes).digest("hex")
const matrix = await readFile(matrixPath)
assert.equal(digest(matrix),
  "e7c0438c70716107430f2fc44a622d3db777d9df479a950d30039bf105fe7d18", "wrong Lean pair matrix")
const rows = matrix.toString("utf8").trimEnd().split("\n")
assert.equal(rows.length, 128, "matrix size")

const fixture = resolve(fixturePath)
const wasm = join(fixture, "node_modules/@noctium/sdk/web")
const load = path => import(pathToFileURL(path))
const { AuthenticatedWitness, initSync } = await load(join(wasm, "noctium_witness.js"))
initSync({ module: await readFile(join(wasm, "noctium_witness_bg.wasm")) })
const srs = await readFile(join(fixture, "web/srs"))
const chainParameters = await readFile(new URL(
  "../../../runtime/tests/fixtures/ledger-parameters/development.params", import.meta.url))
const contracts = [
  { name: "PairWitness", directory: "pair-witness", namedResult: false,
    bindingSha256: "46d134bad3a9180e5df9511f2cc52851d8978b022fe9d9f6c21725ec02532aa3",
    manifestSha256: "026d5bca4da503a689518ca897c2e63cc007d60ffa0b71d50da2c78897d14c99" },
  { name: "PairCallArguments", directory: "pair-arguments", namedResult: true,
    bindingSha256: "9be7c9b0814e74999ffa273b20bcf7ed798152252adb84d86cb30f55440c0791",
    manifestSha256: "b3d86a823db85b9d52dfc76bb1140c41c5ebf707b44b3cd25f2ccb4656e327eb" }
]
const route = { name: "pair", operation: "noctium.pair.v1", capability: "pair" }
const schema = "Aggregate:t0"
const namespace = "noctium"
const context = {
  protocolVersion: 1, namespace, baseRevision: "r0", commitCapability: "commit",
  capabilities: [
    { id: "pair", namespace, keyPrefix: "lookup/", operations: [route.operation] },
    { id: "private", namespace, keyPrefix: "cache/", operations: ["private_state.stage.v1"] },
    { id: "commit", namespace, keyPrefix: "cache/", operations: ["private_state.compare_exchange.v1"] }
  ],
  operations: [{ operation: route.operation, argumentSchema: { request: schema }, resultSchema: schema }],
  providers: [{ input: route.name, operation: route.operation, capability: route.capability, arguments: {} }]
}
const encode = value => Buffer.from(JSON.stringify(value))
function decode(bytes) {
  try { return JSON.parse(new TextDecoder().decode(bytes)) }
  finally { bytes.fill(0) }
}
function pairWire(amount, okay) {
  return { kind: "struct", id: "TypedWitness.Pair", fields: [
    { name: "amount", value: { kind: "uint", maximum: "255", value: amount } },
    { name: "okay", value: { kind: "bool", value: okay } }
  ] }
}

async function checkContract({ name, directory, namedResult, bindingSha256, manifestSha256 }, contractIndex) {
  const contract = `TypedWitness.${name}`
  const { binding, client } = await loadPairBinding(fixture,
    join(fixture, "compiled/bindings/typescript", `${contract}.claim.ts`), bindingSha256)
  assert.deepEqual(binding, { contract, entrypoint: "claim", profile: "midnight-ledger-10-zkir-4.0.0-rc.2" })
  const bundle = resolve(bundlesPath, directory)
  const manifest = await readFile(join(bundle, "manifest.json"))
  assert.equal(digest(manifest), manifestSha256, `wrong ${name} bundle`)
  const payloads = await Promise.all(JSON.parse(manifest).entries.map(({ path }) => readFile(join(bundle, path))))
  const descriptor = encode({ abiVersion: 1, profile: binding.profile, trustedManifestSha256: manifestSha256,
    proofParametersSha256: scalarFixture.proofParametersSha256, k: scalarFixture.k, ttl: scalarFixture.ttl })
  const host = { binding, sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2, capabilities: ["prove"] }
  const counts = { completed: 0, failed: 0 }
  for (const [index, row] of rows.entries()) {
    const [expected, amount, flag, replyAmount, replyFlag, status] = row.split("\t")
    const label = `${contract} row ${index + 1} (${row})`
    const attemptId = (contractIndex * rows.length + index + 1).toString(16).padStart(64, "0")
    const request = { amount: BigInt(amount), okay: flag === "1" }
    const reply = { amount: BigInt(replyAmount), okay: replyFlag === "1" }
    const argumentsWire = { request: pairWire(amount, request.okay) }
    const failed = new Error("pair witness refused")
    let callbacks = 0
    let metadata
    const app = client(host, ["prove"], {
      async prove(call) {
        assert.deepEqual(call.public, { expected }, label)
        assert.deepEqual(call.private, argumentsWire, label)
        const initial = encode({ state: { total: amount } })
        const begin = encode({ abiVersion: 1, inputs: { ...call.public, ...call.private },
          hostContext: { ...context, attemptId } })
        let witness
        try {
          witness = new AuthenticatedWitness(descriptor, manifest, payloads, chainParameters, srs, initial, begin)
        } finally {
          initial.fill(0)
          begin.fill(0)
        }
        try {
          const pending = decode(witness.advance())
          assert.equal(pending.abiVersion, 1, label)
          assert.equal(pending.status, "need_host", label)
          const { requestId } = pending.request
          assert.match(requestId, /^[1-9][0-9]*$/, label)
          metadata = { attemptId, requestId, operation: route.operation, capability: route.capability }
          const header = { ...route, ...metadata, schema, protocolVersion: 2 }
          assert.deepEqual(pending.request, { ...header, arguments: [{ name: "request", type: schema }] }, label)
          const hidden = decode(witness.privateRequest())
          const { invocationWrites, arguments: args, ...privateMetadata } = hidden
          for (const [key, value] of Object.entries({ ...route, ...metadata, protocolVersion: 2 })) {
            assert.equal(privateMetadata[key], value, `${label} ${key}`)
          }
          assert.deepEqual(invocationWrites, {}, label)
          assert.deepEqual(args, argumentsWire, label)
          const value = await call.respond(route.name, args, metadata)
          assert.deepEqual(value, pairWire(replyAmount, reply.okay), label)
          const wire = encode({ ...metadata, schema, protocolVersion: 2, outcome: "value", value })
          try {
            assert.deepEqual(decode(witness.resume(wire)), { abiVersion: 2, status: "ready" }, label)
          } finally { wire.fill(0) }
          const terminal = decode(witness.advance())
          assert.equal(terminal.abiVersion, 1, label)
          assert.equal(terminal.status, status, label)
          if (status === "failed") {
            assert.equal(terminal.error.code, "execution_rejected", label)
            assert.ok(!Object.hasOwn(terminal, "result"), label)
            throw failed
          }
          assert.deepEqual(terminal.result, pairWire(expected, true), label)
          const result = namedResult ? { amount: terminal.result.fields[0].value.value } : null
          return { result, intentSha256: "9".repeat(64), publicIntent: new Uint8Array() }
        } finally { witness.free() }
      }
    })
    const execution = app.prove({
      public: { expected: BigInt(expected) }, private: { request },
      witnesses: {
        pair(args, requestMetadata) {
          callbacks++
          assert.deepEqual(args, { request }, label)
          assert.deepEqual(requestMetadata, metadata, label)
          return reply
        }
      }
    })
    if (status === "failed") await assert.rejects(execution, error => error === failed, label)
    else assert.deepEqual((await execution).result, namedResult ? { amount: BigInt(expected) } : undefined, label)
    assert.equal(callbacks, 1, label)
    counts[status]++
  }
  return { rows: rows.length, ...counts }
}

const results = {}
for (const [index, contract] of contracts.entries()) {
  results[contract.name] = await checkContract(contract, index)
}
console.log(JSON.stringify(results))
