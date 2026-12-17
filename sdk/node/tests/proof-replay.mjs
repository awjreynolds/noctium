import assert from "node:assert/strict"
import { cp, mkdtemp, rm, appendFile } from "node:fs/promises"
import { Worker } from "node:worker_threads"
import { once } from "node:events"
import { resolve, join } from "node:path"
import { openProofHost } from "../proof.mjs"

const {binding, client} = await import(join(process.argv[2], "TypedWitness.ScalarWitness.claim.js"))
const {runClaim} = await import(join(process.argv[2], "app.js"))
const fixture = process.env.NOCTIUM_REPLAY_FIXTURE
const namespace = "noctium"
const read = "private_state.read.v1"
const lookup = "noctium.lookup.v1"
const config = {
  binding, addonPath: resolve("build/node-sdk/noctium_node.node"),
  runtimePath: process.env.NOCTIUM_RUNTIME,
  bundleDirectory: join(fixture, "bundle"), srsPath: join(fixture, "web/srs"),
  trustedManifestSha256: "700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc",
  proofParametersSha256: "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
  k: 7, ttl: 2000000000, state: {total: "0"},
  hostContext: {
    protocolVersion: 1, namespace, baseRevision: "r0",
    capabilities: [
      {id: "private", namespace, keyPrefix: "cache/",
        operations: [read, "private_state.stage.v1", "private_state.compare_exchange.v1"]},
      {id: "lookup", namespace, keyPrefix: "lookup/", operations: [lookup]}
    ],
    operations: [
      {operation: read, argumentSchema: {key: "Key"}, resultSchema: "UIntRange<256>"},
      {operation: lookup, argumentSchema: {seed: "UIntRange<256>"}, resultSchema: "UIntRange<256>"}
    ],
    providers: [
      {input: "cache", operation: read, capability: "private", arguments: {key: "cache/last"}},
      {input: "lookup", operation: lookup, capability: "lookup", arguments: {}}
    ],
    commitCapability: "private"
  }
}
const rejectCode = code => error => error.code === code
async function rejectBeforeCallback(options) {
  const adapter = openProofHost(options)
  const progress = []
  try {
    await assert.rejects(runClaim(adapter.host, adapter.transport,
      {onProgress: e => progress.push(e.kind)}), rejectCode("artifact_mismatch"))
    assert.deepEqual(progress, [])
  } finally { await adapter.close() }
}
const scratch = await mkdtemp(resolve("build/experiments/tamper."))
try {
  await cp(config.bundleDirectory, join(scratch, "bundle"), {recursive: true})
  await appendFile(join(scratch, "bundle/witness/entrypoint.control.json"), " ")
  await rejectBeforeCallback({...config, bundleDirectory: join(scratch, "bundle")})
  await rejectBeforeCallback({...config, binding: {...binding, contract: "Other"}})
} finally { await rm(scratch, {recursive: true, force: true}) }

// Exercise correlation at the worker boundary without exposing native handles.
const worker = new Worker(new URL("../proof-worker.mjs", import.meta.url), {
  workerData: {...config, inputs: {expected: "14", seed: "7"},
    hostContext: {...config.hostContext, attemptId: "a".repeat(64)}}
})
const exited = once(worker, "exit")
const [first] = await once(worker, "message")
assert.equal(first.kind, "witness")
assert.deepEqual(Object.keys(first.request).sort(), ["attemptId", "capability", "operation", "requestId"])
const reply = {kind: "reply", ...first.request, value: "1"}
worker.postMessage(reply)
const [second] = await once(worker, "message")
assert.notEqual(second.request.requestId, first.request.requestId)
worker.postMessage(reply)
assert.deepEqual((await once(worker, "message"))[0], {kind: "error", code: "invalid_reply"})
await exited

const shutdown = openProofHost(config)
const abandoned = runClaim(shutdown.host, shutdown.transport, {
  onProgress(event) { if (event.kind === "proving") void shutdown.close() }
})
await assert.rejects(abandoned, rejectCode("cancelled"))
await shutdown.close()

const adapter = openProofHost(config)
const app = client(adapter.host, ["prove"], adapter.transport)
// More sequential cancellations than the native registry capacity expose handle leaks.
for (let i = 0; i < 10; i++) {
  const attempt = openProofHost(config)
  const controller = new AbortController()
  const task = runClaim(attempt.host, attempt.transport, {
    signal: controller.signal,
    onProgress(e) { if (e.kind === "witness") controller.abort() }
  })
  await assert.rejects(task, rejectCode("cancelled"))
  await attempt.close()
}
const failed = app.prove({public: {expected: 14n}, private: {seed: 7n}, witnesses: {
  cache: async () => { throw Error("private error") }, lookup: async () => 14n
}})
await assert.rejects(failed, error => error.code === "provider_failed" && !error.message.includes("private error"))
let ticks = 0
let proving = false
const timer = setInterval(() => { if (proving) ticks++ }, 5)
try {
  const {verified, calls} = await runClaim(adapter.host, adapter.transport,
    {onProgress: e => { proving = e.kind === "proving" }})
  assert.deepEqual(calls, ["cache", "cache", "lookup", "cache", "lookup"])
  assert.ok(ticks > 0)
  assert.ok(verified.publicIntent.length > 0)
  assert.equal(verified.result, undefined)
  console.log({ticks, calls, publicBytes: verified.publicIntent.length})
} finally {
  clearInterval(timer)
  await adapter.close()
}
await assert.rejects(runClaim(adapter.host, adapter.transport), rejectCode("cancelled"))
