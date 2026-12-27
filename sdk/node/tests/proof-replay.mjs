import { scalarFixture } from "../../typescript/test/proof/scalar-fixture.mjs"
import assert from "node:assert/strict"
import { cp, mkdtemp, readFile, rm, appendFile, writeFile } from "node:fs/promises"
import { createHash } from "node:crypto"
import { Worker } from "node:worker_threads"
import { once } from "node:events"
import { resolve, join } from "node:path"
import { openProofHost } from "../proof.mjs"

const {binding, client} = await import(join(process.argv[2], "TypedWitness.ScalarWitness.claim.js"))
const {runClaim} = await import(join(process.argv[2], "app.js"))
const fixture = process.env.NOCTIUM_REPLAY_FIXTURE
const ledger = new Uint8Array(await readFile(new URL(
  "../../../runtime/tests/fixtures/ledger-parameters/development.params", import.meta.url)))
const workerConfig = {
  binding,
  addonPath: process.argv[3] === "--scratch-addon"
    ? join(process.argv[2], "noctium_node.node")
    : resolve("build/node-sdk/noctium_node.node"),
  runtimePath: process.env.NOCTIUM_RUNTIME,
  bundleDirectory: join(fixture, "bundle"), srsPath: join(fixture, "web/srs"),
  ...scalarFixture
}
const config = {...workerConfig, chainParameters: async () => ledger}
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
  await rejectBeforeCallback({...config, trustedManifestSha256: "0".repeat(64)})
  await rejectBeforeCallback({...config, bundleDirectory: join(scratch, "bundle")})
  await rejectBeforeCallback({...config, binding: {...binding, contract: "Other"}})
} finally { await rm(scratch, {recursive: true, force: true}) }

for (const chainParameters of [async () => ledger.slice(1), async () => ledger.slice(0, -1),
  async () => new Uint8Array([...ledger, 0]), async () => new Uint8Array(1048577)]) {
  const malformed = openProofHost({...config, chainParameters})
  const progress = []
  try {
    await assert.rejects(runClaim(malformed.host, malformed.transport,
      {onProgress: e => progress.push(e.kind)}), rejectCode("invalid_value"))
    assert.deepEqual(progress, [])
  } finally { await malformed.close() }
}

// Exercise correlation at the worker boundary without exposing native handles.
for (const stale of [false, true]) {
  const attemptId = "a".repeat(64)
  const worker = new Worker(new URL("../proof-worker.mjs", import.meta.url), {
    workerData: {...workerConfig, inputs: {expected: "14", seed: "7"},
      hostContext: {...config.hostContext, attemptId}}
  })
  const exited = once(worker, "exit")
  worker.postMessage({kind: "start", chainParameters: ledger})
  async function cacheRequest() {
    const [step] = await once(worker, "message")
    assert.equal(step.kind, "witness")
    assert.equal(step.name, "cache")
    assert.ok(!("invocationWrites" in step))
    assert.deepEqual(Object.keys(step.request).sort(), ["attemptId", "capability", "operation", "requestId"])
    const {requestId, operation, capability} = step.request
    assert.match(requestId, /^[1-9][0-9]*$/)
    assert.ok(step.request.attemptId === attemptId && operation === "private_state.read.v1" && capability === "private")
    return requestId
  }
  try {
    const requestId = await cacheRequest()
    const reply = {kind: "reply", attemptId, requestId, value: "1"}
    if (stale) {
      worker.postMessage(reply)
      assert.notEqual(await cacheRequest(), requestId)
    } else reply.attemptId = "b".repeat(64)
    worker.postMessage(reply)
    const [denied] = await once(worker, "message")
    assert.deepEqual(Object.keys(denied).sort(), ["code", "kind"])
    assert.ok(denied.kind === "error" && denied.code === "invalid_reply")
    await exited
  } finally { await worker.terminate() }
}

const shutdown = openProofHost(config)
const abandoned = runClaim(shutdown.host, shutdown.transport, {
  onProgress(event) { if (event.kind === "proving") void shutdown.close() }
})
await assert.rejects(abandoned, rejectCode("cancelled"))
await shutdown.close()

const adapter = openProofHost(config)
const app = client(adapter.host, ["prove"], adapter.transport)
// Hold a real provider reply until the public proof promise rejects.
const pending = new AbortController()
const trace = []
let release, timeout
const gate = new Promise(resolve => { release = resolve })
try {
  await assert.rejects(app.prove({public: {expected: 14n}, private: {seed: 7n}, witnesses: {
    cache: async () => {
      trace.push("entered")
      timeout = setTimeout(release, 10000)
      queueMicrotask(() => pending.abort())
      await gate
      trace.push("returned")
      return 1n
    },
    lookup: async () => { trace.push("lookup"); return 14n }
  }}, {signal: pending.signal, onProgress: e => trace.push(e.kind)}), rejectCode("cancelled"))
  assert.deepEqual(trace, ["witness", "entered"])
} finally { clearTimeout(timeout); release() }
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
  assert.deepEqual(trace, ["witness", "entered", "returned"])
  assert.ok(ticks > 0)
  assert.ok(verified.publicIntent.length > 0)
  assert.equal(verified.result, undefined)
  const verdict = {calls, publicBytes: verified.publicIntent.length,
    staleReplyRejected: true, pendingCancellation: true}
  if (process.argv[3] === "--capture-public-intent") {
    await writeFile("node.intent", verified.publicIntent, {flag: "wx", mode: 0o600})
    const publicIntentSha256 = createHash("sha256").update(verified.publicIntent).digest("hex")
    console.log(JSON.stringify({...verdict, passed: true, publicIntentSha256}))
  } else console.log({ticks, ...verdict})
} finally {
  clearInterval(timer)
  await adapter.close()
}
await assert.rejects(runClaim(adapter.host, adapter.transport), rejectCode("cancelled"))
