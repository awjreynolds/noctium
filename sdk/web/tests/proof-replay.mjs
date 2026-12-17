import { openProofHost } from "./proof.mjs"
import { binding } from "./TypedWitness.ScalarWitness.claim.js"
import { runClaim } from "./app.js"
import { k7 } from "./k7.mjs"

function check(ok, message) { if (!ok) throw Error(message) }
async function asset(path) {
  const response = await fetch(path)
  check(response.ok, "missing fixture")
  return new Uint8Array(await response.arrayBuffer())
}

async function run() {
  check(typeof process === "undefined" && typeof Buffer === "undefined", "unexpected Node globals")
  const manifest = await asset("./bundle/manifest.json")
  const {entries} = JSON.parse(new TextDecoder().decode(manifest))
  const payloads = await Promise.all(entries.map(e => {
    check(/^[a-zA-Z0-9._/-]+$/.test(e.path) && !e.path.includes(".."), "bad path")
    return asset("./bundle/" + e.path)
  }))
  const config = {...k7, binding, manifest, payloads, srs: await asset("./srs")}
  const bad = structuredClone(config)
  bad.payloads[entries.findIndex(e => e.role === "witnessControl")][0] ^= 1
  const events = []
  for (const invalid of [bad, {...config, trustedManifestSha256: "0".repeat(64)}]) {
    const mismatch = openProofHost(invalid)
    try {
      await runClaim(mismatch.host, mismatch.transport, {onProgress: e => events.push(e.kind)})
      throw Error("tampering accepted")
    } catch (error) {
      check(error.code === "artifact_mismatch" && !events.length, "tampering check failed")
    } finally { await mismatch.close() }
  }

  const worker = new Worker("./proof-worker.mjs", {type: "module"})
  function send(message) {
    return new Promise((resolve, reject) => {
      worker.onmessage = e => resolve(e.data)
      worker.onerror = () => reject(Error("worker failed"))
      worker.postMessage(message)
    })
  }
  try {
    const step = await send({kind: "start", config: {...config, inputs: {expected: "14", seed: "7"},
      hostContext: {...config.hostContext, attemptId: "a".repeat(64)}}})
    check(step.kind === "witness" && !("invocationWrites" in step) &&
      !("invocationWrites" in step.request), "unexpected callback data")
    const reply = await send({kind: "reply", requestId: step.request.requestId,
      attemptId: "b".repeat(64), value: "1"})
    check(reply.code === "invalid_reply", "accepted crossed reply")
  } finally { worker.terminate() }

  const adapter = openProofHost(config)
  try {
    const abort = new AbortController()
    try {
      await runClaim(adapter.host, adapter.transport, {signal: abort.signal,
        onProgress(e) { if (e.kind === "witness") abort.abort() }})
      throw Error("cancellation failed")
    } catch (error) { check(error.code === "cancelled", "unexpected cancellation error") }
    const {verified, calls} = await runClaim(adapter.host, adapter.transport, {
      onProgress: e => events.push(e.kind)
    })
    check(calls.join(",") === "cache,cache,lookup,cache,lookup", "callback order")
    check(events.slice(-2).join(",") === "proving,verified", "proof events")
    check(verified.publicIntent.length > 0 && verified.result === undefined, "invalid result")
    return {passed: true, calls, publicBytes: verified.publicIntent.length}
  } finally { await adapter.close() }
}
const result = await run().catch(error => ({passed: false, error: error.code ?? error.message}))
await fetch("./result", {method: "POST", body: JSON.stringify(result)})
