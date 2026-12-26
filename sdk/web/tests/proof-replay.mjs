import { openProofHost } from "./proof.mjs"
import { binding, client } from "./TypedWitness.ScalarWitness.claim.js"
import { runClaim } from "./app.js"
import { scalarFixture } from "./scalar-fixture.mjs"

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
  const config = {...scalarFixture, binding, manifest, payloads, srs: await asset("./srs")}
  const ledger = await asset("./chain.params")
  const options = {...config, chainParameters: async () => ledger}
  const bad = {...structuredClone(config), chainParameters: options.chainParameters}
  bad.payloads[entries.findIndex(e => e.role === "witnessControl")][0] ^= 1
  const events = []
  for (const invalid of [bad, {...options, trustedManifestSha256: "0".repeat(64)}]) {
    const mismatch = openProofHost(invalid)
    try {
      await runClaim(mismatch.host, mismatch.transport, {onProgress: e => events.push(e.kind)})
      throw Error("tampering accepted")
    } catch (error) {
      check(error.code === "artifact_mismatch" && !events.length, "tampering check failed")
    } finally { await mismatch.close() }
  }

  for (const chainParameters of [async () => new Uint8Array(), async () => ledger.slice(1),
    async () => ledger.slice(0, -1), async () => new Uint8Array([...ledger, 0]),
    async () => new Uint8Array(1048577)]) {
    const malformed = openProofHost({...config, chainParameters})
    try {
      await runClaim(malformed.host, malformed.transport, {onProgress: e => events.push(e.kind)})
      throw Error("malformed chain parameters accepted")
    } catch (error) {
      check(error.code === "invalid_value" && !events.length, "chain parameters check failed")
    } finally { await malformed.close() }
  }

  for (const stale of [false, true]) {
    const attemptId = "a".repeat(64)
    const worker = new Worker("./proof-worker.mjs", {type: "module"})
    function send(message) {
      return new Promise((resolve, reject) => {
        worker.onmessage = e => resolve(e.data)
        worker.onerror = () => reject(Error("worker failed"))
        worker.postMessage(message)
      })
    }
    function cacheRequest(step) {
      check(step.kind === "witness" && step.name === "cache" && !("invocationWrites" in step) &&
        Object.keys(step.request).sort().join() === "attemptId,capability,operation,requestId" &&
        step.request.attemptId === attemptId && step.request.operation === "private_state.read.v1" &&
        step.request.capability === "private" && typeof step.request.requestId === "string" &&
        /^[1-9][0-9]*$/.test(step.request.requestId), "unexpected callback data")
      return step.request.requestId
    }
    try {
      const requestId = cacheRequest(await send({kind: "start", config: {...config, chainParameters: ledger,
        inputs: {expected: "14", seed: "7"}, hostContext: {...config.hostContext, attemptId}}}))
      const reply = {kind: "reply", requestId, attemptId, value: "1"}
      if (stale) {
        check(cacheRequest(await send(reply)) !== requestId, "reused callback ID")
      } else reply.attemptId = "b".repeat(64)
      const denied = await send(reply)
      check(Object.keys(denied).sort().join() === "code,kind" &&
        denied.kind === "error" && denied.code === "invalid_reply", "accepted invalid reply")
    } finally { worker.terminate() }
  }

  const adapter = openProofHost(options)
  try {
    const abort = new AbortController()
    try {
      await runClaim(adapter.host, adapter.transport, {signal: abort.signal,
        onProgress(e) { if (e.kind === "witness") abort.abort() }})
      throw Error("cancellation failed")
    } catch (error) { check(error.code === "cancelled", "unexpected cancellation error") }
    // Hold a real provider reply until the public proof promise rejects.
    const app = client(adapter.host, ["prove"], adapter.transport)
    const pending = new AbortController()
    const trace = []
    let release, timeout
    const gate = new Promise(resolve => { release = resolve })
    try {
      await app.prove({public: {expected: 14n}, private: {seed: 7n}, witnesses: {
        cache: async () => {
          trace.push("entered")
          timeout = setTimeout(release, 10000)
          queueMicrotask(() => pending.abort())
          await gate
          trace.push("returned")
          return 1n
        },
        lookup: async () => { trace.push("lookup"); return 14n }
      }}, {signal: pending.signal, onProgress: e => trace.push(e.kind)})
      throw Error("accepted cancelled proof")
    } catch (error) {
      check(error.code === "cancelled" && trace.join() === "witness,entered", "pending cancellation failed")
    } finally { clearTimeout(timeout); release() }
    const refusedTrace = []
    const diagnostic = new Error("private cache diagnostic", {cause: "private callback detail"})
    try {
      await app.prove({public: {expected: 14n}, private: {seed: 7n}, witnesses: {
        cache: async () => { refusedTrace.push("cache"); throw diagnostic },
        lookup: async () => { refusedTrace.push("lookup"); return 14n }
      }}, {onProgress: e => refusedTrace.push(e.kind)})
      throw Error("accepted failed callback")
    } catch (error) {
      check(error !== diagnostic && error.code === "provider_failed" &&
        error.message === "provider_failed" && error.cause === undefined &&
        !error.stack?.includes(diagnostic.message), "callback refusal was not sanitized")
    }
    const {verified, calls} = await runClaim(adapter.host, adapter.transport, {
      onProgress: e => events.push(e.kind)
    })
    check(calls.join(",") === "cache,cache,lookup,cache,lookup", "callback order")
    check(trace.join() === "witness,entered,returned", "late reply advanced cancelled proof")
    check(refusedTrace.join() === "witness,cache", "failed callback advanced proof")
    check(events.slice(-2).join(",") === "proving,verified", "proof events")
    check(verified.publicIntent.length > 0 && verified.result === undefined, "invalid result")
    const verdict = {passed: true, calls, publicBytes: verified.publicIntent.length,
      staleReplyRejected: true, pendingCancellation: true}
    const capture = /^#public-intent=([0-9a-f]{32})$/.exec(location.hash)
    if (capture) {
      const response = await fetch("./public-intent/" + capture[1], {
        method: "POST", body: verified.publicIntent, mode: "same-origin", redirect: "error"
      })
      check(response.status === 204, "public intent handoff failed")
      const digest = await crypto.subtle.digest("SHA-256", verified.publicIntent)
      verdict.publicIntentSha256 = Array.from(new Uint8Array(digest),
        byte => byte.toString(16).padStart(2, "0")).join("")
    }
    return verdict
  } finally { await adapter.close() }
}
const result = await run().catch(error => ({passed: false, error: error.code ?? error.message}))
await fetch("./result", {method: "POST", body: JSON.stringify(result)})
