import { checkedIntentDigests, protocolVersions, SdkError } from "@noctium/sdk"

async function readParameters(read) {
  let bytes
  try { bytes = await read() }
  catch { throw new SdkError("provider_failed") }
  if (!(bytes instanceof Uint8Array) || bytes.length === 0) throw new SdkError("invalid_value")
  return new Uint8Array(bytes)
}

export function openProofHost(options) {
  const {chainParameters, ...rest} = options
  if (typeof chainParameters !== "function") throw new SdkError("invalid_value")
  const config = structuredClone(rest)
  const host = Object.freeze({
    ...protocolVersions,
    capabilities: Object.freeze(["prove"]), binding: Object.freeze(config.binding)
  })
  const active = new Set()
  let closed = false
  async function prove(call, {signal, onProgress} = {}) {
    if (closed || signal?.aborted) throw new SdkError("cancelled")
    if (active.size >= 2) throw new SdkError("unavailable_capability")
    const attemptId = Array.from(crypto.getRandomValues(new Uint8Array(32)),
      byte => byte.toString(16).padStart(2, "0")).join("")
    const inputs = {...call.public, ...call.private}
    const worker = new Worker(new URL("./proof-worker.mjs", import.meta.url), {type: "module"})
    return new Promise((resolve, reject) => {
      function finish(error, value) {
        if (!active.delete(abort)) return
        signal?.removeEventListener("abort", abort)
        worker.terminate()
        if (error) reject(error)
        else resolve(value)
      }
      const abort = () => finish(new SdkError("cancelled"))
      active.add(abort)
      signal?.addEventListener("abort", abort, {once: true})
      worker.onerror = worker.onmessageerror = () => finish(new SdkError("proof_failed"))
      worker.onmessage = async ({data}) => {
        if (!active.has(abort)) return
        try {
          if (data.kind === "error") return finish(new SdkError(data.code))
          onProgress?.({kind: data.kind})
          if (!active.has(abort)) return
          if (data.kind === "verified") return finish(null, {...checkedIntentDigests(data),
            publicIntent: data.publicIntent, result: null})
          if (data.kind === "witness") {
            const {request, name, args} = data
            const {requestId} = request
            if (request.attemptId !== attemptId) throw new SdkError("invalid_reply")
            const value = await call.respond(name, args, request)
            if (active.has(abort)) worker.postMessage({kind: "reply", attemptId, requestId, value})
          }
        } catch (error) {
          finish(error instanceof SdkError ? error : new SdkError("provider_failed"))
        }
      }
      readParameters(chainParameters).then(bytes => {
        if (!active.has(abort)) return
        try {
          worker.postMessage({kind: "start", config: {...config, chainParameters: bytes,
            inputs, hostContext: {...config.hostContext, attemptId}}})
        } catch { finish(new SdkError("invalid_value")) }
      }, finish)
    })
  }
  async function close() {
    closed = true
    for (const abort of active) abort()
  }
  return {host, transport: {prove}, close}
}
