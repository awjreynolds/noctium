import { readFileSync } from "node:fs"
import { Worker } from "node:worker_threads"
import { randomBytes } from "node:crypto"
import { fileURLToPath } from "node:url"
import { isAbsolute } from "node:path"
import { checkedIntentDigests, protocolVersions, SdkError } from "../typescript/dist/index.js"

export async function openValueRuntime() {
  const runtime = await import("../web/noctium_witness.js")
  runtime.initSync({module: readFileSync(new URL("../web/noctium_witness_bg.wasm", import.meta.url))})
  return runtime
}

async function readParameters(read) {
  let bytes
  try { bytes = await read() }
  catch { throw new SdkError("provider_failed") }
  if (!(bytes instanceof Uint8Array) || bytes.length === 0) throw new SdkError("invalid_value")
  return new Uint8Array(bytes)
}

export function openProofHost(options) {
  const {chainParameters, ...rest} = options
  const config = structuredClone(rest)
  config.addonPath ??= fileURLToPath(new URL("./noctium_node.node", import.meta.url))
  for (const path of [config.addonPath, config.runtimePath, config.srsPath, config.bundleDirectory])
    if (!isAbsolute(path)) throw new SdkError("invalid_value")
  if (typeof chainParameters !== "function") throw new SdkError("invalid_value")
  const host = Object.freeze({
    ...protocolVersions,
    capabilities: Object.freeze(["prove"]), binding: Object.freeze(config.binding)
  })
  let closed = false
  const active = new Map()
  async function prove(call, {signal, onProgress} = {}) {
    if (closed || signal?.aborted) throw new SdkError("cancelled")
    if (active.size >= 2) throw new SdkError("unavailable_capability")
    const attemptId = randomBytes(32).toString("hex")
    const workerData = {...config, inputs: {...call.public, ...call.private},
      hostContext: {...config.hostContext, attemptId}}
    const worker = new Worker(new URL("./proof-worker.mjs", import.meta.url), {workerData})
    return new Promise((resolve, reject) => {
      let done = false
      const cancel = (reason = new SdkError("cancelled")) => {
        if (done) return
        done = true
        worker.postMessage({kind: "cancel"})
        reject(reason)
      }
      const abort = () => cancel()
      signal?.addEventListener("abort", abort, {once: true})
      const stopped = new Promise(exit => worker.once("exit", () => {
        signal?.removeEventListener("abort", abort)
        active.delete(worker)
        if (!done) reject(new SdkError("proof_failed"))
        done = true
        exit()
      }))
      active.set(worker, {abort, stopped})
      worker.once("error", () => cancel(new SdkError("proof_failed")))
      readParameters(chainParameters).then(bytes => {
        if (!done) worker.postMessage({kind: "start", chainParameters: bytes})
      }, cancel)
      worker.on("message", async message => {
        if (done) return
        try {
          if (message.kind === "error") {
            done = true
            reject(new SdkError(message.code))
            return
          }
          onProgress?.({kind: message.kind})
          if (done) return
          if (message.kind === "verified") {
            const digests = checkedIntentDigests(message)
            done = true
            resolve({...digests, publicIntent: message.publicIntent, result: null})
          } else if (message.kind === "witness") {
            const {request, name, args} = message
            const {requestId} = request
            if (request.attemptId !== attemptId) throw new SdkError("invalid_reply")
            const value = await call.respond(name, args, request)
            if (!done) worker.postMessage({kind: "reply", requestId, attemptId, value})
          }
        } catch (error) {
          cancel(error instanceof SdkError ? error : new SdkError("provider_failed"))
        }
      })
    })
  }
  async function close() {
    closed = true
    const sessions = Array.from(active.values())
    for (const session of sessions) session.abort()
    await Promise.all(sessions.map(session => session.stopped))
  }
  return {host, transport: {prove}, close}
}
