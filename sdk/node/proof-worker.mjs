import { createRequire } from "node:module"
import { parentPort as port, workerData as config } from "node:worker_threads"
import { createHash, randomBytes } from "node:crypto"
import { readFileSync } from "node:fs"
import { join } from "node:path"

const json = value => Buffer.from(JSON.stringify(value))
function parse(bytes) {
  try { return JSON.parse(bytes.toString("utf8")) }
  finally { bytes.fill(0) }
}
function secret(value, use) {
  try { return use(value) }
  finally { value.fill(0) }
}
function check(ok) { if (!ok) throw Error("invalid response") }
function pinned(path, digest) {
  const data = readFileSync(path)
  check(createHash("sha256").update(data).digest("hex") === digest)
  return data
}

const INVALID_CHAIN_PARAMETERS = 8

let native, target, control, proof, descriptor, chainParameters, srs, pending, signatures
let failure = "unavailable_capability"
function start() {
  native = createRequire(import.meta.url)(config.addonPath)
  native.loadRuntime(config.runtimePath)
  try { native.checkChainParameters(chainParameters) }
  catch (error) {
    if (error.status === INVALID_CHAIN_PARAMETERS) failure = "invalid_value"
    throw error
  }
  failure = "artifact_mismatch"
  const {bundleDirectory, trustedManifestSha256, proofParametersSha256, k, ttl, binding} = config
  const manifest = parse(pinned(join(bundleDirectory, "manifest.json"), trustedManifestSha256))
  function artifact(path) {
    const entry = manifest.entries.find(e => e.path === path)
    return pinned(join(bundleDirectory, path), entry.sha256)
  }
  const plan = parse(artifact("plan/entrypoint.impact.json"))
  check(manifest.profile === binding.profile && plan.contractName === binding.contract &&
    plan.entrypoint === binding.entrypoint)
  if (plan.returns?.length) {
    failure = "unavailable_capability"
    throw Error("unsupported return")
  }
  const witness = artifact("witness/entrypoint.control.json")
  srs = pinned(config.srsPath, proofParametersSha256)
  descriptor = {abiVersion: 1, profile: binding.profile, trustedManifestSha256, proofParametersSha256, k, ttl}
  target = secret(randomBytes(32), coins => secret(json({state: config.state}), state =>
    native.contextBegin(json({...descriptor, bundleDirectory}), state, srs, coins)))
  failure = "invalid_value"
  const begin = {abiVersion: 1, inputs: config.inputs, hostContext: config.hostContext}
  control = secret(json(begin), data => native.controlBegin(target, witness, data))
  // Read signatures from the same pinned control payload Rust accepted.
  signatures = parse(witness).witnesses
  advance()
}

function advance() {
  failure = "invalid_reply"
  const step = parse(native.controlAdvance(control))
  check(step?.abiVersion === 1)
  if (step.status === "completed") {
    port.postMessage({kind: "proving"})
    return prove()
  }
  check(step.status === "need_host")
  const request = step.request
  const {attemptId, requestId, operation, capability, schema, name} = request
  const {namespace} = config.hostContext
  const signature = signatures.find(item => item.name === name)
  check(request.protocolVersion === 2 && typeof attemptId === "string" && /^[0-9a-f]{64}$/.test(attemptId) &&
    attemptId === config.hostContext.attemptId && typeof namespace === "string" && /^[a-zA-Z0-9_.:-]{1,128}$/.test(namespace) &&
    typeof requestId === "string" && /^[1-9][0-9]{0,19}$/.test(requestId) && BigInt(requestId) < 1n << 64n &&
    signature && signature.operation === operation && signature.capability === capability &&
    signature.resultType === schema)
  const parameters = request.arguments
  check(Array.isArray(parameters) && parameters.length === signature.parameters.length &&
    parameters.every((arg, i) => Object.keys(arg).length === 2 &&
      arg.name === signature.parameters[i].name && arg.type === signature.parameters[i].type))
  const hidden = parse(native.controlPrivate(control))
  check(hidden.protocolVersion === 2 && hidden.namespace === namespace &&
    hidden.requestId === requestId && hidden.attemptId === attemptId && hidden.name === name &&
    hidden.operation === operation && hidden.capability === capability)
  const args = hidden.arguments
  const keyed = signature.privateKey != null
  check(args && typeof args === "object" && !Array.isArray(args) &&
    Object.keys(args).length === parameters.length + Number(keyed) &&
    parameters.every(arg => Object.hasOwn(args, arg.name)) &&
    (!keyed || args.key === signature.privateKey))
  pending = {attemptId, requestId, operation, capability, schema}
  port.postMessage({kind: "witness", name, args,
    request: {attemptId, requestId, operation, capability}})
}

function prove() {
  failure = "proof_failed"
  const details = {...descriptor, proofServiceCapability: "host.prover", maxResponseBytes: 1048576}
  proof = secret(randomBytes(32), coins =>
    native.proofBegin(json(details), target, control, chainParameters, srs, coins))
  target = control = undefined
  // Rust request IDs span uint64. Preserve the original decimal JSON token.
  const step = JSON.parse(native.proofAdvance(proof).toString("utf8"),
    (key, value, context) => key === "requestId" ? JSON.rawJSON(context.source) : value)
  check(step.status === "need_proof")
  const {requestId, operation, capability, profile} = step
  const reply = secret(randomBytes(32), coins => native.localProve(native.proofRequest(proof), coins))
  const meta = json({abiVersion: 1, requestId, operation, capability, profile})
  const verified = parse(native.proofResume(proof, meta, reply))
  check(verified.status === "proved" && !verified.funded && !verified.submitted)
  const publicIntent = Uint8Array.from(Buffer.from(verified.publicIntentHex, "hex"))
  check(publicIntent.length > 0 && createHash("sha256").update(publicIntent).digest("hex") === verified.publicIntentSha256)
  finish({kind: "verified", publicIntent, intentSha256: verified.intentSha256,
    deploymentIntentSha256: verified.deploymentIntentSha256})
}

function finish(message) {
  port.removeAllListeners("message")
  for (const [handle, method] of [[proof, "proofFree"], [control, "controlFree"], [target, "contextFree"]]) {
    if (handle) {
      try { native[method](handle) }
      catch { message = {kind: "error", code: "proof_failed"} }
    }
  }
  port.postMessage(message)
  port.close()
}
port.on("message", reply => {
  try {
    if (reply.kind === "cancel") return finish({kind: "error", code: "cancelled"})
    if (reply.kind === "start") {
      check(!chainParameters)
      chainParameters = Buffer.from(reply.chainParameters)
      return start()
    }
    check(pending && reply.kind === "reply" && reply.requestId === pending.requestId &&
      reply.attemptId === pending.attemptId)
    const bytes = json({...pending, protocolVersion: 2, outcome: "value", value: reply.value})
    secret(bytes, data => parse(native.controlResume(control, data)))
    pending = undefined
    advance()
  } catch { finish({kind: "error", code: failure}) }
})
