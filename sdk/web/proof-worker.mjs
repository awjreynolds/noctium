import init, { AuthenticatedWitness } from "./noctium_witness.js"

const INVALID_CHAIN_PARAMETERS = 8

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
function check(ok) { if (!ok) throw Error("invalid proof worker input") }

let witness, pending, attemptId, namespace, signatures
let stage = "start"
let failure = "unavailable_capability"

async function start(config) {
  check(stage === "start")
  stage = "loading"
  await init()
  failure = "artifact_mismatch"
  const {binding, manifest, payloads, chainParameters, srs, trustedManifestSha256, proofParametersSha256,
    k, ttl, state, hostContext, inputs} = config
  const descriptor = encode({abiVersion: 1, profile: binding.profile, trustedManifestSha256,
    proofParametersSha256, k, ttl})
  const begin = encode({abiVersion: 1, inputs, hostContext})
  const initial = encode({state})
  try {
    witness = new AuthenticatedWitness(descriptor, manifest, payloads, chainParameters, srs, initial, begin)
  } catch (status) {
    if (status === INVALID_CHAIN_PARAMETERS) failure = "invalid_value"
    throw status
  } finally {
    initial.fill(0)
    begin.fill(0)
  }
  // The WASM constructor authenticated the manifest and ordered payloads.
  const {entries} = decode(manifest)
  const artifact = role => decode(payloads[entries.findIndex(row => row.role === role)])
  const plan = artifact("plan")
  signatures = artifact("witnessControl").witnesses
  check(plan.contractName === binding.contract && plan.entrypoint === binding.entrypoint)
  failure = "unavailable_capability"
  check(!plan.returns?.length)
  attemptId = hostContext.attemptId
  namespace = hostContext.namespace
}

async function advance() {
  failure = "invalid_reply"
  const step = decode(witness.advanceTransaction())
  check(step?.abiVersion === 1)
  if (step.status === "completed") {
    check(Object.keys(step).length === 2)
    stage = "proving"
    failure = "proof_failed"
    postMessage({kind: "proving"})
    const proof = witness.prepareProof()
    try {
      const proved = await proof.proveLocally()
      try {
        const publicIntent = proved.publicIntent().slice()
        check(publicIntent.length > 0)
        finish({kind: "verified", publicIntent, intentSha256: proved.intentSha256(),
          deploymentIntentSha256: proved.deploymentIntentSha256()})
      } finally { proved.free() }
    } finally { proof.free() }
    return
  }
  check(step.status === "need_host")
  const {name, requestId, operation, capability, schema} = step.request
  const signature = signatures.find(item => item.name === name)
  check(typeof attemptId === "string" && /^[0-9a-f]{64}$/.test(attemptId) &&
    typeof namespace === "string" && /^[A-Za-z0-9_.:-]{1,128}$/.test(namespace) &&
    step.request.protocolVersion === 2 && step.request.attemptId === attemptId &&
    typeof requestId === "string" && /^[1-9][0-9]{0,19}$/.test(requestId) && BigInt(requestId) < 1n << 64n &&
    signature && signature.operation === operation && signature.capability === capability &&
    signature.resultType === schema)
  const parameters = step.request.arguments
  check(Array.isArray(parameters) && parameters.length === signature.parameters.length &&
    parameters.every((arg, i) => Object.keys(arg).length === 2 &&
      arg.name === signature.parameters[i].name && arg.type === signature.parameters[i].type))
  const bytes = witness.privateRequest()
  try {
    const hidden = decode(bytes)
    check(hidden.protocolVersion === 2 && hidden.namespace === namespace &&
      hidden.attemptId === attemptId && hidden.requestId === requestId && hidden.name === name &&
      hidden.operation === operation && hidden.capability === capability)
    const args = hidden.arguments
    const key = signature.privateKey
    check(args && typeof args === "object" && !Array.isArray(args) &&
      Object.keys(args).length === parameters.length + (key == null ? 0 : 1) &&
      parameters.every(parameter => Object.hasOwn(args, parameter.name)) &&
      (key == null || args.key === key))
    pending = {attemptId, requestId, operation, capability, schema}
    stage = "waiting"
    postMessage({kind: "witness", name, args,
      request: {attemptId, requestId, operation, capability}})
  } finally { bytes.fill(0) }
}

function finish(message) {
  if (stage === "closed") return
  stage = "closed"
  witness?.free()
  postMessage(message)
  close()
}

self.onmessage = async ({data}) => {
  try {
    if (stage === "start" && data.kind === "start") {
      await start(data.config)
    } else {
      check(stage === "waiting" && data.kind === "reply" &&
        data.attemptId === pending.attemptId && data.requestId === pending.requestId)
      const bytes = encode({...pending, protocolVersion: 2, outcome: "value", value: data.value})
      pending = undefined
      stage = "resuming"
      try { witness.resume(bytes) } finally { bytes.fill(0) }
    }
    if (stage !== "closed") await advance()
  } catch { finish({kind: "error", code: failure}) }
}
