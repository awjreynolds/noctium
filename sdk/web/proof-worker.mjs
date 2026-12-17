import init, { AuthenticatedWitness } from "./noctium_witness.js"

const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
function check(ok) { if (!ok) throw Error("invalid proof worker input") }

let witness, pending, attemptId
let stage = "start"
let failure = "unavailable_capability"

async function start(config) {
  check(stage === "start")
  stage = "loading"
  await init()
  failure = "artifact_mismatch"
  const {binding, manifest, payloads, srs, trustedManifestSha256, proofParametersSha256,
    k, ttl, state, hostContext, inputs} = config
  const descriptor = encode({abiVersion: 1, profile: binding.profile, trustedManifestSha256,
    proofParametersSha256, k, ttl})
  const begin = encode({abiVersion: 1, inputs, hostContext})
  const initial = encode({state})
  try {
    witness = new AuthenticatedWitness(descriptor, manifest, payloads, srs, initial, begin)
  } finally {
    initial.fill(0)
    begin.fill(0)
  }
  const index = decode(manifest).entries.findIndex(row => row.role === "plan")
  const plan = decode(payloads[index])
  check(plan.contractName === binding.contract && plan.entrypoint === binding.entrypoint)
  failure = "unavailable_capability"
  check(!plan.returns?.length)
  attemptId = hostContext.attemptId
}

async function advance() {
  failure = "invalid_reply"
  const step = decode(witness.advance())
  if (step.status === "completed") {
    stage = "proving"
    failure = "proof_failed"
    postMessage({kind: "proving"})
    const proof = witness.prepareProof()
    try {
      const proved = await proof.proveLocally()
      try {
        const publicIntent = proved.publicIntent().slice()
        check(publicIntent.length > 0)
        finish({kind: "verified", publicIntent})
      } finally { proved.free() }
    } finally { proof.free() }
    return
  }
  check(step.status === "need_host")
  const {name, requestId, operation, capability, schema} = step.request
  const bytes = witness.privateRequest()
  try {
    const hidden = decode(bytes)
    check(hidden.attemptId === attemptId && hidden.requestId === requestId && hidden.name === name)
    pending = {attemptId, requestId, operation, capability, schema}
    stage = "waiting"
    postMessage({kind: "witness", name, args: hidden.arguments,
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
