import { approvals, interruptible, preparationInterrupted, transact } from "../typescript/dist/transaction.js"
import { protocolVersions, SdkError } from "../typescript/dist/index.js"

const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const encode = value => new TextEncoder().encode(JSON.stringify(value))

// The worker owns the BrowserClient. The journal stays on the application's origin.
// Rust decodes and checks each service reply against the pending request.
export function browserAttempt({client, profile, attemptId, contractAddress, event,
  approve, checkpoint, journal, provider, dropSubmitAcknowledgement = false}) {
  const decide = approvals(profile, attemptId, approve, contractAddress, event)
  let dropped = false
  function fail(requestId) {
    client.complete(requestId, encode({kind: "failure"}))
    client.poll()
  }
  async function step(command, signal) {
    if (command !== "restore") client.command(command)
    for (let i = 0; i < 2048; i++) {
      if (signal?.aborted) throw preparationInterrupted
      const status = decode(client.poll())
      const metadata = client.request()
      if (!metadata.byteLength) {
        if (!status.busy) return status
        continue
      }
      const request = decode(metadata)
      if (request.profile !== profile || request.abiVersion !== protocolVersions.abiVersion) throw new SdkError("invalid_reply")
      const {operation, requestId} = request
      const approval = operation === "funding.native.v1" || operation === "approval.sign.v1"
      if (approval) {
        try {
          const approved = command === "prepare" && await decide(request, signal)
          if (!approved) throw new SdkError("signing_refused")
        } catch (error) {
          if (signal?.aborted) throw preparationInterrupted
          fail(requestId)
          throw error
        }
        if (signal?.aborted) throw preparationInterrupted
        // An asynchronous decision must not release a newer request's private bytes.
        const current = client.request()
        if (current.length !== metadata.length || !metadata.every((byte, i) => current[i] === byte))
          throw new SdkError("invalid_reply")
      }
      const privateBytes = request.hasPrivateArguments ? client.privateRequest() : new Uint8Array()
      try {
        let reply
        if (["journal.load.v1", "journal.persist.v1", "private_state.compare_exchange.v1"].includes(operation)) {
          try {
            reply = await journal.reply(request, privateBytes)
          } catch (error) {
            // Only a journal operation issued by this command can report failure.
            // Rust consumes the original request and decides whether to retry.
            const expected = operation === "journal.load.v1" ? command === "restore"
              : operation === "private_state.compare_exchange.v1" ? command === "commit"
              : ["submit", "cancel", "observe", "commit"].includes(command)
            if (!expected) throw error
            reply = {kind: "failure"}
          }
        } else {
          if (operation === "chain.submit.v1" && command !== "submit") throw new SdkError("invalid_reply")
          const transaction = client.transactionRequest()
          try {
            reply = await interruptible(signal, async () => provider(operation,
              transaction.length ? decode(transaction) : undefined, privateBytes, approval))
          } catch (error) {
            if (signal?.aborted) throw preparationInterrupted
            if (command !== "prepare") throw error
            fail(requestId)
            throw new SdkError("provider_failed")
          }
          if (signal?.aborted) throw preparationInterrupted
          if (dropSubmitAcknowledgement && operation === "chain.submit.v1" && !dropped) {
            dropped = true
            reply = {kind: "failure"}
          }
        }
        // A provider getter or toJSON hook can abort during serialization.
        let wire
        try { wire = encode(reply) }
        catch (error) {
          if (signal?.aborted) throw preparationInterrupted
          if (command !== "prepare") throw error
          fail(requestId)
          throw new SdkError("provider_failed")
        }
        try {
          if (signal?.aborted) throw preparationInterrupted
          client.complete(requestId, wire)
        } finally { wire.fill(0) }
      } finally { privateBytes.fill(0) }
    }
    throw new SdkError("provider_failed")
  }
  const driver = {
    profile, attemptId, contractAddress, event, step,
    wait: () => new Promise(resolve => setTimeout(resolve, 500)),
    async checkpoint(transactionId) {
      const context = client.recoveryContext()
      try { await checkpoint({attemptId, transactionId, contractAddress, event, context}) }
      finally { context.fill(0) }
    }
  }
  return {
    submit: options => transact(driver, undefined, options),
    recover: (transactionId, options) => transact(driver, transactionId, options)
  }
}

// Authenticate the pending signature before reading any private arguments.
// The generated binding decodes argument values only after both identities agree.
function witnessArguments(witness, request, signatures, attemptId, namespace) {
  const {requestId, name, operation, capability, schema, arguments: parameters} = request
  const signature = signatures.find(item => item.name === name)
  if (typeof attemptId !== "string" || !/^[0-9a-f]{64}$/.test(attemptId) ||
      typeof namespace !== "string" || !/^[A-Za-z0-9_.:-]{1,128}$/.test(namespace) || request.attemptId !== attemptId ||
      request.protocolVersion !== protocolVersions.witnessProtocolVersion ||
      typeof requestId !== "string" || !/^[1-9][0-9]{0,19}$/.test(requestId) || BigInt(requestId) >= 1n << 64n ||
      !signature || signature.operation !== operation || signature.capability !== capability ||
      signature.resultType !== schema || !Array.isArray(parameters) ||
      parameters.length !== signature.parameters.length ||
      !parameters.every((arg, i) => arg && Object.keys(arg).length === 2 &&
        arg.name === signature.parameters[i].name && arg.type === signature.parameters[i].type))
    throw new SdkError("invalid_reply")
  const bytes = witness.privateRequest()
  try {
    const hidden = decode(bytes)
    const args = hidden?.arguments
    const keyed = signature.privateKey != null
    if (hidden?.protocolVersion !== request.protocolVersion || hidden.namespace !== namespace ||
        hidden.attemptId !== attemptId || hidden.requestId !== requestId || hidden.name !== name ||
        hidden.operation !== operation || hidden.capability !== capability ||
        !args || typeof args !== "object" || Array.isArray(args) ||
        Object.keys(args).length !== parameters.length + Number(keyed) ||
        !parameters.every(arg => Object.hasOwn(args, arg.name)) || (keyed && args.key !== signature.privateKey))
      throw new SdkError("invalid_reply")
    return args
  } finally { bytes.fill(0) }
}

// Prepare a fresh deployment and call on one authenticated WASM target.
// The returned proved call stays in the same worker until both clients are created.
export async function proveTransaction(Witness, config, call) {
  const {binding, manifest, payloads, srs, trustedManifestSha256, proofParametersSha256,
    k, ttl, state, hostContext} = config
  const {attemptId, namespace} = hostContext
  const descriptor = encode({abiVersion: protocolVersions.abiVersion, profile: binding.profile, trustedManifestSha256,
    proofParametersSha256, k, ttl})
  const initial = encode({state})
  const begin = encode({abiVersion: protocolVersions.abiVersion, hostContext, inputs: {...call.public, ...call.private}})
  let witness
  try {
    witness = new Witness(descriptor, manifest, payloads, srs, initial, begin)
    // The WASM constructor authenticated the manifest and its ordered payloads.
    const {entries} = decode(manifest)
    const artifact = role => decode(payloads[entries.findIndex(row => row.role === role)])
    const plan = artifact("plan")
    const signatures = artifact("witnessControl").witnesses
    if (plan.contractName !== binding.contract || plan.entrypoint !== binding.entrypoint)
      throw new SdkError("artifact_mismatch")
    if (plan.returns?.length) throw new SdkError("unavailable_capability")
    for (;;) {
      const status = decode(witness.advance())
      if (status?.abiVersion !== protocolVersions.abiVersion) throw new SdkError("invalid_reply")
      if (status.status === "completed") break
      if (status.status !== "need_host" || !status.request)
        throw new SdkError("invalid_reply")
      const args = witnessArguments(witness, status.request, signatures, attemptId, namespace)
      const {requestId, name, operation, capability, schema} = status.request
      const value = await call.respond(name, args, {attemptId, requestId, operation, capability})
      const reply = encode({protocolVersion: protocolVersions.witnessProtocolVersion, outcome: "value", value,
        attemptId, requestId, operation, capability, schema})
      try { witness.resume(reply) } finally { reply.fill(0) }
    }
    const proof = witness.prepareProof()
    try { return await proof.proveLocally() } finally { proof.free() }
  } finally {
    witness?.free()
    initial.fill(0)
    begin.fill(0)
  }
}
