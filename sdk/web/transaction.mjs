import { approvals, interruptible, maintenanceProposal, preparationInterrupted, transactions } from "../typescript/dist/transaction.js"
import { protocolVersions, SdkError } from "../typescript/dist/index.js"

const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const encode = value => new TextEncoder().encode(JSON.stringify(value))

// The worker owns the BrowserClient. The journal stays on the application's origin.
// Rust decodes and checks each service reply against the pending request.
function browserDriver({client, profile, attemptId, contractAddress, event,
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
  return driver
}

export function browserAttempt(options) {
  return transactions(browserDriver(options))
}

function requireWorker() {
  if (typeof WorkerGlobalScope !== "function" || !(globalThis instanceof WorkerGlobalScope))
    throw new SdkError("unavailable_capability")
}

/** Propose a change, have the owner sign it outside this worker, then open a fresh client.
 * `authorize` receives the frozen proposal and returns the canonical tagged signature,
 * or undefined to refuse. The caller keeps `state` unless Rust accepts the signature.
 *
 * The signature covers the contract address, updates and counter. It does not cover the
 * displayed state digests or TTL. The TTL is not an expiry: anyone holding the signature can
 * reuse it with a new TTL until the counter moves. Cancelling, aborting or denying funding
 * after signing does not revoke it. */
export async function authorizeBrowserMaintenance({target, state, action, ttl, profile, contractAddress,
  authorize, clientDescriptor, setup}, signal) {
  requireWorker()
  if (signal?.aborted) throw new SdkError("cancelled")
  if (!Number.isSafeInteger(ttl) || ttl <= 0) throw new SdkError("invalid_value")
  const body = JSON.stringify({abiVersion: protocolVersions.abiVersion, ttl, action})
  const request = new TextEncoder().encode(body)
  // The owner sees the action Rust received. The caller's object may change between reads.
  const requested = JSON.parse(body)
  let reply
  try { reply = target.proposeMaintenance(state, request) }
  catch { throw new SdkError("invalid_reply") }
  const proposal = maintenanceProposal(decodeWitnessReply(reply),
    {profile, contractAddress, action: requested.action, ttl: BigInt(requested.ttl)})
  const signature = await interruptible(signal, async () => {
    try { return await authorize(proposal) } catch { throw new SdkError("signing_refused") }
  })
  if (signal?.aborted) throw new SdkError("cancelled")
  if (!(signature instanceof Uint8Array) || signature.length === 0) throw new SdkError("signing_refused")
  // Rust derives the update again, checks this signature and draws its own entropy.
  try { return target.startMaintenance(state, request, Uint8Array.from(signature), clientDescriptor, setup) }
  catch { throw new SdkError("signing_refused") }
}

/** Fund, approve, submit and commit a client opened by authorizeBrowserMaintenance. */
export function browserMaintenanceAttempt(options) {
  requireWorker()
  return transactions({...browserDriver({...options, event: "Maintain"}), authorized: true})
}

const witnessDecoder = new TextDecoder("utf-8", {fatal: true})

function decodeWitnessReply(bytes) {
  try { return JSON.parse(witnessDecoder.decode(bytes)) }
  catch { throw new SdkError("invalid_reply") }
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
    const hidden = decodeWitnessReply(bytes)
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
  } finally { bytes?.fill(0) }
}

function failedProviderStatus(status) {
  return status?.abiVersion === protocolVersions.abiVersion && status.status === "failed" &&
    status.error?.code === "execution_rejected" && Object.keys(status).length === 3 &&
    Object.keys(status.error).length === 1
}

// Only cancellation before prepareProof leaves the original state in the witness.
export const witnessInterrupted = new SdkError("cancelled")

async function proveWitness(witness, config, call, retained, signal, named = false) {
  const {binding, manifest, payloads, hostContext: {attemptId, namespace}} = config
  // The WASM owner authenticated the manifest and its ordered payloads.
  const {entries} = decode(manifest)
  const artifact = role => decode(payloads[entries.findIndex(row => row.role === role)])
  const plan = artifact("plan")
  const signatures = artifact("witnessControl").witnesses
  if (plan.contractName !== binding.contract || plan.entrypoint !== binding.entrypoint)
    throw new SdkError("artifact_mismatch")
  const returnNames = Array.isArray(plan.returns) ? plan.returns.map(item => item?.name) : []
  if (named) {
    if (!retained || !Array.isArray(plan.returns) || !returnNames.length ||
        returnNames.some(name => typeof name !== "string" || !name.length) ||
        new Set(returnNames).size !== returnNames.length)
      throw new SdkError("artifact_mismatch")
  } else if (plan.returns?.length) throw new SdkError("unavailable_capability")
  const expectedReturns = new Set(returnNames)
  if (named && plan.returnViews != null) {
    if (!Array.isArray(plan.returnViews)) throw new SdkError("artifact_mismatch")
    for (const view of plan.returnViews) {
      if (typeof view?.name !== "string" || !view.name.length ||
          !Array.isArray(view.fields) || !view.fields.length || expectedReturns.has(view.name))
        throw new SdkError("artifact_mismatch")
      for (const field of view.fields) {
        if (typeof field !== "string" || !expectedReturns.delete(field))
          throw new SdkError("artifact_mismatch")
      }
      expectedReturns.add(view.name)
    }
  }
  const seen = new Set()
  for (;;) {
    if (signal?.aborted) throw witnessInterrupted
    const status = decodeWitnessReply(witness.advance())
    if (status?.abiVersion !== protocolVersions.abiVersion) throw new SdkError("invalid_reply")
    if (status.status === "completed") {
      if (retained && Object.keys(status).length !== 2)
        throw new SdkError("invalid_reply")
      break
    }
    if (status.status !== "need_host" || !status.request || Object.keys(status).length !== 3 ||
        seen.has(status.request.requestId))
      throw new SdkError("invalid_reply")
    const args = witnessArguments(witness, status.request, signatures, attemptId, namespace)
    const {requestId, name, operation, capability, schema} = status.request
    seen.add(requestId)
    const identity = {attemptId, requestId, operation, capability}
    const reply = {protocolVersion: protocolVersions.witnessProtocolVersion, ...identity, schema}
    let value
    try { value = await interruptible(signal, () => call.respond(name, args, identity)) }
    catch (error) {
      if (signal?.aborted) throw witnessInterrupted
      if (retained && error instanceof Error && error.code === "provider_failed") {
        const failure = encode({...reply, outcome: "error", error: {code: "provider_failed"}})
        try {
          if (!failedProviderStatus(decodeWitnessReply(witness.resume(failure))) ||
              !failedProviderStatus(decodeWitnessReply(witness.advance())))
            throw new SdkError("invalid_reply")
        } finally { failure.fill(0) }
      }
      throw error
    }
    const success = encode({...reply, outcome: "value", value})
    try {
      if (signal?.aborted) throw witnessInterrupted
      const response = witness.resume(success)
      if (retained) {
        const ready = decodeWitnessReply(response)
        // Successful typed resume uses the witness protocol version.
        if (ready?.abiVersion !== protocolVersions.witnessProtocolVersion || ready.status !== "ready" ||
            Object.keys(ready).length !== 2)
          throw new SdkError("invalid_reply")
      }
    } finally { success.fill(0) }
  }
  if (signal?.aborted) throw witnessInterrupted
  const proof = witness.prepareProof()
  try {
    const proved = await proof.proveLocally()
    if (!named) return proved
    try {
      // Proof preparation consumed the witness. A late abort cannot restore its state.
      if (signal?.aborted) throw new SdkError("cancelled")
      const bytes = proved.privateCallResult()
      let result
      try { result = decodeWitnessReply(bytes) } finally { bytes.fill(0) }
      if (!result || typeof result !== "object" || Array.isArray(result) ||
          Object.keys(result).length !== expectedReturns.size ||
          ![...expectedReturns].every(name => Object.hasOwn(result, name)))
        throw new SdkError("invalid_reply")
      return {proved, result}
    } catch (error) {
      proved.free()
      throw error
    }
  } finally { proof.free() }
}

// The caller owns the retained witness and can return its state on refusal.
export function proveRetainedTransaction(witness, config, call, signal) {
  return proveWitness(witness, config, call, true, signal)
}

// Explicit opt-in for retained calls with named source returns.
export function proveRetainedNamedTransaction(witness, config, call, signal) {
  return proveWitness(witness, config, call, true, signal, true)
}

// Prepare a fresh proof and deployment for the legacy preflight controls.
export async function proveTransaction(Witness, config, call) {
  const {binding, manifest, payloads, srs, trustedManifestSha256, proofParametersSha256,
    k, ttl, state, hostContext} = config
  const descriptor = encode({abiVersion: protocolVersions.abiVersion, profile: binding.profile, trustedManifestSha256,
    proofParametersSha256, k, ttl})
  const initial = encode({state})
  const begin = encode({abiVersion: protocolVersions.abiVersion, hostContext, inputs: {...call.public, ...call.private}})
  let witness
  try {
    witness = new Witness(descriptor, manifest, payloads, srs, initial, begin)
    return await proveWitness(witness, config, call, false)
  } finally {
    witness?.free()
    initial.fill(0)
    begin.fill(0)
  }
}
