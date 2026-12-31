import { randomBytes } from "node:crypto"
import { setTimeout as delay } from "node:timers/promises"
import { isDeepStrictEqual, types } from "node:util"
import { isMainThread } from "node:worker_threads"
import { approvals, interruptible, maintenanceProposal, preparationInterrupted, submitPreparedMaintenance, transactions } from "../typescript/dist/transaction.js"
import { protocolVersions, SdkError } from "../typescript/dist/index.js"

// The C ABI's status for a call that is not allowed in the client's current state.
const INVALID_STATE = 3

function requireWitnessReply(valid) {
  if (!valid) throw new SdkError("invalid_reply")
}

function readWitnessReply(action) {
  try { return JSON.parse(action().toString("utf8")) }
  catch { throw new SdkError("invalid_reply") }
}

// The native contract witness ABI exposes correlation before private arguments.
export function checkedWitnessRequest(context, status, witness, previousId = 0n) {
  const request = status?.request
  requireWitnessReply(status?.abiVersion === protocolVersions.abiVersion && status.status === "need_host" && request &&
    isDeepStrictEqual(Object.keys(status).sort(), ["abiVersion", "request", "status"]) &&
    isDeepStrictEqual(Object.keys(request).sort(), ["attemptId", "capability", "operation", "requestId", "schema"]) &&
    typeof context.attemptId === "string" && /^[0-9a-f]{64}$/.test(context.attemptId) &&
    typeof context.namespace === "string" && /^[A-Za-z0-9_.:-]{1,128}$/.test(context.namespace) &&
    request.attemptId === context.attemptId && typeof request.requestId === "string" &&
    /^[1-9][0-9]{0,19}$/.test(request.requestId) && BigInt(request.requestId) < 1n << 64n &&
    BigInt(request.requestId) > previousId)
  const providers = context.providers.filter(row =>
    row.operation === request.operation && row.capability === request.capability)
  const operations = context.operations.filter(row => row.operation === request.operation)
  const read = request.operation === "private_state.read.v1"
  const byName = new Map(providers.map(row => [row.input, row]))
  requireWitnessReply(operations.length === 1 && byName.size === providers.length &&
    (read ? providers.length > 0 : providers.length === 1))
  const {resultSchema, argumentSchema} = operations[0]
  requireWitnessReply(typeof request.schema === "string" && request.schema.length > 0 &&
    request.schema !== "SourceCellType" &&
    (request.schema === resultSchema || (read && resultSchema === "SourceCellType")))
  let bytes
  try {
    const hidden = readWitnessReply(() => {
      bytes = witness.privateRequest()
      return bytes
    })
    const args = hidden?.arguments
    const provider = byName.get(hidden?.name)
    requireWitnessReply(hidden?.protocolVersion === protocolVersions.witnessProtocolVersion &&
      hidden.attemptId === request.attemptId && hidden.namespace === context.namespace && provider &&
      hidden.requestId === request.requestId && hidden.operation === request.operation &&
      hidden.capability === request.capability && args && typeof args === "object" && !Array.isArray(args) &&
      isDeepStrictEqual(Object.keys(args).sort(), Object.keys(argumentSchema).sort()) &&
      (!read || typeof provider.arguments.key === "string") &&
      Object.entries(provider.arguments).every(([name, value]) => args[name] === value))
    return {name: hidden.name, arguments: args}
  } finally { bytes?.fill(0) }
}

function resumeWitness(witness, reply, signal) {
  let wire
  try {
    wire = Buffer.from(JSON.stringify(reply))
  } catch {
    throw new SdkError(signal?.aborted ? "cancelled" : "invalid_reply")
  }
  try {
    // A value's serializer can synchronously abort before the native handoff.
    if (signal?.aborted) throw new SdkError("cancelled")
    const accepted = readWitnessReply(() => witness.resume(wire))
    requireWitnessReply(isDeepStrictEqual(accepted, {abiVersion: protocolVersions.abiVersion, status: "accepted"}))
  } finally { wire.fill(0) }
}

function witnessResponseError(error) {
  let sanitized = new SdkError("provider_failed")
  // The generated dispatcher can reject routing or codecs outside the callback.
  // Check the fixed SDK shape even when the application bundles its own class.
  try {
    if (types.isProxy(error) || !(error instanceof Error)) return sanitized
    const prototype = Object.getPrototypeOf(error)
    if (types.isProxy(prototype) || Object.getPrototypeOf(prototype) !== Error.prototype ||
        !isDeepStrictEqual(Reflect.ownKeys(prototype), ["constructor"])) return sanitized

    const ownValue = key => Object.getOwnPropertyDescriptor(error, key)?.value
    const code = ownValue("code")
    const attemptId = Object.getOwnPropertyDescriptor(error, "attemptId")
    if (!["invalid_reply", "invalid_value", "provider_failed"].includes(code) ||
        ownValue("name") !== "SdkError" || ownValue("message") !== code ||
        !attemptId || !("value" in attemptId) || attemptId.value !== undefined)
      return sanitized
    if (code !== sanitized.code) sanitized = new SdkError(code)

    const keys = Reflect.ownKeys(error)
    if (keys.length !== Reflect.ownKeys(sanitized).length || !keys.every(key => Object.hasOwn(sanitized, key)))
      return sanitized

    Object.defineProperty(error, "stack", {value: `SdkError: ${code}`, configurable: true, writable: true})
    return error
  } catch { return sanitized }
}

// Drive one authenticated native witness. Its owner handles cancellation,
// state handback, and any subsequent call-client startup.
export async function driveNativeWitness(witness, context, input, signal) {
  let previousId = 0n
  for (;;) {
    if (signal?.aborted) throw new SdkError("cancelled")
    const status = readWitnessReply(() => witness.advance())
    if (status?.status === "completed") {
      requireWitnessReply(isDeepStrictEqual(status, {abiVersion: protocolVersions.abiVersion, status: "completed"}))
      return
    }
    const hidden = checkedWitnessRequest(context, status, witness, previousId)
    const {attemptId, requestId, operation, capability, schema} = status.request
    previousId = BigInt(requestId)
    const identity = {attemptId, requestId, operation, capability}
    const reply = {...identity, schema, protocolVersion: protocolVersions.witnessProtocolVersion}
    let value
    try {
      // Only the callback is interruptible. This driver retains ownership of the native handle.
      value = await interruptible(signal, async () => input.respond(hidden.name, hidden.arguments, identity))
    } catch (error) {
      if (signal?.aborted) throw new SdkError("cancelled")
      const rejected = witnessResponseError(error)
      if (rejected.code !== "provider_failed") throw rejected
      resumeWitness(witness, {...reply, outcome: "error", error: {code: "provider_failed"}}, signal)
      const failed = readWitnessReply(() => witness.advance())
      requireWitnessReply(isDeepStrictEqual(failed, {abiVersion: protocolVersions.abiVersion, status: "failed"}))
      throw rejected
    }
    if (signal?.aborted) throw new SdkError("cancelled")
    resumeWitness(witness, {...reply, outcome: "value", value}, signal)
  }
}

// Worker-only. The injected Rust Localnet owns network policy, signing keys and journal CAS.
// Neither approval callbacks nor the checkpoint store return checked client replies.
function nativeDriver({client, localnet, profile, attemptId, contractAddress, event, entrypoint = null,
  networkId, maxDust, intentSha256, approve, checkpoint}) {
  if (isMainThread) throw new SdkError("unavailable_capability")
  const decide = approvals({profile, attemptId, contractAddress, event, entrypoint, networkId, maxDust, intentSha256}, approve)
  async function step(command, signal) {
    let pending = command === "restore" ? client.advance() : client.command(command)
    for (let i = 0; i < 2048; i++) {
      if (signal?.aborted) throw preparationInterrupted
      const request = JSON.parse(pending.toString("utf8"))
      if (request.status !== "need_host") return request
      if (request.profile !== profile || request.abiVersion !== protocolVersions.abiVersion) throw new SdkError("invalid_reply")
      const {operation} = request
      const sign = operation === "approval.sign.v1"
      const fund = operation === "funding.native.v1"
      if (sign || fund) {
        try {
          const approved = command === "prepare" && await decide(request, signal)
          if (!approved) throw new SdkError("signing_refused")
        } catch (error) {
          if (signal?.aborted) throw preparationInterrupted
          client.reportServiceFailure(pending)
          throw error
        }
        if (signal?.aborted) throw preparationInterrupted
      }
      if (operation === "chain.submit.v1" && command !== "submit") throw new SdkError("invalid_reply")
      const entropy = (sign || fund) ? randomBytes(32) : Buffer.alloc(0)
      try {
        pending = client.resolve(pending, localnet, {
          approveSigning: sign, entropy, intentSha256: sign || fund ? intentSha256 : undefined
        })
      } finally { entropy.fill(0) }
    }
    throw new SdkError("provider_failed")
  }
  const driver = {
    profile, attemptId, contractAddress, event, step, wait: () => delay(500),
    async checkpoint(transactionId) {
      const context = client.recoveryContext()
      try { await checkpoint({attemptId, transactionId, contractAddress, event, context}) }
      finally { context.fill(0) }
    }
  }
  return driver
}

export function nativeAttempt(options) {
  return transactions(nativeDriver(options))
}

const operationOf = pending => {
  const {status, operation} = JSON.parse(pending.toString("utf8"))
  return status === "need_host" ? operation : undefined
}

/** Release a Node client. Rust refuses to detach while a durable record is unconfirmed.
 * Fail any request that is still pending, reload the record from the journal, then detach.
 * Nothing is funded, signed or broadcast. If Rust still refuses, this throws and `client`
 * stays open, so the caller keeps the only handle to that attempt. */
export function closeNativeClient(client, localnet) {
  try { return client.close() }
  catch (error) { if (error?.status !== INVALID_STATE) throw error }
  settle(client, client.advance())
  try {
    let pending = client.command("reload")
    for (let i = 0; i < 16 && operationOf(pending) === "journal.load.v1"; i++)
      pending = client.resolve(pending, localnet)
    settle(client, pending)
    if (JSON.parse(pending.toString("utf8")).error === "noctium_client_NoRecord")
      client.command("discard")
  } catch { /* A failed reload leaves the refusal below in charge. */ }
  client.close()
}

function settle(client, pending) {
  for (let i = 0; i < 16 && operationOf(pending) !== undefined; i++) pending = client.reportServiceFailure(pending)
}

/** Propose a change, have the owner sign it outside this process, then open a fresh client.
 * `authorize` receives the frozen proposal and returns the canonical tagged signature,
 * or undefined to refuse. The caller keeps `state` unless Rust accepts the signature.
 *
 * The signature covers the contract address, updates and counter. It does not cover the
 * displayed state digests or TTL. The TTL is not an expiry: anyone holding the signature can
 * reuse it with a new TTL until the counter moves. Cancelling, aborting or denying funding
 * after signing does not revoke it. */
export async function authorizeNativeMaintenance({target, state, action, ttl, profile, contractAddress,
  authorize, clientDescriptor, setup}, signal) {
  if (isMainThread) throw new SdkError("unavailable_capability")
  if (signal?.aborted) throw new SdkError("cancelled")
  if (!Number.isSafeInteger(ttl) || ttl <= 0) throw new SdkError("invalid_value")
  const body = JSON.stringify({abiVersion: protocolVersions.abiVersion, ttl, action})
  const request = Buffer.from(body)
  // The owner sees the action Rust received. The caller's object may change between reads.
  const requested = JSON.parse(body)
  const proposal = maintenanceProposal(readWitnessReply(() => target.proposeMaintenance(state, request)),
    {profile, contractAddress, action: requested.action, ttl: BigInt(requested.ttl)})
  const signature = await interruptible(signal, async () => {
    try { return await authorize(proposal) } catch { throw new SdkError("signing_refused") }
  })
  if (signal?.aborted) throw new SdkError("cancelled")
  if (!(signature instanceof Uint8Array) || signature.length === 0) throw new SdkError("signing_refused")
  const entropy = randomBytes(32)
  try {
    return target.startMaintenance(state, request, Buffer.from(signature), clientDescriptor, setup, entropy)
  } catch { throw new SdkError("signing_refused") }
  finally { entropy.fill(0) }
}

/** Fund, approve, submit and commit a client opened by authorizeNativeMaintenance. */
export function nativeMaintenanceAttempt(options) {
  return transactions({...nativeDriver({...options, event: "Maintain"}), authorized: true})
}

// Only submit the signed transaction already journaled by the trusted host.
export function submitNativePreparedMaintenance(options, transactionId) {
  return submitPreparedMaintenance(nativeDriver(options), transactionId)
}
