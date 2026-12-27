import {
  negotiate, recoveryTransport, SdkError
} from "./index.js"
import type {
  Binding, Codec, EncodedCall, ErrorCode, HostInfo, Options, Receipt, RecordCodec, RecoverySource, Transport
} from "./index.js"

// Construct these resources only inside the trusted Node or browser worker.
// The native target has already authenticated the artifacts described by metadata.
type Metadata = Omit<HostInfo, "capabilities"> & {readonly contractAddress: string}
type Owned = { close(): void | Promise<void> }
type FreshAttempt = Owned & {
  readonly attemptId: string
  readonly transaction: {submit(options?: Options): Promise<Receipt>}
}
type Call = FreshAttempt & { readonly result: unknown }
type RestoreAttempt = Owned & {
  readonly identity: Omit<RecoverySource, "recover" | "readCell" | "readMap">
  readonly transaction: {recover(transactionId: string, options?: Options): Promise<Receipt>}
  readCell: RecoverySource["readCell"]
  readMap?: NonNullable<RecoverySource["readMap"]>
}
/** Opens calls of one authenticated deployed target. */
export type CallWorker = Owned & {
  readonly metadata: Metadata
  openCall(call: EncodedCall, options?: Options): Promise<Call>
}
/** Deploys one authenticated target and opens calls of it. */
export type TransactionWorker = CallWorker & {
  openDeployment(args: unknown, options?: Options): Promise<FreshAttempt>
}
/** Restores one attempt that a journal has recorded. */
export type RecoveryWorker = Owned & {
  readonly metadata: Metadata
  readonly attemptId: string
  openRecovery(attemptId: string, options?: Options): Promise<RestoreAttempt>
}
type StateGenerated = {readonly binding: Binding, readonly state: RecordCodec<unknown>}
type ResultGenerated = {readonly binding: Binding, readonly result: Codec<unknown>}
type Host<C extends "transact" | "recover" | "read"> = {
  readonly host: HostInfo
  readonly transport: Transport<C>
  close(): Promise<void>
}
const digest = (value: unknown): value is string => typeof value === "string" && /^[a-f0-9]{64}$/.test(value)

function bindTarget(expected: Binding, metadata: Metadata, capabilities: HostInfo["capabilities"]) {
  if (!expected || !metadata || !metadata.binding || !digest(metadata.contractAddress))
    throw new SdkError("invalid_value")
  const {sdkVersion, abiVersion, witnessProtocolVersion, contractAddress} = metadata
  const {profile, contract, entrypoint} = metadata.binding
  if (![profile, contract, entrypoint].every(value => typeof value === "string" && value.length > 0))
    throw new SdkError("invalid_value")
  const binding = Object.freeze({profile, contract, entrypoint})
  const host = Object.freeze({sdkVersion, abiVersion, witnessProtocolVersion, binding, capabilities})
  negotiate(host, expected, capabilities)
  return {host, contractAddress}
}

const publicCodes: ReadonlySet<ErrorCode> = new Set([
  "unavailable_capability", "invalid_value", "artifact_mismatch", "invalid_reply", "provider_failed",
  "cancelled", "proof_failed", "missing_intent_sha256", "intent_sha256_mismatch", "signing_refused",
  "rejected", "uncertain", "conflicted",
  "stale_state", "outside_time_to_dismiss", "chain_parameters_changed", "no_record", "included_elsewhere", "state_superseded",
  "failed_in_part", "reported_expired"
])
// These outcomes belong to one attempt that a journal or the chain has seen, or was asked for.
const identified: ReadonlySet<ErrorCode> = new Set([
  "uncertain", "rejected", "conflicted", "no_record", "included_elsewhere", "state_superseded", "failed_in_part",
  "reported_expired"
])
// The chain may hold effects of the attempt, now or later, that no private write reflects.
const unreconciled: ReadonlySet<ErrorCode> = new Set([
  "uncertain", "conflicted", "included_elsewhere", "state_superseded", "failed_in_part", "reported_expired"
])
function publicError(error: unknown, attemptId?: string, submitted = false) {
  try {
    // A private adapter may use a separately loaded copy of the SDK. Check
    // canonical own fields and rebuild the error in this client's module graph.
    if (error instanceof Error) {
      const {name, message, code, guaranteedPartApplied} = Object.getOwnPropertyDescriptors(error)
      const value = code?.value as ErrorCode
      if (name?.value === "SdkError" && message?.value === value && publicCodes.has(value)) {
        const id = identified.has(value) ? attemptId : undefined
        if (value !== "failed_in_part") return new SdkError(value, id)
        const applied: unknown = guaranteedPartApplied?.value
        if (typeof applied === "boolean") return new SdkError(value, id, applied)
      }
    }
  } catch { /* A malformed exception has no authority. */ }
  return submitted ? new SdkError("uncertain", attemptId) : new SdkError("provider_failed")
}

// Options may be class instances. Read each declared property once, including
// inherited accessors, without enumerating arbitrary caller-owned fields.
function snapshotOptions(options?: Options): Options | undefined {
  if (!options) return undefined
  const {signal, onProgress} = options
  return Object.freeze({
    ...(signal === undefined ? {} : {signal}),
    ...(onProgress === undefined ? {} : {onProgress: onProgress.bind(options)})
  })
}

function lifetime(dispose: Owned["close"]) {
  let active = false
  let closed = false
  let poisoned = false
  let closing: Promise<void> | undefined
  const unavailable = () => new SdkError("unavailable_capability")
  return {
    async use<T>(operation: () => Promise<T>): Promise<T> {
      if (active || closed || poisoned) throw unavailable()
      active = true
      try { return await operation() }
      finally { active = false }
    },
    inaccessible: () => closed || poisoned,
    poison() { poisoned = true },
    async close() {
      // Reentrant close from an awaited callback cannot wait for that callback.
      if (active) throw unavailable()
      closed = true
      // A refused release keeps its native handle. Allow another attempt to release it.
      closing ??= Promise.resolve().then(dispose).catch(error => {
        closing = undefined
        throw error
      })
      return closing
    }
  }
}

async function closeWorker(close: Owned["close"]) {
  try { await close() }
  catch (error) { throw publicError(error) }
}

function checkedReceipt(raw: Receipt, attemptId: string, contractAddress: string): Receipt {
  const fields = Object.getOwnPropertyDescriptors(raw)
  const {transactionId, finalizedHeight, finalizedHash, contractStateSha256} = fields
  const height: unknown = finalizedHeight?.value
  if (Reflect.ownKeys(fields).length !== 6 || fields.attemptId?.value !== attemptId ||
      fields.contractAddress?.value !== contractAddress || !digest(transactionId?.value) ||
      typeof height !== "bigint" || height <= 0n || height >= (1n << 64n) ||
      !digest(finalizedHash?.value) || !digest(contractStateSha256?.value))
    throw new SdkError("invalid_reply")
  return Object.freeze({attemptId, contractAddress, transactionId: transactionId.value,
    finalizedHeight: height, finalizedHash: finalizedHash.value, contractStateSha256: contractStateSha256.value})
}

// Copy the worker's complete wire tree without invoking caller supplied accessors.
// The codec sees only this owned snapshot, before any native submission starts.
function snapshotResult(raw: unknown): unknown {
  const visited = new WeakSet<object>()
  let count = 0
  function copy(value: unknown, depth: number): unknown {
    if (value === null || typeof value === "string" || typeof value === "boolean") return value
    if (typeof value === "number" && Number.isFinite(value)) return value
    if (!value || typeof value !== "object" || depth > 64 || ++count > 10000 || visited.has(value))
      throw new SdkError("invalid_reply")
    visited.add(value)
    const array = Array.isArray(value)
    if (!array && Object.getPrototypeOf(value) !== Object.prototype && Object.getPrototypeOf(value) !== null)
      throw new SdkError("invalid_reply")
    const descriptors = Object.getOwnPropertyDescriptors(value)
    const keys = Reflect.ownKeys(descriptors)
    if (array) {
      const length = descriptors.length?.value
      if (!Number.isSafeInteger(length) || length < 0 || keys.length !== length + 1)
        throw new SdkError("invalid_reply")
      return Array.from({length}, (_, index) => {
        const field = descriptors[String(index)]
        if (!field || !field.enumerable || !Object.hasOwn(field, "value")) throw new SdkError("invalid_reply")
        return copy(field.value, depth + 1)
      })
    }
    const result: Record<string, unknown> = Object.create(null)
    for (const key of keys) {
      const field = typeof key === "string" ? descriptors[key] : undefined
      if (typeof key !== "string" || !field || !field.enumerable || !Object.hasOwn(field, "value"))
        throw new SdkError("invalid_reply")
      result[key] = copy(field.value, depth + 1)
    }
    return result
  }
  try { return copy(raw, 0) }
  catch { throw new SdkError("invalid_reply") }
}

const transacting = Object.freeze(["transact"] as const)
const restored = Object.freeze(["recover", "read"] as const)

/**
 * Deploy and call through one worker, or submit one identified call to a deployed target.
 *
 * With `attemptId` the host refuses deployment and any attempt with another ID, and one
 * submission retires the host. The result codec comes from the same generated module.
 */
export function openTransactionHost(generated: ResultGenerated, worker: TransactionWorker): Host<"transact">
export function openTransactionHost(generated: ResultGenerated, worker: CallWorker,
  options: {readonly attemptId: string}): Host<"transact">
export function openTransactionHost(generated: ResultGenerated,
    worker: CallWorker & Partial<Pick<TransactionWorker, "openDeployment">>,
    options?: {readonly attemptId: string}): Host<"transact"> {
  const resultCodec = generated?.result
  const expectedAttemptId = options?.attemptId
  const openDeployment = options ? undefined : worker?.openDeployment
  if (typeof resultCodec?.decode !== "function" ||
      (options ? !digest(expectedAttemptId) : typeof openDeployment !== "function"))
    throw new SdkError("invalid_value")
  if (typeof worker?.openCall !== "function" || typeof worker.close !== "function")
    throw new SdkError("invalid_value")
  const {host, contractAddress} = bindTarget(generated.binding, worker.metadata, transacting)
  const openDeploy = openDeployment?.bind(worker)
  const openCall = worker.openCall.bind(worker)
  const closeOwner = worker.close.bind(worker)
  let retained: {attempt: Owned, error: SdkError} | undefined
  const life = lifetime(async () => {
    // Release a refused attempt before its worker, which may own the runtime below it.
    if (retained) {
      try { await retained.attempt.close() }
      catch { throw retained.error }
      retained = undefined
    }
    await closeWorker(closeOwner)
  })
  function submit<A extends FreshAttempt, R>(open: (scoped?: Options) => Promise<A>,
    project: (attempt: A) => R, options?: Options) {
    return life.use(async () => {
      let attempt: A | undefined
      let failure: SdkError | undefined
      let attemptId = expectedAttemptId
      let submitted = false
      try {
        const scoped = snapshotOptions(options)
        if (scoped?.signal?.aborted) throw new SdkError("cancelled")
        attempt = await open(scoped)
        const id: unknown = Object.getOwnPropertyDescriptor(attempt, "attemptId")?.value
        if (!digest(id) || (expectedAttemptId !== undefined && id !== expectedAttemptId))
          throw new SdkError("invalid_reply")
        attemptId = id
        const result = project(attempt)
        const transaction = attempt.transaction
        if (typeof transaction?.submit !== "function") throw new SdkError("invalid_reply")
        if (scoped?.signal?.aborted) throw new SdkError("cancelled")
        // A pinned worker owns one submission, including a durable rejection or conflict.
        if (expectedAttemptId !== undefined) life.poison()
        // An unclassified worker exception after dispatch might hide a committed receipt.
        submitted = true
        const receipt = await transaction.submit(scoped)
        try {
          return {receipt: checkedReceipt(receipt, attemptId, contractAddress), result}
        } catch {
          // Native submission already returned success. Preserve recovery identity.
          throw new SdkError("uncertain", attemptId)
        }
      } catch (error) {
        failure = publicError(error, attemptId, submitted)
        // The application must read the contract state before it submits anything else.
        if (unreconciled.has(failure.code)) life.poison()
        throw failure
      } finally {
        if (attempt) {
          try { await attempt.close() }
          catch {
            life.poison()
            const error = submitted ? new SdkError("uncertain", attemptId) : new SdkError("provider_failed")
            retained = {attempt, error}
            if (!failure) throw error
          }
        }
      }
    })
  }
  const transport: Transport<"transact"> = {
    resultCodec,
    async deploy(args, options) {
      // The generated transaction client negotiates deploy and submit together.
      if (!openDeploy) throw new SdkError("unavailable_capability")
      return (await submit(scoped => openDeploy(args, scoped), () => undefined, options)).receipt
    },
    submit: (call, options) => submit(scoped => openCall(call, scoped), attempt => {
      const descriptor = Object.getOwnPropertyDescriptor(attempt, "result")
      if (!descriptor || !Object.hasOwn(descriptor, "value")) throw new SdkError("invalid_reply")
      const wire = snapshotResult(descriptor.value)
      try { resultCodec.decode(wire) }
      catch { throw new SdkError("invalid_reply") }
      return wire
    }, options)
  }
  return Object.freeze({host, transport: Object.freeze(transport), close: life.close})
}

export function openRecoveryHost(generated: StateGenerated, worker: RecoveryWorker): Host<"recover" | "read"> {
  if (!generated?.state || !worker || typeof worker.openRecovery !== "function" ||
      typeof worker.close !== "function")
    throw new SdkError("invalid_value")
  const {host, contractAddress} = bindTarget(generated.binding, worker.metadata, restored)
  const expectedId = worker.attemptId
  if (!digest(expectedId)) throw new SdkError("invalid_value")
  const openRecovery = worker.openRecovery.bind(worker)
  let attempt: RestoreAttempt | undefined
  let reader: Transport<"recover" | "read"> | undefined
  let epoch = Symbol()
  let bound: {transactionId: string, planSha256: string} | undefined
  let finalized: Receipt | undefined
  function revokeRead() {
    reader = undefined
    return epoch = Symbol()
  }
  async function clear() {
    try { await attempt?.close() }
    catch {
      life.poison()
      throw new SdkError("provider_failed")
    }
    attempt = undefined
  }
  const closeOwner = worker.close.bind(worker)
  const life = lifetime(async () => {
    revokeRead()
    await clear()
    await closeWorker(closeOwner)
  })
  const transport: Transport<"recover" | "read"> = {
    recover(id, options) {
      // Revoke the lease immediately, even if native work is still active.
      // Busy callers retry once it releases the native handle.
      const current = revokeRead()
      return life.use(async () => {
        try {
          const scoped = snapshotOptions(options)
          await clear()
          if (id !== expectedId) throw new SdkError("invalid_value")
          if (scoped?.signal?.aborted) throw new SdkError("cancelled")
          const pending = attempt = await openRecovery(id, scoped)
          const identity = {...pending.identity}
          if (identity.attemptId !== id || identity.contractAddress !== contractAddress ||
              (bound && (identity.transactionId !== bound.transactionId || identity.planSha256 !== bound.planSha256)))
            throw new SdkError("invalid_reply")
          const source = recoveryTransport(generated.state, {
            ...identity, recover: pending.transaction.recover.bind(pending.transaction),
            readCell: pending.readCell.bind(pending),
            ...(pending.readMap && {readMap: pending.readMap.bind(pending)})
          })
          if (scoped?.signal?.aborted) throw new SdkError("cancelled")
          bound ??= {transactionId: identity.transactionId, planSha256: identity.planSha256}
          const receipt = await source.recover(id, scoped)
          if (current !== epoch) throw new SdkError("uncertain", id)
          if (finalized && (receipt.transactionId !== finalized.transactionId ||
              receipt.finalizedHeight !== finalized.finalizedHeight || receipt.finalizedHash !== finalized.finalizedHash ||
              receipt.contractStateSha256 !== finalized.contractStateSha256))
            throw new SdkError("invalid_reply")
          finalized ??= receipt
          reader = source
          return receipt
        } catch (error) {
          try { await clear() } catch { /* Preserve the original recovery outcome. */ }
          throw publicError(error, digest(id) ? id : undefined)
        }
      })
    },
    read(options) {
      return life.use(async () => {
        if (!reader) throw new SdkError("unavailable_capability")
        const current = epoch
        const signal = options?.signal
        // The generated decoder may run after this transport returns.
        return reader.read({signal: {
          get aborted() {
            const aborted = signal?.aborted === true
            if (life.inaccessible() || current !== epoch)
              throw new SdkError("unavailable_capability")
            return aborted
          },
          addEventListener(...args) { signal?.addEventListener(...args) },
          removeEventListener(...args) { signal?.removeEventListener(...args) }
        }})
      })
    }
  }
  return Object.freeze({host, transport: Object.freeze(transport), close: life.close})
}
