import { protocolVersions, SdkError } from "./index.js"
import type { ApprovalRequest, Cancellation, ErrorCode, HostProviders, Options, Phase, Receipt } from "./index.js"

// Internal to trusted adapters. Only a Rust client supplies status and receipt data.
// A provider response must pass through the native driver before reaching this layer.
type RecoveryCommand = "restore" | "observe" | "commit"
type PreparedMaintenanceCommand = "restore" | "submit"
type Command = "prepare" | "submit" | "cancel" | RecoveryCommand
type FreshEvent = "Deploy" | "Call"
type Event = FreshEvent | "Maintain"

interface NativeReceipt {
  transactionId: string
  contractAddress: string
  event: Event
  height: string
  blockHash: string
  finalizedHeight: string
  finalizedHash: string
  contractStateSha256: string
  outcome?: string
}
interface Status {
  abiVersion: number
  profile: string
  status: string
  phase: string
  attemptId: string
  transactionId: string
  contractAddress: string
  event: Event
  busy?: boolean
  error?: string
  guaranteedPartApplied?: boolean
  durableAcknowledged: boolean
  privateCommitted?: boolean
  privateAcknowledged?: boolean
  receipt?: NativeReceipt
}

interface RecoveryDriver {
  readonly profile: string
  readonly attemptId: string
  readonly contractAddress: string
  step(command: RecoveryCommand, signal?: Cancellation): Promise<Status>
  wait(): Promise<void>
}

export interface Driver extends RecoveryDriver {
  readonly event: FreshEvent
  step(command: Command, signal?: Cancellation): Promise<Status>
  checkpoint(transactionId: string): Promise<void>
}

export interface MaintenanceRecoveryDriver extends RecoveryDriver {
  readonly event: "Maintain"
}

/** A fresh maintenance attempt whose update already carries the owner's signature. */
export interface AuthorizedMaintenanceDriver extends RecoveryDriver {
  readonly event: "Maintain"
  readonly authorized: true
  step(command: Command, signal?: Cancellation): Promise<Status>
  checkpoint(transactionId: string): Promise<void>
}

type SubmittingDriver = Driver | AuthorizedMaintenanceDriver
const submits = (driver: SubmittingDriver | MaintenanceRecoveryDriver): driver is SubmittingDriver =>
  driver.event === "Deploy" || driver.event === "Call" ||
  (driver.event === "Maintain" && "authorized" in driver && driver.authorized === true)

/** The action a driver prepares. Rust's pending request must name the same one.
 * Recovery never asks for approval. */
export interface ApprovalSubject {
  readonly profile: string
  readonly attemptId: string
  readonly contractAddress: string
  readonly event: Event
  readonly entrypoint?: string | null
  readonly networkId?: string
  readonly intentSha256: string
  readonly maxDust?: string
}

export type MaintenanceAction =
  | {readonly kind: "replaceVerifier", readonly operation: string}
  | {readonly kind: "lock"}

export interface VerifierChange {
  readonly operation: string
  readonly priorVerifierSha256: string
  readonly nextVerifierSha256: string
}

/** What the owner decides on. The signature covers only signingBytes: the contract
 * address, the updates and the counter. The state digests, verifier changes and TTL
 * describe the state held now and are shown for information. An ordinary call can
 * change contract data without moving the counter, and the signature still applies.
 * The TTL is not an expiry. Anyone holding the signature can reuse it with a new TTL
 * until the counter moves. */
export interface MaintenanceProposal {
  readonly profile: string
  readonly contractAddress: string
  readonly action: MaintenanceAction
  readonly counter: number
  readonly ttl: bigint
  readonly authorityKeyHex: string
  readonly currentStateSha256: string
  readonly expectedStateSha256: string
  readonly verifierChanges: readonly VerifierChange[]
  readonly locksContract: boolean
  readonly signingBytes: Uint8Array
  readonly signingBytesSha256: string
}

export interface PreparedMaintenanceDriver {
  readonly profile: string
  readonly attemptId: string
  readonly contractAddress: string
  readonly event: "Maintain"
  step(command: PreparedMaintenanceCommand): Promise<Status>
}

export interface SubmittedMaintenance {
  readonly attemptId: string
  readonly transactionId: string
  readonly contractAddress: string
}

/** Rust's step errors that need their own response, by the only command that reports each one. */
const stepErrors: {readonly [command: string]: Readonly<Record<string, ErrorCode>>} = {
  prepare: {
    noctium_client_StaleState: "stale_state",
    noctium_client_OutsideTimeToDismiss: "outside_time_to_dismiss",
    noctium_client_ChainParametersChanged: "chain_parameters_changed"
  },
  restore: {noctium_client_NoRecord: "no_record"},
  observe: {
    noctium_client_IncludedElsewhere: "included_elsewhere",
    noctium_client_StateSuperseded: "state_superseded",
    noctium_client_FailedInPart: "failed_in_part",
    noctium_client_ReportedExpired: "reported_expired"
  }
}
function stepError(command: string, {status, busy, error}: Status): ErrorCode | undefined {
  const codes = stepErrors[command]
  if (status !== "step_error" || busy !== false || !codes || !error || !Object.hasOwn(codes, error)) return undefined
  return codes[error]
}
/** A step that ended before Rust held an attempt. It can only name the driver's own contract. */
const unbound = (status: Status, {profile, contractAddress}: {profile: string, contractAddress: string}) =>
  status.abiVersion === protocolVersions.abiVersion && status.profile === profile &&
  status.attemptId === undefined && status.transactionId === undefined &&
  (status.contractAddress === undefined || status.contractAddress === contractAddress)

const digest = (value: string) => typeof value === "string" && /^[a-f0-9]{64}$/.test(value)
const invalid = (): never => { throw new SdkError("invalid_reply") }

// Only the adapter driving the active Prepare command requests cancellation.
export const preparationInterrupted = new SdkError("cancelled")

// Callers check cancellation before dispatch. Listen before invoking the
// callback, which may abort synchronously. The race also handles late rejection.
export async function interruptible<T>(signal: Cancellation | undefined, invoke: () => Promise<T>): Promise<T> {
  if (!signal) return invoke()
  if (signal.aborted) throw new SdkError("cancelled")
  let abort!: () => void
  const cancelled = new Promise<never>((_, reject) => {
    abort = () => reject(new SdkError("cancelled"))
  })
  signal.addEventListener("abort", abort, {once: true})
  try {
    return await Promise.race([cancelled, invoke()])
  } finally {
    signal.removeEventListener("abort", abort)
  }
}

const text = (value: unknown): value is string => typeof value === "string" && value.length > 0
const dustLimit = (value: unknown): value is string => typeof value === "string" &&
  /^(?:0|[1-9][0-9]{0,38})$/.test(value) && BigInt(value) < 1n << 128n

type ApprovalAction = Omit<ApprovalRequest, "requestId" | "operation" | "capability">

/** Copy the driver's expected action with one read per field. Refuse an incomplete one. */
function approvalAction(expected: ApprovalSubject, intentSha256: string): ApprovalAction | undefined {
  const {profile, attemptId, contractAddress, event, entrypoint, networkId, maxDust} = expected
  if (!text(profile) || !digest(attemptId) || !digest(contractAddress) || !text(networkId) || !dustLimit(maxDust))
    return undefined
  const action = {intentSha256, profile, attemptId, contractAddress, networkId, maxDust}
  if (event === "Call" && text(entrypoint)) return Object.freeze({...action, event, entrypoint})
  if ((event === "Deploy" || event === "Maintain") && entrypoint === null)
    return Object.freeze({...action, event, entrypoint})
  return undefined
}
const actionFields = ["profile", "attemptId", "contractAddress", "event", "entrypoint", "networkId", "maxDust"] as const

/** Check Rust's pending action before exposing a decision to the wallet. The owner receives
 * the checked values, never the request object. Each field is read once.
 * The transaction ID does not exist until signing and sealing finish. */
export function approvals(expected: ApprovalSubject, approve: HostProviders["approve"]) {
  const intentSha256 = expected.intentSha256
  const action = approvalAction(expected, intentSha256)
  const seen = new Set<string>()
  return async (request: ApprovalRequest, signal?: Cancellation) => {
    const supplied = request.intentSha256
    if (intentSha256 == null || supplied == null) throw new SdkError("missing_intent_sha256")
    if (!digest(intentSha256) || supplied !== intentSha256) throw new SdkError("intent_sha256_mismatch")
    const {requestId, capability, operation} = request
    if (!action || !actionFields.every(field => request[field] === action[field]) ||
        typeof requestId !== "string" || !/^[1-9][0-9]{0,19}$/.test(requestId) ||
        BigInt(requestId) >= 1n << 64n || seen.has(requestId) ||
        typeof capability !== "string" || !capability ||
        (operation !== "funding.native.v1" && operation !== "approval.sign.v1")) return invalid()
    if (signal?.aborted) throw new SdkError("cancelled")
    seen.add(requestId)
    // A late decision has no authority and the request ID stays consumed.
    return interruptible(signal, async () => {
      try {
        return await approve(Object.freeze({...action, requestId, operation, capability})) === true
      } catch { return false }
    })
  }
}

const height = (value: string) => typeof value === "string" && /^[1-9][0-9]{0,19}$/.test(value) &&
  BigInt(value) < 1n << 64n

// Rust authenticates the inclusion and its relation to the observed finalized head.
// Keep both through commit. Only the finalized inclusion is stable across recovery.
function receipt(status: Status) {
  const data = status.receipt
  if (!data || data.outcome !== undefined || data.event !== status.event ||
      data.contractAddress !== status.contractAddress || data.transactionId !== status.transactionId ||
      !digest(data.blockHash) || !digest(data.finalizedHash) || !digest(data.contractStateSha256) ||
      !height(data.height) || !height(data.finalizedHeight) || BigInt(data.height) > BigInt(data.finalizedHeight) ||
      (data.height === data.finalizedHeight) !== (data.blockHash === data.finalizedHash)) return invalid()
  const inclusion: Receipt = Object.freeze({
    attemptId: status.attemptId, contractAddress: data.contractAddress, transactionId: data.transactionId,
    finalizedHeight: BigInt(data.height), finalizedHash: data.blockHash,
    contractStateSha256: data.contractStateSha256
  })
  return {inclusion, headHeight: data.finalizedHeight, headHash: data.finalizedHash}
}

const proposalFields = ["abiVersion", "authorityKeyHex", "contractAddress", "counter", "currentStateSha256",
  "expectedStateSha256", "locksContract", "profile", "signingBytesHex", "signingBytesSha256", "ttl", "verifierChanges"]
const changeFields = ["nextVerifierSha256", "operation", "priorVerifierSha256"]
const hasFields = (value: object, fields: readonly string[]) =>
  Object.keys(value).sort().join() === fields.join()
const evenHex = (value: unknown): value is string =>
  typeof value === "string" && value.length > 0 && /^(?:[0-9a-f]{2})+$/.test(value)

const object = (value: unknown): value is object => typeof value === "object" && value !== null

/** Copy the action with one read per field, so a later read cannot show another change. */
function maintenanceAction(value: unknown): MaintenanceAction {
  if (!object(value) || Array.isArray(value)) return invalid()
  const action: Record<PropertyKey, unknown> = {...value}
  const {kind, operation} = action
  const fields = Reflect.ownKeys(action).length
  if (kind === "lock" && fields === 1) return Object.freeze({kind})
  if (kind === "replaceVerifier" && fields === 2 && typeof operation === "string" && operation)
    return Object.freeze({kind, operation})
  return invalid()
}

function verifierChange(value: unknown, operation: string): VerifierChange {
  if (!object(value)) return invalid()
  const change = {...value} as VerifierChange
  if (!hasFields(change, changeFields) || change.operation !== operation ||
      !digest(change.priorVerifierSha256) || !digest(change.nextVerifierSha256) ||
      change.priorVerifierSha256 === change.nextVerifierSha256) invalid()
  return Object.freeze(change)
}

/** Show the owner only a proposal that matches the requested action, contract and TTL. */
export function maintenanceProposal(reply: unknown, expected: {profile: string, contractAddress: string,
  action: MaintenanceAction, ttl: bigint}): MaintenanceProposal {
  const {profile, contractAddress, ttl} = expected
  const action = maintenanceAction(expected.action)
  const locksContract = action.kind === "lock"
  const data: any = object(reply) ? {...reply} : invalid()
  if (!hasFields(data, proposalFields) || typeof ttl !== "bigint" ||
      data.abiVersion !== protocolVersions.abiVersion || !profile || data.profile !== profile ||
      !digest(contractAddress) || data.contractAddress !== contractAddress || data.ttl !== ttl.toString() ||
      !Number.isInteger(data.counter) || data.counter < 0 || data.counter >= 0xffff_ffff ||
      !evenHex(data.authorityKeyHex) || !evenHex(data.signingBytesHex) || !digest(data.signingBytesSha256) ||
      !digest(data.currentStateSha256) || !digest(data.expectedStateSha256) ||
      data.currentStateSha256 === data.expectedStateSha256 || data.locksContract !== locksContract ||
      !Array.isArray(data.verifierChanges)) invalid()
  const changes: unknown[] = [...data.verifierChanges]
  if (changes.length !== (locksContract ? 0 : 1)) invalid()
  const verifierChanges = action.kind === "lock" ? [] :
    changes.map(change => verifierChange(change, action.operation))
  const signingBytes = Uint8Array.from(data.signingBytesHex.match(/../g), (byte: string) => parseInt(byte, 16))
  return Object.freeze({
    profile, contractAddress, action, counter: data.counter, ttl,
    authorityKeyHex: data.authorityKeyHex, currentStateSha256: data.currentStateSha256,
    expectedStateSha256: data.expectedStateSha256, verifierChanges: Object.freeze(verifierChanges),
    locksContract, signingBytes, signingBytesSha256: data.signingBytesSha256
  })
}

interface Recovery {
  recover(transactionId: string, options?: Options): Promise<Receipt>
}

/** Only submit may select the fresh-attempt path, including for untyped callers. */
export function transactions(driver: SubmittingDriver): Recovery & {submit(options?: Options): Promise<Receipt>}
export function transactions(driver: MaintenanceRecoveryDriver): Recovery
export function transactions(driver: SubmittingDriver | MaintenanceRecoveryDriver) {
  let busy = false
  let uncertain = false
  async function run(start: () => Promise<Receipt>) {
    if (busy) throw new SdkError("transaction_busy")
    busy = true
    try {
      return await start()
    } catch (error) {
      if (error instanceof SdkError && error.code === "uncertain") uncertain = true
      throw error
    } finally {
      busy = false
    }
  }
  function recover(transactionId: string, options?: Options) {
    return run(() => {
      if (!digest(transactionId)) invalid()
      return transact(driver, transactionId, options)
    })
  }
  if (!submits(driver)) return {recover}
  const submit = (options?: Options) => run(() => {
    if (uncertain) throw new SdkError("uncertain", driver.attemptId)
    return transact(driver, undefined, options)
  })
  return {submit, recover}
}

/** Broadcast a signed maintenance attempt through the host-authorized native driver.
 * Finality requires a separate, observe-only recovery using this checkpoint. */
export async function submitPreparedMaintenance(driver: PreparedMaintenanceDriver,
  transactionId: string): Promise<SubmittedMaintenance> {
  const {profile, attemptId, contractAddress, event} = driver
  if (typeof profile !== "string" || !profile || !digest(attemptId) || !digest(contractAddress) ||
      event !== "Maintain" || !digest(transactionId)) invalid()

  const uncertain = () => new SdkError("uncertain", attemptId)
  async function checkedPhase(command: PreparedMaintenanceCommand) {
    let refused: ErrorCode | undefined
    try {
      const status = await driver.step(command)
      if (unbound(status, {profile, contractAddress})) refused = stepError(command, status)
      if (status.abiVersion === protocolVersions.abiVersion && status.profile === profile &&
          status.attemptId === attemptId && status.contractAddress === contractAddress &&
          status.event === event && status.transactionId === transactionId &&
          status.status === "step_done" && status.busy === false &&
          status.durableAcknowledged === true && status.receipt === undefined) return status.phase
    } catch {
      // Only a correlated durable native status establishes the outcome.
    }
    if (refused) throw new SdkError(refused, attemptId)
    throw uncertain()
  }

  if (await checkedPhase("restore") !== "Prepared") throw uncertain()
  const phase = await checkedPhase("submit")
  if (phase === "Rejected") throw new SdkError("rejected", attemptId)
  if (phase !== "Submitted") throw uncertain()
  return Object.freeze({attemptId, transactionId, contractAddress})
}

/** Reload observes the original transaction. Only a fresh attempt issues submit. */
export function transact(driver: SubmittingDriver, recoveredId?: string, options?: Options): Promise<Receipt>
export function transact(driver: SubmittingDriver | MaintenanceRecoveryDriver, recoveredId: string,
  options?: Options): Promise<Receipt>
export async function transact(driver: SubmittingDriver | MaintenanceRecoveryDriver, recoveredId?: string,
  options: Options = {}): Promise<Receipt> {
  const {attemptId, profile, event, contractAddress} = driver
  const freshDriver = recoveredId === undefined && submits(driver) ? driver : undefined
  if (!digest(attemptId) || !contractAddress || !profile ||
      (event !== "Deploy" && event !== "Call" && event !== "Maintain") ||
      (recoveredId === undefined ? !freshDriver : !digest(recoveredId))) invalid()
  let transactionId = recoveredId
  let exposed = recoveredId !== undefined
  // Only a correlated native status establishes a terminal chain or CAS decision.
  // A callback exception has no authority, even when it uses the public error type.
  let terminal: SdkError | undefined
  const uncertain = () => new SdkError("uncertain", attemptId)
  function checkCancellation() {
    if (options.signal?.aborted) throw exposed ? uncertain() : new SdkError("cancelled")
  }
  async function progress(phase: Phase) {
    checkCancellation()
    return interruptible(options.signal, async () => {
      try {
        await options.onProgress?.({kind: "transaction", phase, attemptId})
      } catch {
        throw new SdkError("provider_failed")
      }
    })
  }
  function correlated(status: Status) {
    if (status.abiVersion !== protocolVersions.abiVersion || status.profile !== profile ||
        status.attemptId !== attemptId || status.event !== event || status.contractAddress !== contractAddress ||
        !digest(status.transactionId) || (transactionId !== undefined && status.transactionId !== transactionId))
      invalid()
    return status
  }
  async function cancelPrepared(preparedDriver: SubmittingDriver) {
    try {
      let status = await preparedDriver.step("cancel")
      if (status.status === "cancelled") {
        // Rust clears the staged runtime before an attempt is bound. There is no journal to persist.
        if (transactionId !== undefined || status.abiVersion !== protocolVersions.abiVersion ||
            status.profile !== profile || status.contractAddress !== contractAddress ||
            status.phase !== "Cancelled" || status.busy !== false || status.transactionId !== undefined ||
            status.attemptId !== undefined || status.durableAcknowledged !== undefined) invalid()
        return
      }
      correlated(status)
      transactionId = status.transactionId
      // Rust permits another persist when cancellation stopped before the journal acknowledgement.
      if (status.status === "step_error" && status.phase === "Cancelled" && status.durableAcknowledged === false)
        status = correlated(await preparedDriver.step("cancel"))
      if (status.status !== "step_done" || status.phase !== "Cancelled" || status.durableAcknowledged !== true)
        invalid()
    } catch {
      throw new SdkError("provider_failed")
    }
  }
  function submittedStep(reply: Status) {
    const status = completeStep("submit", reply)
    if (status.phase !== "Submitted" || status.durableAcknowledged !== true) throw uncertain()
  }
  // Each of these errors needs its own response. Reporting one as uncertain would hide it from the application.
  function refuse(command: Command, status: Status) {
    const code = stepError(command, status)
    if (!code) return
    if (command === "observe") correlated(status)
    else if (!unbound(status, {profile, contractAddress})) invalid()
    const partial = code === "failed_in_part"
    if (partial && typeof status.guaranteedPartApplied !== "boolean") invalid()
    terminal = new SdkError(code, command === "prepare" ? undefined : attemptId,
      partial ? status.guaranteedPartApplied : undefined)
    throw terminal
  }
  function completeStep(command: Command, reply: Status) {
    refuse(command, reply)
    const status = correlated(reply)
    if (status.status !== "step_done") invalid()
    transactionId = status.transactionId
    if (["Conflicted", "Rejected", "PartiallyAccepted"].includes(status.phase)) {
      if (status.durableAcknowledged !== true) invalid()
      // Rust records PartiallyAccepted only with a receipt whose state is the predicted state at the checkpoint.
      terminal = status.phase === "PartiallyAccepted" ? new SdkError("failed_in_part", attemptId, true)
        : new SdkError(status.phase === "Conflicted" ? "conflicted" : "rejected", attemptId)
      throw terminal
    }
    return status
  }
  try {
    checkCancellation()
    let status: Status
    if (freshDriver) {
      let prepared: Status
      try {
        prepared = await freshDriver.step("prepare", options.signal)
      } catch (error) {
        if (error !== preparationInterrupted) throw error
        await cancelPrepared(freshDriver)
        throw new SdkError("cancelled")
      }
      status = completeStep("prepare", prepared)
      if (status.phase !== "Prepared") invalid()
      try {
        await progress("Prepared")
        await interruptible(options.signal, async () => {
          try { await freshDriver.checkpoint(status.transactionId) }
          catch { throw new SdkError("provider_failed") }
        })
        checkCancellation()
      } catch (error) {
        await cancelPrepared(freshDriver)
        throw error
      }
      exposed = true
      submittedStep(await freshDriver.step("submit", options.signal))
      await progress("Submitted")
    } else {
      status = completeStep("restore", await driver.step("restore", options.signal))
      if (!["Submitted", "Uncertain", "AwaitingCas", "Committed"].includes(status.phase) ||
          status.durableAcknowledged !== true) throw uncertain()
    }
    for (let count = 0; count < 240; count++) {
      checkCancellation()
      status = completeStep("observe", await driver.step("observe", options.signal))
      if (status.receipt) {
        if (!["AwaitingCas", "Committed"].includes(status.phase) || status.durableAcknowledged !== true) invalid()
        const finalized = receipt(status)
        await progress("Accepted")
        checkCancellation()
        const committed = completeStep("commit", await driver.step("commit", options.signal))
        if (committed.phase !== "Committed" || committed.privateCommitted !== true ||
            committed.privateAcknowledged !== true || committed.durableAcknowledged !== true) throw uncertain()
        const result = receipt(committed)
        if (result.headHash !== finalized.headHash || result.headHeight !== finalized.headHeight ||
            result.inclusion.finalizedHash !== finalized.inclusion.finalizedHash ||
            result.inclusion.finalizedHeight !== finalized.inclusion.finalizedHeight ||
            result.inclusion.contractStateSha256 !== finalized.inclusion.contractStateSha256) invalid()
        await progress("Committed")
        // A late abort leaves the durable result available to recovery. Never cancel or resubmit it.
        checkCancellation()
        return result.inclusion
      }
      if (!["Submitted", "Uncertain"].includes(status.phase)) invalid()
      checkCancellation()
      await interruptible(options.signal, () => driver.wait())
    }
    throw uncertain()
  } catch (error) {
    if (terminal && error === terminal) throw terminal
    if (exposed) throw uncertain()
    let code: unknown
    try {
      if (error instanceof SdkError) code = error.code
    } catch { /* Only fixed public codes cross the provider boundary. */ }
    if (code === "missing_intent_sha256" || code === "intent_sha256_mismatch" ||
        code === "signing_refused" || code === "cancelled" || code === "invalid_reply")
      throw new SdkError(code)
    throw new SdkError("provider_failed")
  }
}
