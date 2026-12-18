import { protocolVersions, SdkError } from "./index.js"
import type { ApprovalRequest, HostProviders, Options, Phase, Receipt } from "./index.js"

// Internal to trusted adapters. Only a Rust client supplies status and receipt data.
// A provider response must pass through the native driver before reaching this layer.
type Command = "prepare" | "submit" | "observe" | "commit" | "cancel" | "restore"
type Event = "Deploy" | "Call"

interface NativeReceipt {
  transactionId: string
  contractAddress: string
  event: Event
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
  durableAcknowledged: boolean
  privateCommitted?: boolean
  privateAcknowledged?: boolean
  receipt?: NativeReceipt
}

export interface Driver {
  readonly profile: string
  readonly attemptId: string
  readonly event: Event
  readonly contractAddress: string
  step(command: Command): Promise<Status>
  checkpoint(transactionId: string): Promise<void>
  wait(): Promise<void>
}

const digest = (value: string) => typeof value === "string" && /^[a-f0-9]{64}$/.test(value)
const invalid = (): never => { throw new SdkError("invalid_reply") }

/** A decision applies once, to this exact pending request. The host never constructs a signature. */
export function approvals(profile: string, attemptId: string, approve: HostProviders["approve"]) {
  const seen = new Set<string>()
  return async (request: Omit<ApprovalRequest, "attemptId">) => {
    const {requestId, capability, operation} = request
    if (request.profile !== profile || !digest(attemptId) ||
        !/^[1-9][0-9]{0,19}$/.test(requestId) || typeof requestId !== "string" ||
        BigInt(requestId) >= 1n << 64n || seen.has(requestId) ||
        typeof capability !== "string" || !capability ||
        (operation !== "funding.native.v1" && operation !== "approval.sign.v1")) invalid()
    seen.add(requestId)
    try {
      return await approve(Object.freeze({attemptId, requestId, operation, capability, profile})) === true
    } catch { return false }
  }
}

function receipt(status: Status): Receipt {
  const data = status.receipt
  if (!data || data.outcome !== undefined || data.event !== status.event ||
      data.contractAddress !== status.contractAddress || data.transactionId !== status.transactionId ||
      !digest(data.finalizedHash) || !digest(data.contractStateSha256) ||
      typeof data.finalizedHeight !== "string" || !/^(0|[1-9][0-9]{0,19})$/.test(data.finalizedHeight) ||
      BigInt(data.finalizedHeight) >= 1n << 64n) return invalid()
  return Object.freeze({
    attemptId: status.attemptId, contractAddress: data.contractAddress, transactionId: data.transactionId,
    finalizedHeight: BigInt(data.finalizedHeight), finalizedHash: data.finalizedHash,
    contractStateSha256: data.contractStateSha256
  })
}

/** Reload observes the original transaction. Only a fresh attempt issues submit. */
export async function transact(driver: Driver, recoveredId?: string, options: Options = {}): Promise<Receipt> {
  const {attemptId, profile, event, contractAddress} = driver
  if (!digest(attemptId) || !contractAddress || !profile ||
      (recoveredId !== undefined && !digest(recoveredId))) invalid()
  let transactionId = recoveredId
  let exposed = recoveredId !== undefined
  // Only a correlated native status establishes a terminal chain or CAS decision.
  // A callback exception has no authority, even when it uses the public error type.
  let terminal: SdkError | undefined
  const uncertain = () => new SdkError("uncertain", attemptId)
  async function progress(phase: Phase) {
    try {
      await options.onProgress?.({kind: "transaction", phase, attemptId})
    } catch {
      throw new SdkError("provider_failed")
    }
  }
  async function step(command: Command) {
    const status = await driver.step(command)
    if (status.abiVersion !== protocolVersions.abiVersion || status.profile !== profile || status.status !== "step_done" ||
        status.attemptId !== attemptId || status.event !== event || status.contractAddress !== contractAddress ||
        !digest(status.transactionId) || (transactionId !== undefined && status.transactionId !== transactionId))
      invalid()
    transactionId = status.transactionId
    if (status.phase === "Conflicted" || status.phase === "Rejected") {
      if (status.durableAcknowledged !== true) invalid()
      terminal = new SdkError(status.phase === "Conflicted" ? "conflicted" : "rejected", attemptId)
      throw terminal
    }
    return status
  }
  try {
    if (options.signal?.aborted) throw exposed ? uncertain() : new SdkError("cancelled")
    let status: Status
    if (recoveredId === undefined) {
      status = await step("prepare")
      if (status.phase !== "Prepared") invalid()
      try {
        await progress("Prepared")
        try {
          await driver.checkpoint(status.transactionId)
        } catch {
          throw new SdkError("provider_failed")
        }
        if (options.signal?.aborted) throw new SdkError("cancelled")
      } catch (error) {
        await driver.step("cancel")
        throw error
      }
      exposed = true
      status = await step("submit")
      if (status.phase === "Uncertain") throw uncertain()
      if (status.phase !== "Submitted" || !status.durableAcknowledged) throw uncertain()
      await progress("Submitted")
    } else {
      status = await step("restore")
      if (!["Submitted", "Uncertain", "AwaitingCas", "Committed"].includes(status.phase) ||
          !status.durableAcknowledged) throw uncertain()
    }
    for (let count = 0; count < 240; count++) {
      if (options.signal?.aborted) throw uncertain()
      status = await step("observe")
      if (status.receipt) {
        if (!["AwaitingCas", "Committed"].includes(status.phase) || !status.durableAcknowledged) invalid()
        const finalized = receipt(status)
        await progress("Accepted")
        const committed = await step("commit")
        if (committed.phase !== "Committed" || !committed.privateCommitted ||
            !committed.privateAcknowledged || !committed.durableAcknowledged) throw uncertain()
        const result = receipt(committed)
        if (result.finalizedHash !== finalized.finalizedHash ||
            result.finalizedHeight !== finalized.finalizedHeight ||
            result.contractStateSha256 !== finalized.contractStateSha256) invalid()
        await progress("Committed")
        return result
      }
      if (!["Submitted", "Uncertain"].includes(status.phase)) invalid()
      await driver.wait()
    }
    throw uncertain()
  } catch (error) {
    if (terminal && error === terminal) throw terminal
    if (exposed) throw uncertain()
    let code: unknown
    try {
      if (error instanceof SdkError) code = error.code
    } catch { /* Only fixed public codes cross the provider boundary. */ }
    if (code === "signing_refused" || code === "cancelled" || code === "invalid_reply")
      throw new SdkError(code)
    throw new SdkError("provider_failed")
  }
}
