/** Portable SDK surface. Host adapters own native handles, encodings and private journals. */
export const sdkVersion = 1 as const
/** Versions supported by this SDK build. Negotiation still checks the supplied host. */
export const protocolVersions = Object.freeze({sdkVersion, abiVersion: 1, witnessProtocolVersion: 2} as const)

export type ErrorCode =
  | "unsupported_version" | "unavailable_capability" | "invalid_value"
  | "artifact_mismatch" | "invalid_reply" | "provider_failed" | "cancelled"
  | "missing_intent_sha256" | "intent_sha256_mismatch" | "proof_failed" | "signing_refused" | "uncertain" | "transaction_busy"
  | "outside_time_to_dismiss"
  /** The call was accepted and took effect, but the private store held another revision, so none of the call's
   * private writes was applied. Never repeat the call. Read the contract state and reconcile the private state. */
  | "conflicted"
  /** Final. The attempt can never land. Either the chain adapter reported from the first submission that no node can
   * have taken it, or its time to live passed and this host's own complete scan of finalized blocks did not
   * find it. Prove a new call if it is still needed. */
  | "rejected"
  /** Not final. The application's own relay reports that the attempt expired, and the browser cannot check that.
   * The transaction may still land, so a replacement can take effect twice. Recover the attempt again. */
  | "reported_expired"
  /** The contract state changed after proving. The wallet was not asked. Load the state again and prove a new call. */
  | "stale_state"
  /** The chain changed its ledger parameters after proving, so the gas in the call no longer holds. A change of the
   * fee prices alone is accepted. The wallet was not asked. Read the parameters again and prove a new call. */
  | "chain_parameters_changed"
  /** The journal holds no such attempt. Do not wait for this attempt. This says nothing about the chain. If the
   * journal was lost, read the contract state first. */
  | "no_record"
  /** Another finalized transaction carried this attempt, and it may have failed there. No private write was
   * committed. Read the contract state before deciding what to do. On Node this is final, because Rust read the
   * chain. In the browser it is a relay's report, and the attempt may still land: send no replacement before a
   * node that you trust confirms it. */
  | "included_elsewhere"
  /** The call took effect, but another transaction also changed the contract after it was prepared. No private
   * write was committed. Never repeat the call. Keep the journal record, which holds the staged private values,
   * read the contract state and reconcile them. In the browser this is a relay's report, which a later observation
   * can replace. */
  | "state_superseded"
  /** The call is finalized, but it failed in part. The fee was taken, and `guaranteedPartApplied` tells whether
   * more took effect. No private write was committed. Never repeat the call blindly. Read the contract state and
   * the balances first. In the browser this is a relay's report, and the whole call may still have taken effect:
   * send no replacement before a node that you trust confirms it. */
  | "failed_in_part"

export class SdkError extends Error {
  /** Present only for `failed_in_part`. True when the part before the checkpoint, or token movements, took effect.
   * False when only the fee was taken. */
  declare readonly guaranteedPartApplied?: boolean
  constructor(readonly code: ErrorCode, readonly attemptId?: string, guaranteedPartApplied?: boolean) {
    super(code)
    this.name = "SdkError"
    if (guaranteedPartApplied !== undefined) this.guaranteedPartApplied = guaranteedPartApplied
  }
}

/** Integer magnitudes never pass through a JS number, even for small ranges. */
export function uint(value: unknown, exclusive: bigint): bigint {
  if (typeof exclusive !== "bigint" || typeof value !== "bigint" || value < 0n || value >= exclusive)
    throw new SdkError("invalid_value")
  return value
}

/** Copy before handing control to asynchronous code. Reject shared storage. */
export function bytes(value: unknown, length: number): Uint8Array {
  if (!(value instanceof Uint8Array) || !(value.buffer instanceof ArrayBuffer) ||
      value.byteLength !== length) throw new SdkError("invalid_value")
  return new Uint8Array(value)
}

export type Optional<T> = { readonly present: boolean, readonly value: T }
export type Capability = "read" | "prove" | "transact" | "recover"

export interface HostInfo {
  readonly sdkVersion: number
  readonly abiVersion: number
  readonly witnessProtocolVersion: number
  readonly binding: Binding
  readonly capabilities: readonly Capability[]
}

/** Check the selected transport before dispatch. Rust separately authenticates artifacts. */
export function negotiate(host: HostInfo, binding: Binding, required: readonly Capability[]): void {
  if (host.sdkVersion !== sdkVersion || host.abiVersion !== protocolVersions.abiVersion ||
      host.witnessProtocolVersion !== protocolVersions.witnessProtocolVersion) throw new SdkError("unsupported_version")
  for (const key of ["profile", "contract", "entrypoint"] as const) {
    if (!binding[key] || host.binding[key] !== binding[key]) throw new SdkError("artifact_mismatch")
  }
  for (const capability of required) {
    if (!Object.hasOwn(methods, capability) || !host.capabilities.includes(capability))
      throw new SdkError("unavailable_capability")
  }
}

export interface Binding {
  readonly profile: string
  readonly contract: string
  readonly entrypoint: string
}

export interface Request {
  readonly attemptId: string
  readonly requestId: string
  readonly operation: string
  readonly capability: string
}

export type Witness<Args, Reply> = (args: Args, request: Request) => Promise<Reply>

/** A frozen copy of Rust's pending request, checked against the action the driver expects.
 * Decisions are per attempt. An approval never supplies a native checked reply.
 * Funding and signing run before Rust seals and identifies the transaction. */
export interface ApprovalRequest extends Request {
  readonly operation: "funding.native.v1" | "approval.sign.v1"
  readonly profile: string
  readonly contractAddress: string
  readonly event: "Call" | "Deploy" | "Maintain"
  /** The called entrypoint. Deployment and maintenance name none. */
  readonly entrypoint: string | null
  readonly networkId: string
  /** The policy's decimal limit on DUST spent by this transaction. It is not a fee quote. */
  readonly maxDust: string
  readonly intentSha256: string
}

export interface HostProviders {
  readonly approve: (request: ApprovalRequest) => Promise<boolean>
  readonly journal: {
    load(attemptId: string): Promise<{revision: string, data: Uint8Array} | undefined>
    compareExchange(attemptId: string, expectedRevision: string | undefined,
      next: {revision: string, data: Uint8Array}): Promise<boolean>
  }
}

export interface Invocation<Public, Private, Providers> {
  readonly public: Public
  readonly private: Private
  readonly witnesses: Providers
}

export type Phase = "Prepared" | "Persisted" | "Submitted" | "Uncertain" |
  "Accepted" | "Rejected" | "Committed" | "Conflicted" | "Cancelled"

export type Progress =
  | { readonly kind: "witness" | "proving" | "verified" }
  | { readonly kind: "transaction", readonly attemptId: string, readonly phase: Phase }

/** Structural subset shared by DOM and Node AbortSignal. */
export interface Cancellation {
  readonly aborted: boolean
  addEventListener(type: "abort", listener: () => void, options?: { once: boolean }): void
  removeEventListener(type: "abort", listener: () => void): void
}

export interface Options {
  readonly signal?: Cancellation
  readonly onProgress?: (event: Progress) => void
}

function checkedIntentSha256(value: unknown): string {
  if (value == null) throw new SdkError("missing_intent_sha256")
  if (typeof value !== "string" || !/^[0-9a-f]{64}$/.test(value)) throw new SdkError("intent_sha256_mismatch")
  return value
}

export function checkedIntentDigests({intentSha256, deploymentIntentSha256}: {
  intentSha256: unknown, deploymentIntentSha256?: unknown
}) {
  const call = {intentSha256: checkedIntentSha256(intentSha256)}
  return deploymentIntentSha256 == null ? call :
    {...call, deploymentIntentSha256: checkedIntentSha256(deploymentIntentSha256)}
}

export interface Verified<Result> {
  readonly intentSha256: string
  readonly deploymentIntentSha256?: string
  readonly result: Result
  readonly publicIntent: Uint8Array
}

/** Identifies the finalized inclusion block, even after the chain head advances. */
export interface Receipt {
  readonly attemptId: string
  readonly transactionId: string
  readonly contractAddress: string
  readonly finalizedHeight: bigint
  readonly finalizedHash: string
  readonly contractStateSha256: string
}

/** Capabilities are independent. Proof-only clients have no signing or submission methods. */
export interface Operations<Input, Result, State, Constructor> {
  read(options?: Options): Promise<State>
  prove(input: Input, options?: Options): Promise<Verified<Result>>
  deploy(input: Constructor, options?: Options): Promise<Receipt>
  submit(input: Input, options?: Options): Promise<{readonly receipt: Receipt, readonly result: Result}>
  recover(attemptId: string, options?: Options): Promise<Receipt>
}

const methods = {
  read: ["read"], prove: ["prove"], transact: ["deploy", "submit"], recover: ["recover"]
} as const satisfies Record<Capability, readonly string[]>

type Methods<C extends Capability> = (typeof methods)[C][number]
export type Client<Input, Result, State, Constructor, C extends Capability> =
  Readonly<Pick<Operations<Input, Result, State, Constructor>, Methods<C>>>

// An array's element type lists possible capabilities. Only a fixed tuple slot
// with a single literal guarantees a method exists after negotiation.
type Contains<C extends readonly Capability[], K extends Capability> =
  C extends readonly [infer First, ...infer Rest extends Capability[]]
    ? [First] extends [K] ? true : Contains<Rest, K>
    : false

type Guaranteed<C extends readonly Capability[]> = {
  [K in Capability]: [Contains<C, K>] extends [true] ? K : never
}[Capability]

export type Connected<I, R, S, D, C extends readonly Capability[]> =
  Client<I, R, S, D, Guaranteed<C>> & Partial<Client<I, R, S, D, C[number]>>

/** Bind only the requested methods. Keep credentials and adapter internals off the client. */
export function connect<I, R, S, D, const C extends readonly Capability[]>(
  host: HostInfo, binding: Binding, capabilities: C,
  operations: Client<I, R, S, D, NoInfer<C[number]>>
): Connected<I, R, S, D, C> {
  negotiate(host, binding, capabilities)
  const selected: Partial<Operations<I, R, S, D>> = {}
  for (const capability of capabilities) {
    for (const key of methods[capability]) {
      const method = operations[key as Methods<C[number]>]
      if (typeof method !== "function") throw new SdkError("unavailable_capability")
      Object.assign(selected, { [key]: method.bind(operations) })
    }
  }
  return Object.freeze(selected) as Connected<I, R, S, D, C>
}

export * from "./binding.js"
