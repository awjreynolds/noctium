import { protocolVersions, SdkError } from "@noctium/sdk"
import { openTransactionHost as openSdkTransactionHost } from "@noctium/sdk/transaction-host"
import type { Cancellation, HostInfo, Options, Transport, Receipt, Request } from "@noctium/sdk"
import { binding, client, type Input } from "./TypedWitness.ScalarWitness.claim.js"

export { protocolVersions }

export function openTransactionHost(worker: Parameters<typeof openSdkTransactionHost>[1]) {
  return openSdkTransactionHost(binding, worker)
}

function claimInput(calls: string[]): Input {
  return {
    public: {expected: 14n}, private: {seed: 7n},
    witnesses: {
      cache: async () => { calls.push("cache"); return 1n },
      lookup: async ({seed}) => { calls.push("lookup"); return seed * 2n }
    }
  }
}

export async function runClaim(host: HostInfo, transport: Transport<"prove">, options?: Options) {
  const calls: string[] = []
  const input = claimInput(calls)
  return client(host, ["prove"], transport).prove(input, options).then(verified => ({verified, calls}))
}

// A fresh WASM deployment uses the target retained by its verified proof.
// The native stateful client starts proving once deployment finalizes.
type Prepare = (transport: Transport<"prove">) => Promise<void>
type Opened = Pick<ReturnType<typeof openTransactionHost>, "host" | "transport">
type Open = (prepare: Prepare) => Promise<Opened | Transport<"transact">>
type CallWorker = Pick<Parameters<typeof openTransactionHost>[0], "metadata" | "openCall" | "close">

function hasPublicError(error: unknown, code: "cancelled" | "provider_failed", diagnostic: string) {
  const allowed = Reflect.ownKeys(new SdkError(code))
  return error instanceof SdkError && error.name === "SdkError" && error.code === code &&
    error.message === code && error.attemptId === undefined && !("cause" in error) &&
    !error.stack?.includes(diagnostic) && Reflect.ownKeys(error).every(key => allowed.includes(key))
}

function hasLookupRequests(requests: Request[], attemptId: string, capabilities = "private,private,lookup") {
  const ids = requests.map(r => r.requestId)
  return requests.map(r => r.capability).join() === capabilities &&
    requests.every(r => r.attemptId === attemptId) &&
    ids.every(id => typeof id === "string" && /^[1-9][0-9]{0,19}$/.test(id) && BigInt(id) < 1n << 64n) &&
    new Set(ids).size === ids.length
}

async function cancelLookup(submit: (input: Input, options: Options) => Promise<unknown>, attemptId: string) {
  const {AbortController, setTimeout, clearTimeout} = globalThis as unknown as {
    AbortController: new () => {signal: Cancellation, abort(reason: Error): void}
    setTimeout(callback: () => void, delay: number): unknown
    clearTimeout(handle: unknown): void
  }
  const controller = new AbortController()
  const diagnostic = "private lookup cancelled"
  const requests: Request[] = []
  const input = claimInput([])
  let progress = 0
  let lookupSeed: bigint | undefined
  let released = false
  let release!: () => void
  const held = new Promise<void>(resolve => { release = resolve })
  let watchdog: unknown
  try {
    await submit({...input, witnesses: {
      async cache(_, request) { requests.push({...request}); return 1n },
      async lookup({seed}, request) {
        requests.push({...request})
        if (!controller.signal.aborted) {
          lookupSeed = seed
          // Unblock the provider if the host keeps waiting after abort.
          watchdog = setTimeout(() => {
            released = true
            release()
          }, 30_000)
          controller.abort(Error(diagnostic))
        }
        await held
        throw Error(diagnostic)
      }
    }}, {signal: controller.signal, onProgress() { progress++ }})
    throw Error("unexpected witness success")
  } catch (error) {
    if (!hasPublicError(error, "cancelled", diagnostic))
      throw Error("unexpected witness cancellation")
    if (released || progress !== 0 || !controller.signal.aborted ||
        lookupSeed !== input.private.seed || !hasLookupRequests(requests, attemptId))
      throw Error("invalid witness cancellation schedule")
  } finally {
    clearTimeout(watchdog)
    release()
  }
}

// The generated dispatcher maps every thrown callback error to provider_failed.
// Check the observed requests outside the callbacks so a bad correlation cannot
// masquerade as the deliberate refusal.
async function refuseLookup(submit: (input: Input) => Promise<unknown>, attemptId: string) {
  const requests: Request[] = []
  const input = claimInput([])
  const diagnostic = "private lookup unavailable"
  let refused = false
  try {
    await submit({...input, witnesses: {
      async cache(_, request) { requests.push({...request}); return 1n },
      async lookup({seed}, request) {
        requests.push({...request})
        refused = seed === input.private.seed
        throw Error(diagnostic)
      }
    }})
    throw Error("unexpected witness success")
  } catch (error) {
    if (!hasPublicError(error, "provider_failed", diagnostic))
      throw Error("unexpected witness refusal")
  }
  if (!refused || !hasLookupRequests(requests, attemptId))
    throw Error("uncorrelated witness refusal")
}

export async function runFresh(open: Open, attemptId: string, dropAck: boolean,
    refusal?: {attemptId: string, cancelledAttemptId: string}) {
  const host: HostInfo = {...protocolVersions,
    binding, capabilities: ["transact", "prove"]}
  const calls: string[] = []
  const input = claimInput(calls)
  const opened = await open(async prover => {
    const verified = await client(host, ["prove"], prover).prove(input)
    if (!verified.publicIntent.length) throw Error("empty verified projection")
  })
  const app = "host" in opened
    ? client(opened.host, ["transact"], opened.transport)
    : client(host, ["transact"], opened)
  const deployment = await app.deploy({})
  if (refusal) {
    if (new Set([deployment.attemptId, refusal.cancelledAttemptId, refusal.attemptId, attemptId]).size !== 4)
      throw Error("reused witness attempt")
    await cancelLookup((probe, options) => app.submit(probe, options), refusal.cancelledAttemptId)
    await refuseLookup(probe => app.submit(probe), refusal.attemptId)
  }
  let receipt: Receipt | undefined
  try {
    receipt = (await app.submit(input)).receipt
  } catch (error) {
    if (!dropAck || !(error instanceof Error) || !("code" in error) || error.code !== "uncertain" ||
        !("attemptId" in error) || error.attemptId !== attemptId) throw error
  }
  if (dropAck !== (receipt === undefined)) throw Error("unexpected acknowledgement")
  if (receipt && (receipt.attemptId !== attemptId || receipt.contractAddress !== deployment.contractAddress ||
      receipt.finalizedHeight <= deployment.finalizedHeight)) throw Error("crossed deployment")
  if (calls.join() !== "cache,cache,lookup,cache,lookup") throw Error("wrong callbacks")
  return {deployment, calls, receipt}
}

export async function runContinuation(worker: CallWorker, attemptId: string) {
  if (typeof attemptId !== "string" || !/^[a-f0-9]{64}$/.test(attemptId) ||
      typeof worker?.openCall !== "function" || typeof worker.close !== "function")
    throw new SdkError("invalid_value")
  const calls: string[] = []
  const requests: Request[] = []
  const seeds: bigint[] = []
  const seed = 9n
  const input: Input = {
    public: {expected: 18n}, private: {seed},
    witnesses: {
      async cache(_, request) {
        calls.push("cache")
        requests.push({...request})
        return 1n
      },
      async lookup(args, request) {
        calls.push("lookup")
        requests.push({...request})
        seeds.push(args.seed)
        return args.seed * 2n
      }
    }
  }
  const opened = openTransactionHost({
    metadata: worker.metadata,
    close: worker.close.bind(worker),
    async openDeployment() { throw new SdkError("unavailable_capability") },
    async openCall(call, options) {
      const attempt = await worker.openCall(call, options)
      if (attempt && Object.getOwnPropertyDescriptor(attempt, "attemptId")?.value === attemptId &&
          hasLookupRequests(requests, attemptId, "private,private,lookup,private,lookup") &&
          seeds.every(value => value === seed)) return attempt
      try { await attempt?.close() }
      catch { /* Preserve the reply validation failure. */ }
      throw new SdkError("invalid_reply")
    }
  })
  let receipt: Receipt
  try {
    const app = client(opened.host, ["transact"], opened.transport)
    receipt = (await app.submit(input)).receipt
  } catch (error) {
    try { await opened.close() }
    catch { /* Preserve the submission outcome, including any recovery identity. */ }
    throw error
  }
  try { await opened.close() }
  catch { throw new SdkError("uncertain", attemptId) }
  return {receipt, calls}
}
