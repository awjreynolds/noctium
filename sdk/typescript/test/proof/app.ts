import { protocolVersions, SdkError } from "@noctium/sdk"
import { openTransactionHost as openSdkTransactionHost } from "@noctium/sdk/transaction-host"
import type { HostInfo, Options, Transport, Receipt, Request } from "@noctium/sdk"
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
    const allowed = Reflect.ownKeys(new SdkError("provider_failed"))
    if (!(error instanceof SdkError) || error.name !== "SdkError" || error.code !== "provider_failed" ||
        error.message !== "provider_failed" || error.attemptId !== undefined ||
        "cause" in error || error.stack?.includes(diagnostic) ||
        Reflect.ownKeys(error).some(key => !allowed.includes(key)))
      throw Error("unexpected witness refusal")
  }
  const ids = requests.map(r => r.requestId)
  if (!refused || requests.map(r => r.capability).join() !== "private,private,lookup" ||
      requests.some(r => r.attemptId !== attemptId) ||
      ids.some(id => typeof id !== "string" || !/^[1-9][0-9]{0,19}$/.test(id) || BigInt(id) >= 1n << 64n) ||
      new Set(ids).size !== 3) throw Error("uncorrelated witness refusal")
}

export async function runFresh(open: Open, attemptId: string, dropAck: boolean,
    refusal?: {attemptId: string}) {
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
    if (refusal.attemptId === attemptId || refusal.attemptId === deployment.attemptId)
      throw Error("reused witness attempt")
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
