import { protocolVersions } from "@noctium/sdk"
import type { HostInfo, Options, Transport, Receipt } from "@noctium/sdk"
import { binding, client, type Input } from "./TypedWitness.ScalarWitness.claim.js"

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
type Open = (prepare: Prepare) => Promise<Transport<"transact">>

export async function runFresh(open: Open, attemptId: string, dropAck: boolean) {
  const host: HostInfo = {...protocolVersions,
    binding, capabilities: ["transact", "prove"]}
  const calls: string[] = []
  const input = claimInput(calls)
  const transport = await open(async prover => {
    const verified = await client(host, ["prove"], prover).prove(input)
    if (!verified.publicIntent.length) throw Error("empty verified projection")
  })
  const app = client(host, ["transact"], transport)
  const deployment = await app.deploy({})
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
