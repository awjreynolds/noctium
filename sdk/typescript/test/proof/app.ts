import type { HostInfo, Options, Transport } from "@noctium/sdk"
import { client, type Input } from "./TypedWitness.ScalarWitness.claim.js"

export async function runClaim(host: HostInfo, transport: Transport<"prove">, options?: Options) {
  const calls: string[] = []
  const input: Input = {
    public: {expected: 14n}, private: {seed: 7n},
    witnesses: {
      cache: async () => { calls.push("cache"); return 1n },
      lookup: async ({seed}) => { calls.push("lookup"); return seed * 2n }
    }
  }
  return client(host, ["prove"], transport).prove(input, options).then(verified => ({verified, calls}))
}
