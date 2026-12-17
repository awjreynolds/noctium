import type { Receipt, HostInfo } from "@noctium/sdk"
import { binding, client } from "./TypedWitness.ScalarWitness.claim.js"

// Fixture plan digest from the pinned K7 manifest. Rust checks both pins on each read.
const planSha256 = "7ff9ef2745646e2ca3cee0ffefc2beb7bdc0a1a4a24a2de2f7ee41df150e7bf2"
export async function recoverClaim(
  attemptId: string, transactionId: string, recover: (id: string) => Promise<Receipt>,
  readCell: (request: Uint8Array) => Uint8Array
) {
  const host: HostInfo = {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2,
    binding, capabilities: ["recover", "read"]}
  let finalized: Receipt | undefined
  const app = client(host, ["recover", "read"], {
    async recover(id) {
      if (id !== attemptId) throw Error("unknown attempt")
      const receipt = await recover(transactionId)
      if (receipt.attemptId !== attemptId || receipt.transactionId !== transactionId)
        throw Error("crossed recovery")
      finalized = receipt
      return receipt
    },
    async read() {
      if (!finalized) throw Error("no finalized state")
      const request = {abiVersion: 1, name: "total", keys: [], planSha256,
        stateSha256: finalized.contractStateSha256}
      const cell = JSON.parse(new TextDecoder().decode(readCell(new TextEncoder().encode(JSON.stringify(request)))))
      if (cell.kind !== "cell" || cell.abiVersion !== 1) throw Error("unexpected cell")
      return {total: cell.value}
    }
  })
  const receipt = await app.recover(attemptId)
  if ((await app.read()).total !== 14n) throw Error("wrong finalized total")
  return receipt
}
