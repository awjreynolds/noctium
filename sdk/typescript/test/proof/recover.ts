import { recoveryTransport, type HostInfo, type RecoverySource } from "@noctium/sdk"
import { binding, client, schema } from "./TypedWitness.ScalarWitness.claim.js"

export async function recoverClaim(source: RecoverySource) {
  const host: HostInfo = {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2,
    binding, capabilities: ["recover", "read"]}
  const app = client(host, ["recover", "read"], recoveryTransport(schema.state, source))
  const receipt = await app.recover(source.attemptId)
  if ((await app.read()).total !== 14n) throw Error("wrong finalized total")
  return receipt
}
