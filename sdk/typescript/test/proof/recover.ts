import { SdkError, recoveryTransport, type HostInfo, type RecoverySource } from "@noctium/sdk"
import { binding, client, schema } from "./TypedWitness.ScalarWitness.claim.js"

export async function recoverClaim(source: RecoverySource) {
  const host: HostInfo = {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2,
    binding, capabilities: ["recover", "read"]}
  const app = client(host, ["recover", "read"], recoveryTransport(schema.state, source))
  const receipt = await app.recover(source.attemptId)
  if ((await app.read()).total !== 14n) throw Error("wrong finalized total")
  // Feed the authenticated result through an out-of-order callback pair.
  // No extra transaction or private read is needed for these rejection checks.
  let release!: () => void
  const gate = new Promise<void>(resolve => { release = resolve })
  let first = true
  let reads = 0
  const race = client(host, ["recover", "read"], recoveryTransport(schema.state, {
    ...source,
    async recover() {
      if (first) { first = false; await gate; return receipt }
      return {...receipt, contractAddress: receipt.contractAddress + "0"}
    },
    readCell() { reads++; throw Error("unexpected read") }
  }))
  async function rejects(pending: Promise<unknown>, code: string) {
    try { await pending }
    catch (error) {
      if (error instanceof SdkError && error.code === code) return
      throw error
    }
    throw Error("missing rejection")
  }
  const late = race.recover(source.attemptId)
  await rejects(race.recover(source.attemptId), "invalid_reply")
  release()
  await rejects(late, "uncertain")
  await rejects(race.read(), "unavailable_capability")
  if (reads !== 0) throw Error("late callback restored read access")
  return receipt
}
