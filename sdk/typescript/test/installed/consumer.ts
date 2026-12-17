import { openProofHost, type ProofOptions } from "@noctium/sdk/host"
import { SdkError } from "@noctium/sdk"
import { binding } from "./TypedWitness.ScalarWitness.claim.js"
import { runClaim } from "./app.js"

export async function check(options: Omit<ProofOptions, "binding">, broken = false) {
  const adapter = openProofHost({...options, binding})
  let progress = false
  try {
    const {calls, verified} = await runClaim(adapter.host, adapter.transport, {
      onProgress() { progress = true }
    })
    if (broken || calls.join() !== "cache,cache,lookup,cache,lookup" ||
        !verified.publicIntent.length || verified.result !== undefined) throw Error("bad proof")
    return {passed: true, calls, publicBytes: verified.publicIntent.length}
  } catch (error) {
    if (broken && !progress && error instanceof SdkError && error.code === "unavailable_capability")
      return {passed: true, rejected: error.code}
    throw error
  } finally { await adapter.close() }
}
