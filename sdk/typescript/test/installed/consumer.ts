import { openProofHost, type ProofOptions } from "@noctium/sdk/host"
import { SdkError } from "@noctium/sdk"
import { openRecoveryHost, openTransactionHost } from "@noctium/sdk/transaction-host"
import { binding } from "./TypedWitness.ScalarWitness.claim.js"
import { runClaim } from "./app.js"

export async function check(options: Omit<ProofOptions, "binding">, broken = false) {
  if (typeof openTransactionHost !== "function" || typeof openRecoveryHost !== "function")
    throw Error("missing installed transaction host")
  const adapter = openProofHost({...options, binding})
  const progress: string[] = []
  try {
    const {calls, verified} = await runClaim(adapter.host, adapter.transport, {
      onProgress(event) { progress.push(event.kind) }
    })
    if (broken || calls.join() !== "cache,cache,lookup,cache,lookup" ||
        progress.slice(-2).join() !== "proving,verified" ||
        !verified.publicIntent.length || verified.result !== undefined) throw Error("bad proof")
    return {passed: true, calls, publicBytes: verified.publicIntent.length}
  } catch (error) {
    if (broken && progress.length === 0 && error instanceof SdkError && error.code === "unavailable_capability")
      return {passed: true, rejected: error.code}
    throw error
  } finally { await adapter.close() }
}
