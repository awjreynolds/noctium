import { openProofHost, type ProofOptions } from "@noctium/sdk/host"
import { SdkError } from "@noctium/sdk"
import { openRecoveryHost, openTransactionHost } from "@noctium/sdk/transaction-host"
import { binding, client } from "./TypedWitness.ScalarWitness.claim.js"
import { runClaim } from "./app.js"

// Keep the provider asynchronous and distinguish calls with identical arguments.
// Proof hosts terminate on rejected replies. Native session retry is checked separately.
async function checkRefusals(adapter: ReturnType<typeof openProofHost>) {
  const prover = client(adapter.host, ["prove"], adapter.transport)
  const refused: string[] = []
  const order = ["cache", "cache", "lookup", "cache", "lookup"]
  for (const [name, wrong, expected] of [
    ["cache-1", [0], [0]], ["cache-2", [1], [1, 0]], ["cache-3", [3], [1, 1, 14, 0]],
    ["lookup-1", [2], [1, 1, 0, 1, 14]], ["lookup-2", [4], [1, 1, 14, 1, 0]],
    ["lookup-both", [2, 4], [1, 1, 0, 1, 0]]
  ] as const) {
    const replies: bigint[] = []
    const calls: string[] = []
    const progress: string[] = []
    const respond = async (provider: string, value: bigint) => {
      const index = calls.length
      calls.push(provider)
      await Promise.resolve()
      const result = wrong.some(i => i === index) ? 0n : value
      replies.push(result)
      return result
    }
    try {
      await prover.prove({
        public: {expected: 14n}, private: {seed: 7n},
        witnesses: {
          cache: () => respond("cache", 1n),
          lookup: ({seed}) => {
            if (seed !== 7n) throw Error("changed lookup argument")
            return respond("lookup", seed * 2n)
          }
        }
      }, {onProgress(event) { progress.push(event.kind) }})
    } catch (error) {
      if (!(error instanceof SdkError) || error.code !== "invalid_reply" ||
          error.message !== error.code || error.attemptId !== undefined || "cause" in error ||
          replies.join() !== expected.join() || calls.join() !== order.slice(0, expected.length).join() ||
          progress.length !== expected.length ||
          progress.some(kind => kind !== "witness")) throw Error("incorrect refusal " + name)
      refused.push(name)
      continue
    }
    throw Error("accepted incorrect callback " + name)
  }
  return refused
}

export async function check(options: Omit<ProofOptions, "binding">, broken = false) {
  if (typeof openTransactionHost !== "function" || typeof openRecoveryHost !== "function")
    throw Error("missing installed transaction host")
  const adapter = openProofHost({...options, binding})
  const progress: string[] = []
  try {
    const refusedCallbacks = broken ? [] : await checkRefusals(adapter)
    const {calls, verified} = await runClaim(adapter.host, adapter.transport, {
      onProgress(event) { progress.push(event.kind) }
    })
    if (broken || calls.join() !== "cache,cache,lookup,cache,lookup" ||
        progress.slice(-2).join() !== "proving,verified" ||
        !verified.publicIntent.length || verified.result !== undefined) throw Error("bad proof")
    return {passed: true, calls, refusedCallbacks, publicBytes: verified.publicIntent.length}
  } catch (error) {
    if (broken && progress.length === 0 && error instanceof SdkError && error.code === "unavailable_capability")
      return {passed: true, rejected: error.code}
    throw error
  } finally { await adapter.close() }
}
