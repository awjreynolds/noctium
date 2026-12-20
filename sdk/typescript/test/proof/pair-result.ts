import { type Request } from "@noctium/sdk"
import { openResultCallHost, openResultTransactionHost } from "@noctium/sdk/transaction-host"
import { binding, client, schema, type Input } from "./TypedWitness.PairCallArguments.claim.js"

export { binding as pairBinding }

type FreshWorker = Parameters<typeof openResultTransactionHost>[1]
type CallWorker = Parameters<typeof openResultCallHost>[1]
const generated = {binding, result: schema.result}

export async function deployPair(worker: FreshWorker) {
  const opened = openResultTransactionHost(generated, worker)
  try {
    return await client(opened.host, ["transact"], opened.transport).deploy({})
  } finally {
    await opened.close()
  }
}

export async function submitPair(worker: CallWorker, attemptId: string) {
  let callbacks = 0
  const input: Input = {
    public: {expected: 14n},
    private: {request: {amount: 7n, okay: true}},
    witnesses: {
      async pair({request: argument}, request: Request) {
        if (callbacks++ !== 0 || argument.amount !== 7n || argument.okay !== true ||
            request.operation !== "noctium.pair.v1" || request.capability !== "pair" ||
            request.attemptId !== attemptId || typeof request.requestId !== "string" ||
            !/^[1-9][0-9]{0,19}$/.test(request.requestId) ||
            BigInt(request.requestId) >= (1n << 64n))
          throw Error("wrong PairCallArguments callback")
        return {amount: 14n, okay: true}
      }
    }
  }
  const opened = openResultCallHost(generated, worker, attemptId)
  try {
    const submitted = await client(opened.host, ["transact"], opened.transport).submit(input)
    if (submitted.result.amount !== 14n) throw Error("wrong PairCallArguments result")
    if (callbacks !== 1) throw Error("missing PairCallArguments callback")
    return submitted
  } finally {
    await opened.close()
  }
}
