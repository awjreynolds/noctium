import { SdkError, type Receipt, type Request } from "@noctium/sdk"
import { openRecoveryHost, openResultCallHost, openResultTransactionHost } from "@noctium/sdk/transaction-host"
import { binding, client, schema, type Input } from "./TypedWitness.PairCallArguments.claim.js"

export { binding as pairBinding }

type FreshWorker = Parameters<typeof openResultTransactionHost>[1]
type CallWorker = Parameters<typeof openResultCallHost>[1]
type RestoreWorker = Parameters<typeof openRecoveryHost>[1]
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
    const app = client(opened.host, ["transact"], opened.transport)
    try {
      await app.submit(input)
      throw Error("PairCallArguments submission unexpectedly acknowledged")
    } catch (error) {
      if (typeof error === "object" && error !== null && "result" in error)
        throw Error("PairCallArguments submission error exposed a result")
      if (!(error instanceof SdkError) || error.code !== "uncertain" || error.attemptId !== attemptId)
        throw error
    }
    if (callbacks !== 1) throw Error("missing PairCallArguments callback")
  } finally {
    await opened.close()
  }
}

export async function recoverPair(worker: RestoreWorker, deploymentReceipt: Receipt) {
  const opened = openRecoveryHost({binding, state: schema.state}, worker)
  try {
    const app = client(opened.host, ["recover", "read"], opened.transport)
    const receipt = await app.recover(worker.attemptId)
    if ("result" in receipt) throw Error("PairCallArguments recovery receipt exposed a result")
    if (receipt.contractAddress !== deploymentReceipt.contractAddress ||
        receipt.attemptId === deploymentReceipt.attemptId ||
        receipt.transactionId === deploymentReceipt.transactionId ||
        receipt.finalizedHeight <= deploymentReceipt.finalizedHeight ||
        receipt.contractStateSha256 === deploymentReceipt.contractStateSha256)
      throw Error("wrong finalized PairCallArguments receipt")
    const {total} = await app.read()
    if (total !== 14n) throw Error("wrong finalized PairCallArguments total")
    return {receipt, total}
  } finally {
    await opened.close()
  }
}
