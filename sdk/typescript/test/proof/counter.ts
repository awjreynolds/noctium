import { SdkError, type NativeBoolMap, type Receipt, type Request } from "@noctium/sdk"
import { openCallHost, openRecoveryHost, openTransactionHost } from "@noctium/sdk/transaction-host"
import { binding, client, schema, type Input } from "./NoctiumExamples.PrivateStateCounter.advance.js"

export { binding as counterBinding }

export const counterReadName = "private_state.read.NoctiumExamples.Wallet.saved.v1"
const nextName = "NoctiumExamples.nextValue"

type FreshWorker = Parameters<typeof openTransactionHost>[1]
type CallWorker = Parameters<typeof openCallHost>[1]
type RestoreWorker = Parameters<typeof openRecoveryHost>[1]

export async function deployCounter(worker: FreshWorker) {
  const opened = openTransactionHost(binding, worker)
  try {
    return await client(opened.host, ["transact"], opened.transport).deploy({})
  } finally {
    await opened.close()
  }
}

export async function submitCounter(worker: CallWorker, attemptId: string, previous: bigint,
    readSaved: (request: Request) => bigint | Promise<bigint>) {
  const expected = previous + 1n
  const requests: string[] = []
  function record(request: Request, operation: string, capability: string, index: number) {
    const {requestId} = request
    if (request.operation !== operation || request.capability !== capability ||
        request.attemptId !== attemptId || typeof requestId !== "string" ||
        !/^[1-9][0-9]{0,19}$/.test(requestId) || BigInt(requestId) >= (1n << 64n) ||
        requests.length !== index || requests.includes(requestId))
      throw Error("wrong counter callback identity")
    requests.push(requestId)
  }
  const input: Input = {
    public: {expected}, private: {},
    witnesses: {
      async [counterReadName](args, request) {
        record(request, "private_state.read.v1", "private_state:NoctiumExamples.Wallet", 0)
        if (Object.keys(args).length !== 0) throw Error("wrong counter read arguments")
        const saved = await readSaved(request)
        if (saved !== previous) throw Error("wrong committed private count")
        return saved
      },
      async [nextName]({previous: saved}, request) {
        record(request, "noctium.witness.NoctiumExamples.nextValue.v1", nextName, 1)
        if (saved !== previous) throw Error("wrong counter nextValue argument")
        return saved + 1n
      }
    }
  }

  const opened = openCallHost(binding, worker, attemptId)
  try {
    const app = client(opened.host, ["transact"], opened.transport)
    try {
      await app.submit(input)
      throw Error("counter submission unexpectedly acknowledged")
    } catch (error) {
      if (!(error instanceof SdkError) || error.code !== "uncertain" || error.attemptId !== attemptId)
        throw error
    }
    if (requests.length !== 2) throw Error("missing counter callbacks")
  } finally {
    await opened.close()
  }
}

export async function recoverCounter(worker: RestoreWorker, previousReceipt: Receipt, expected: bigint,
    mapEnabled: boolean) {
  if (schema.state.names.includes("spent") !== mapEnabled)
    throw Error("counter binding does not match map configuration")
  const opened = openRecoveryHost({binding, state: schema.state}, worker)
  try {
    const app = client(opened.host, ["recover", "read"], opened.transport)
    const receipt = await app.recover(worker.attemptId)
    if (receipt.contractAddress !== previousReceipt.contractAddress ||
        receipt.attemptId === previousReceipt.attemptId || receipt.transactionId === previousReceipt.transactionId ||
        receipt.finalizedHeight <= previousReceipt.finalizedHeight ||
        receipt.contractStateSha256 === previousReceipt.contractStateSha256)
      throw Error("wrong finalized counter receipt")
    const {count, spent}: {count: bigint, spent?: NativeBoolMap} = await app.read()
    if (count !== expected) throw Error("wrong finalized count")
    if (mapEnabled) {
      if (spent?.get(1n) !== true) throw Error("wrong finalized spent entry for key 1")
      if (spent.get(2n) !== (expected === 1n ? undefined : true))
        throw Error("wrong finalized spent entry for key 2")
      if (spent.get(0n) !== undefined) throw Error("wrong finalized spent entry for key 0")
    }
    return {receipt, count}
  } finally {
    await opened.close()
  }
}
