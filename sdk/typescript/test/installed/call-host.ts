import { protocolVersions, SdkError, type Receipt } from "@noctium/sdk"
import { openTransactionHost, type CallWorker } from "@noctium/sdk/transaction-host"
import { binding, client, schema, type Input } from "./TypedWitness.ScalarWitness.claim.js"

const attemptId = "a".repeat(64)
const otherAttemptId = "b".repeat(64)
const contractAddress = "c".repeat(64)
const receipt: Receipt = {
  attemptId, contractAddress, transactionId: "d".repeat(64), finalizedHeight: 9n,
  finalizedHash: "e".repeat(64), contractStateSha256: "f".repeat(64)
}
const input: Input = {
  public: {expected: 18n}, private: {seed: 9n},
  witnesses: {async cache() { return 1n }, async lookup({seed}) { return seed * 2n }}
}

function equal(actual: unknown, expected: unknown, label: string) {
  if (actual !== expected) throw Error(label)
}

async function rejected(action: Promise<unknown>, code: SdkError["code"], expectedId?: string) {
  try { await action }
  catch (error) {
    if (error instanceof SdkError && error.code === code && error.attemptId === expectedId) return
    const observed = error instanceof SdkError ? error.code + "/" + error.attemptId : String(error)
    throw Error("expected " + code + "/" + expectedId + ", received " + observed, {cause: error})
  }
  throw Error("expected " + code)
}

function open(workerOptions: {
  openedAttempt?: () => string
  submit?: () => Promise<Receipt>
  failAttemptClose?: boolean
} = {}) {
  const effects: string[] = []
  const worker: CallWorker = {
    metadata: {...protocolVersions, binding, contractAddress},
    close() { effects.push("close worker") },
    async openCall(call) {
      effects.push("open")
      const request = {attemptId, requestId: "1", operation: "noctium.lookup.v1", capability: "lookup"}
      equal(JSON.stringify(call.public), '{"expected":"18"}', "wrong public wire input")
      equal(JSON.stringify(call.private), '{"seed":"9"}', "wrong private wire input")
      equal(await call.respond("lookup", call.private, request), "18", "wrong encoded witness reply")
      return {
        attemptId: workerOptions.openedAttempt?.() ?? attemptId,
        result: null,
        transaction: {async submit() {
          effects.push("submit")
          return workerOptions.submit ? await workerOptions.submit() : receipt
        }},
        close() {
          effects.push("close attempt")
          if (workerOptions.failAttemptClose) throw Error("detach failed")
        }
      }
    }
  }
  Object.defineProperty(worker, "openDeployment", {get() {
    effects.push("read openDeployment")
    throw Error("call-only worker inspected deployment")
  }})
  const host = openTransactionHost({binding, result: schema.result}, worker, {attemptId})
  return {host, app: client(host.host, ["transact"], host.transport), effects}
}

export async function checkCallHost() {
  const live = open({async submit() {
    await rejected(live.host.close(), "unavailable_capability")
    await rejected(live.app.submit(input), "unavailable_capability")
    return receipt
  }})
  await rejected(live.app.deploy({}), "unavailable_capability")
  equal(live.effects.length, 0, "deployment reached the worker")
  const submitted = await live.app.submit(input)
  equal(submitted.result, undefined, "wrong generated call result")
  for (const field of Object.keys(receipt) as (keyof Receipt)[])
    equal(submitted.receipt[field], receipt[field], "wrong receipt " + field)
  await rejected(live.app.submit(input), "unavailable_capability")
  await Promise.all([live.host.close(), live.host.close()])
  await rejected(live.app.submit(input), "unavailable_capability")
  equal(live.effects.join(","), "open,submit,close attempt,close worker", "wrong successful lifecycle")

  let candidateId = otherAttemptId
  const crossed = open({openedAttempt: () => candidateId})
  await rejected(crossed.app.submit(input), "invalid_reply")
  equal(crossed.effects.join(","), "open,close attempt", "crossed attempt reached submission")
  candidateId = attemptId
  equal((await crossed.app.submit(input)).receipt.attemptId, attemptId, "corrected attempt failed")
  await crossed.host.close()
  equal(crossed.effects.join(","), "open,close attempt,open,submit,close attempt,close worker", "wrong retry lifecycle")

  const crossedReceipt = open({async submit() { return {...receipt, attemptId: otherAttemptId} }})
  await rejected(crossedReceipt.app.submit(input), "uncertain", attemptId)
  await rejected(crossedReceipt.app.submit(input), "unavailable_capability")
  await crossedReceipt.host.close()
  equal(crossedReceipt.effects.join(","), "open,submit,close attempt,close worker", "wrong uncertain lifecycle")

  for (const code of ["rejected", "conflicted"] as const) {
    const terminal = open({async submit() { throw new SdkError(code, otherAttemptId) }})
    await rejected(terminal.app.submit(input), code, attemptId)
    await rejected(terminal.app.submit(input), "unavailable_capability")
    await terminal.host.close()
    equal(terminal.effects.join(","), "open,submit,close attempt,close worker", "wrong terminal lifecycle")
  }

  const refused = open({failAttemptClose: true, async submit() { throw new SdkError("rejected", otherAttemptId) }})
  await rejected(refused.app.submit(input), "rejected", attemptId)
  await rejected(refused.app.submit(input), "unavailable_capability")
  await refused.host.close()
  equal(refused.effects.join(","), "open,submit,close attempt,close worker", "wrong failed lifecycle")
}
