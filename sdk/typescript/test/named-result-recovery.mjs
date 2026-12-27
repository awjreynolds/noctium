import assert from "node:assert/strict"
import {resolve} from "node:path"
import {fileURLToPath} from "node:url"
import test from "node:test"
import {build} from "esbuild"

const bindingPath = process.env.NOCTIUM_PAIR_CALL_ARGUMENTS_BINDING
if (!bindingPath) throw Error("set NOCTIUM_PAIR_CALL_ARGUMENTS_BINDING to the generated PairCallArguments binding")
const generatedPath = resolve(bindingPath)
const sdk = resolve(process.env.NOCTIUM_NAMED_RESULT_SDK_DIST ?? fileURLToPath(new URL("../dist/", import.meta.url)))
const {outputFiles} = await build({
  stdin: {resolveDir: fileURLToPath(new URL(".", import.meta.url)), contents: `
export {binding, schema, client} from "./TypedWitness.PairCallArguments.claim.js"
export {protocolVersions, SdkError} from ${JSON.stringify(resolve(sdk, "index.js"))}
export {openRecoveryHost, openTransactionHost} from ${JSON.stringify(resolve(sdk, "transaction-host.js"))}
`},
  alias: {"@noctium/sdk": resolve(sdk, "index.js"), "@noctium/sdk/transaction-host": resolve(sdk, "transaction-host.js")},
  plugins: [{name: "generated-pair-call-arguments", setup(builder) {
    builder.onResolve({filter: /^\.\/TypedWitness\.PairCallArguments\.claim\.js$/}, () => ({path: generatedPath}))
  }}],
  bundle: true, platform: "neutral", format: "esm", target: "es2022", write: false
})
const {binding, schema, client, protocolVersions, SdkError, openRecoveryHost, openTransactionHost} = await import(
  "data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"))

const address = "a".repeat(64)
const attemptId = "b".repeat(64)
const transactionId = "c".repeat(64)
const planSha256 = "d".repeat(64)
const receipt = {attemptId, transactionId, contractAddress: address, finalizedHeight: 4n,
  finalizedHash: "e".repeat(64), contractStateSha256: "f".repeat(64)}
const metadata = {...protocolVersions, binding, contractAddress: address}
function inputFor(counters) {
  return {public: {expected: 14n}, private: {request: {amount: 7n, okay: true}},
  witnesses: {async pair({request}) {
      counters.callbacks++
      return {amount: request.amount * 2n, okay: request.okay}
    }}}
}
const call = {attemptId, requestId: "1", operation: "noctium.pair.v1", capability: "pair"}

function callWorker(counters) {
  return {metadata, close() {}, async openCall(encoded) {
    counters.opens++
    const reply = await encoded.respond("pair", schema.witnesses.pair.args.encode({request: {amount: 7n, okay: true}}), call)
    assert.deepEqual(reply, schema.witnesses.pair.reply.encode({amount: 14n, okay: true}))
    return {attemptId, result: {amount: "14"}, close() {}, transaction: {async submit() {
      counters.submits++
      throw Object.assign(new SdkError("uncertain", attemptId), {result: {amount: "14"}})
    }}}
  }}
}

function recoveryWorker(counters, recover) {
  return {metadata, attemptId, close() {}, async openRecovery(id) {
    counters.opens++
    assert.equal(id, attemptId)
    return {identity: {attemptId, transactionId, contractAddress: address, planSha256},
      close() { counters.attemptCloses++ }, transaction: {recover},
      readCell() { return {expected: "14"} }}
  }}
}

test("uncertain named result exposes no result and cannot retry or replay callbacks", async () => {
  const counters = {opens: 0, submits: 0, callbacks: 0}
  const input = inputFor(counters)
  const opened = openTransactionHost({binding, result: schema.result}, callWorker(counters), {attemptId})
  const connected = client(opened.host, ["transact"], opened.transport)
  await assert.rejects(connected.submit(input), error => error.code === "uncertain" && error.attemptId === attemptId && !("result" in error))
  await assert.rejects(connected.submit(input), {code: "unavailable_capability"})
  assert.deepEqual(counters, {opens: 1, submits: 1, callbacks: 1})
  await opened.close()
})

test("terminal recovery strips extra receipt and failure fields", async () => {
  const counters = {opens: 0, attemptCloses: 0, recovers: 0}
  const opened = openRecoveryHost({binding, state: schema.state}, recoveryWorker(counters, async () => {
    counters.recovers++
    return receipt
  }))
  const app = client(opened.host, ["recover", "read"], opened.transport)
  assert.deepEqual(await app.recover(attemptId), receipt)
  assert.deepEqual(Object.keys(await app.recover(attemptId)).sort(),
    ["attemptId", "contractAddress", "contractStateSha256", "finalizedHash", "finalizedHeight", "transactionId"].sort())
  assert.equal(counters.recovers, 2)

  await opened.close()
  const forgedCounters = {opens: 0, attemptCloses: 0, recovers: 0}
  const forged = openRecoveryHost({binding, state: schema.state}, recoveryWorker(forgedCounters, async () => ({...receipt, secret: "leak", result: {amount: "14"}})))
  const forgedApp = client(forged.host, ["recover", "read"], forged.transport)
  assert.deepEqual(await forgedApp.recover(attemptId), receipt)
  assert.equal(forgedCounters.opens, 1)
  await forged.close()

  const errorCounters = {opens: 0, attemptCloses: 0, recovers: 0}
  const failed = openRecoveryHost({binding, state: schema.state}, recoveryWorker(errorCounters, async () => {
    throw Object.assign(new SdkError("uncertain", attemptId), {secret: "leak"})
  }))
  const failedApp = client(failed.host, ["recover", "read"], failed.transport)
  await assert.rejects(failedApp.recover(attemptId), error => error.code === "uncertain" &&
    error.attemptId === attemptId && !("secret" in error))
  assert.equal(errorCounters.opens, 1)
  await failed.close()
})
