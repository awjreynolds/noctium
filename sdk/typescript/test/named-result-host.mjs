import assert from "node:assert/strict"
import {resolve} from "node:path"
import {fileURLToPath} from "node:url"
import test from "node:test"
import {build} from "esbuild"

const bindingPath = process.env.NOCTIUM_PAIR_CALL_ARGUMENTS_BINDING
if (!bindingPath) throw Error("set NOCTIUM_PAIR_CALL_ARGUMENTS_BINDING to the generated PairCallArguments binding")
const generatedPath = resolve(bindingPath)
const sdk = resolve(process.env.NOCTIUM_NAMED_RESULT_SDK_DIST ??
  fileURLToPath(new URL("../dist/", import.meta.url)))
const {outputFiles} = await build({
  stdin: {
    resolveDir: fileURLToPath(new URL(".", import.meta.url)),
    contents: `export {binding, schema, client} from "./TypedWitness.PairCallArguments.claim.js"
export {protocolVersions, SdkError} from ${JSON.stringify(resolve(sdk, "index.js"))}
export {openCallHost, openResultCallHost, openResultTransactionHost, openTransactionHost} from ${JSON.stringify(resolve(sdk, "transaction-host.js"))}
`
  },
  alias: {
    "@noctium/sdk": resolve(sdk, "index.js"),
    "@noctium/sdk/transaction-host": resolve(sdk, "transaction-host.js")
  },
  plugins: [{
    name: "generated-pair-call-arguments",
    setup(builder) {
      builder.onResolve({filter: /^\.\/TypedWitness\.PairCallArguments\.claim\.js$/},
        () => ({path: generatedPath}))
    }
  }],
  bundle: true, platform: "neutral", format: "esm", target: "es2022", write: false
})
const {binding, schema, client, protocolVersions, SdkError,
  openCallHost, openResultCallHost, openResultTransactionHost, openTransactionHost} = await import(
  "data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"))

const address = "a".repeat(64)
const callId = "b".repeat(64)
const deploymentId = "c".repeat(64)
const transactionId = "d".repeat(64)
const metadata = {...protocolVersions, binding, contractAddress: address}
const receipt = attemptId => ({attemptId, transactionId, contractAddress: address,
  finalizedHeight: 14n, finalizedHash: "e".repeat(64), contractStateSha256: "f".repeat(64)})
const input = {
  public: {expected: 14n},
  private: {request: {amount: 7n, okay: true}},
  witnesses: {async pair({request}) { return {amount: request.amount * 2n, okay: request.okay} }}
}
const pairRequest = {attemptId: callId, requestId: "1", operation: "noctium.pair.v1", capability: "pair"}

function makeAttempt(attemptId, {result = {amount: "14"}, resultGetter, onSubmit, submits, closes} = {}) {
  const attempt = {
    attemptId,
    close() { if (closes) closes.attemptCloses++ },
    transaction: {async submit(options) {
      if (submits) submits.submits++
      if (onSubmit) return onSubmit(options)
      return receipt(attemptId)
    }}
  }
  if (resultGetter) Object.defineProperty(attempt, "result", {get: resultGetter, enumerable: true})
  else Object.defineProperty(attempt, "result", {value: result, enumerable: true})
  return attempt
}

function makeWorker({result, resultGetter, onSubmit, onOpen, onDeploy, counters = {}} = {}) {
  counters.opens ??= 0
  counters.deploys ??= 0
  counters.submits ??= 0
  counters.attemptCloses ??= 0
  counters.workerCloses ??= 0
  return {metadata, close() { counters.workerCloses++ },
    async openDeployment(args, options) {
      counters.deploys++
      onDeploy?.(args, options)
      return makeAttempt(deploymentId, {result, resultGetter, onSubmit, submits: counters, closes: counters})
    },
    async openCall(call, options) {
      counters.opens++
      onOpen?.(call, options)
      const encoded = await call.respond("pair", schema.witnesses.pair.args.encode({request: {amount: 7n, okay: true}}), pairRequest)
      assert.deepEqual(encoded, schema.witnesses.pair.reply.encode({amount: 14n, okay: true}))
      return makeAttempt(callId, {result, resultGetter, onSubmit, submits: counters, closes: counters})
    }}
}

function connected(host) { return client(host.host, ["transact"], host.transport) }

function openResult(worker = makeWorker()) {
  const opened = openResultCallHost({binding, result: schema.result}, worker, callId)
  return {opened, app: connected(opened)}
}

test("generated PairCallArguments named result decodes after a checked call receipt", async () => {
  const counters = {}
  const {opened, app} = openResult(makeWorker({counters}))
  const result = await app.submit(input)
  assert.deepEqual(result, {receipt: receipt(callId), result: {amount: 14n}})
  assert.equal(counters.opens, 1)
  assert.equal(counters.submits, 1)
  assert.equal(counters.attemptCloses, 1)
  await opened.close()
  assert.equal(counters.workerCloses, 1)
})

test("result codec identity mismatch fails before call dispatch", async () => {
  const counters = {}
  const worker = makeWorker({counters})
  const opened = openResultCallHost({binding, result: schema.result}, worker, callId)
  const wrongTransport = {...opened.transport, resultCodec: {encode: value => value, decode: value => value}}
  assert.throws(() => client(opened.host, ["transact"], wrongTransport), {code: "artifact_mismatch"})
  assert.equal(counters.opens, 0)
  await opened.close()
})

test("legacy unit call and deployment hosts still reject PairCallArguments before dispatch", async () => {
  const counters = {}
  const worker = makeWorker({counters})
  const call = openCallHost(binding, worker, callId)
  assert.throws(() => connected(call), {code: "artifact_mismatch"})
  const deploy = openTransactionHost(binding, worker)
  assert.throws(() => connected(deploy), {code: "artifact_mismatch"})
  assert.equal(counters.opens, 0)
  assert.equal(counters.deploys, 0)
  await call.close()
  await deploy.close()
})

test("fresh result transaction host keeps deployment receipt behavior and supports named calls", async () => {
  const counters = {}
  const worker = makeWorker({counters})
  const opened = openResultTransactionHost({binding, result: schema.result}, worker)
  const app = connected(opened)
  const deployed = await app.deploy({})
  assert.deepEqual(deployed, receipt(deploymentId))
  const submitted = await app.submit(input)
  assert.deepEqual(submitted, {receipt: receipt(callId), result: {amount: 14n}})
  assert.equal(counters.deploys, 1)
  assert.equal(counters.opens, 1)
  await opened.close()
})

test("result object and nested field accessors are rejected without invoking them", async () => {
  const counters = {}
  let objectReads = 0
  let opened = openResult(makeWorker({counters, resultGetter() { objectReads++; return {amount: "14"} }}))
  await assert.rejects(opened.app.submit(input), {code: "invalid_reply"})
  assert.equal(objectReads, 0)
  assert.equal(counters.submits, 0)
  assert.equal(counters.attemptCloses, 1)
  await opened.opened.close()

  const nestedCounters = {}
  let fieldReads = 0
  const nested = Object.defineProperty({}, "amount", {enumerable: true, get() { fieldReads++; return "14" }})
  opened = openResult(makeWorker({counters: nestedCounters, result: nested}))
  await assert.rejects(opened.app.submit(input), {code: "invalid_reply"})
  assert.equal(fieldReads, 0)
  assert.equal(nestedCounters.submits, 0)
  await opened.opened.close()
})

test("invalid wire result fails codec guards before native submission", async () => {
  const counters = {}
  const {opened, app} = openResult(makeWorker({counters, result: {amount: 14}}))
  await assert.rejects(app.submit(input), {code: "invalid_reply"})
  assert.equal(counters.submits, 0)
  await opened.close()
})

test("submission receives an owned result snapshot despite alias mutation", async () => {
  const counters = {}
  const wire = {amount: "14"}
  const {opened, app} = openResult(makeWorker({counters, result: wire, onSubmit() {
    wire.amount = "15"
    return receipt(callId)
  }}))
  const submitted = await app.submit(input)
  assert.equal(wire.amount, "15")
  assert.deepEqual(submitted.result, {amount: 14n})
  await opened.close()
})

test("native rejection exposes only the checked rejection and attempt identity", async () => {
  const counters = {}
  const {opened, app} = openResult(makeWorker({counters, onSubmit() { throw new SdkError("rejected", callId) }}))
  await assert.rejects(app.submit(input), {code: "rejected", attemptId: callId})
  assert.equal(counters.submits, 1)
  await opened.close()
})

test("cancellation before open and after open prevents submission", async () => {
  const preCounters = {}
  const pre = openResult(makeWorker({counters: preCounters}))
  await assert.rejects(pre.app.submit(input, {signal: AbortSignal.abort()}), {code: "cancelled"})
  assert.equal(preCounters.opens, 0)
  await pre.opened.close()

  const lateCounters = {}
  const controller = new AbortController()
  const late = openResult(makeWorker({counters: lateCounters, onOpen() { controller.abort() }}))
  await assert.rejects(late.app.submit(input, {signal: controller.signal}), {code: "cancelled"})
  assert.equal(lateCounters.opens, 1)
  assert.equal(lateCounters.submits, 0)
  assert.equal(lateCounters.attemptCloses, 1)
  await late.opened.close()
})
