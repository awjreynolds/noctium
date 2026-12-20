import assert from "node:assert/strict"
import {resolve} from "node:path"
import {test} from "node:test"
import {fileURLToPath} from "node:url"
import {build} from "esbuild"

const [, , bindingPath, ...extra] = process.argv
if (!bindingPath || extra.length)
  throw Error("expected a generated TypedWitness.PairWitness.claim TypeScript module")
const generatedPath = resolve(bindingPath)
const {outputFiles} = await build({
  stdin: {
    resolveDir: fileURLToPath(new URL(".", import.meta.url)),
    contents: 'export * from "./proof/pair.ts"\nexport {schema} from "./TypedWitness.PairWitness.claim.js"\nexport {protocolVersions, SdkError} from "../dist/index.js"'
  },
  alias: {
    "@noctium/sdk": fileURLToPath(new URL("../dist/index.js", import.meta.url)),
    "@noctium/sdk/transaction-host": fileURLToPath(new URL("../dist/transaction-host.js", import.meta.url))
  },
  plugins: [{
    name: "generated-pair",
    setup(build) {
      build.onResolve({filter: /^\.\/TypedWitness\.PairWitness\.claim\.js$/},
        () => ({path: generatedPath}))
    }
  }],
  bundle: true, platform: "neutral", format: "esm", target: "es2022", write: false
})
const {pairBinding, deployPair, submitPair, recoverPair, schema, protocolVersions, SdkError} =
  await import("data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"))

const address = "a".repeat(64)
const id = number => number.toString(16).padStart(64, "0")
const metadata = {...protocolVersions, binding: pairBinding, contractAddress: address}
const receipt = number => ({
  attemptId: id(number), transactionId: id(number + 10), contractAddress: address,
  finalizedHeight: BigInt(number), finalizedHash: id(number + 20), contractStateSha256: id(number + 30)
})
const deployment = receipt(1)
const pairRequest = {operation: "noctium.pair.v1", capability: "pair"}
const noop = () => {}

function deploymentWorker({close = noop} = {}) {
  return {metadata, close,
    async openDeployment(args) {
      assert.deepEqual(args, schema.constructor.encode({}))
      return {attemptId: deployment.attemptId, close, transaction: {async submit() { return deployment }}}
    },
    openCall() { assert.fail("unexpected call during deployment") }
  }
}

function callWorker(number, {close = noop, argument = {amount: 7n, okay: true}, request = {},
    omitPair = false, duplicatePair = false, acknowledge = false} = {}) {
  return {metadata, close,
    async openCall(call) {
      assert.deepEqual(call.public, schema.public.encode({expected: 14n}))
      assert.deepEqual(call.private, schema.private.encode({request: {amount: 7n, okay: true}}))
      const attemptId = id(number)
      const encodedArgs = schema.witnesses.pair.args.encode({request: argument})
      const invocation = {...pairRequest, attemptId, requestId: "1", ...request}
      if (!omitPair) {
        const output = await call.respond("pair", encodedArgs, invocation)
        assert.deepEqual(output, schema.witnesses.pair.reply.encode({amount: 14n, okay: true}))
        if (duplicatePair) await call.respond("pair", encodedArgs, {...invocation, requestId: "2"})
      }
      return {attemptId, result: null, close, transaction: {
        async submit() {
          if (acknowledge) return receipt(number)
          throw new SdkError("uncertain", attemptId)
        }
      }}
    }
  }
}

function restoreWorker(response, total, {close = noop, reads = []} = {}) {
  return {metadata, attemptId: response.attemptId, close,
    async openRecovery(attemptId) {
      const planSha256 = id(99)
      assert.equal(attemptId, response.attemptId)
      return {identity: {attemptId, contractAddress: address, transactionId: response.transactionId, planSha256},
        close,
        transaction: {async recover(transactionId) {
          assert.equal(transactionId, response.transactionId)
          return response
        }},
        readCell(request) {
          assert.deepEqual(request, {abiVersion: 1, name: "total", keys: [], planSha256,
            stateSha256: response.contractStateSha256})
          reads.push(request.name)
          return {abiVersion: 1, kind: "cell", value: String(total)}
        }
      }
    }
  }
}

test("deploys and submits one checked pair witness before recovering finalized total", async () => {
  let closes = 0
  const close = () => closes++
  assert.deepEqual(await deployPair(deploymentWorker({close})), deployment)
  assert.equal(await submitPair(callWorker(2, {close}), id(2)), undefined)
  const recoveredReceipt = receipt(2)
  const reads = []
  const recovered = await recoverPair(restoreWorker(recoveredReceipt, 14n, {close, reads}), deployment)
  assert.deepEqual(recovered, {receipt: recoveredReceipt, total: 14n})
  assert.deepEqual(reads, ["total"])
  assert.equal(closes, 6)
})

test("rejects a changed pair witness argument", async () => {
  await assert.rejects(submitPair(callWorker(2, {argument: {amount: 8n, okay: true}}), id(2)),
    {code: "provider_failed"})
})

test("rejects an out-of-range pair callback request id", async () => {
  await assert.rejects(submitPair(callWorker(2, {request: {requestId: "18446744073709551616"}}), id(2)),
    {code: "provider_failed"})
})

test("rejects a pair callback for another attempt", async () => {
  await assert.rejects(submitPair(callWorker(2, {request: {attemptId: id(9)}}), id(2)),
    {code: "provider_failed"})
})

test("rejects a reused pair callback", async () => {
  await assert.rejects(submitPair(callWorker(2, {duplicatePair: true}), id(2)),
    {code: "provider_failed"})
})

test("rejects a missing pair callback after an uncertain submission", async () => {
  await assert.rejects(submitPair(callWorker(2, {omitPair: true}), id(2)), /missing PairWitness callback/)
})

test("rejects an acknowledged pair submission", async () => {
  await assert.rejects(submitPair(callWorker(2, {acknowledge: true}), id(2)),
    /PairWitness submission unexpectedly acknowledged/)
})

test("rejects a stale finalized pair receipt", async () => {
  const stale = {...receipt(2), finalizedHeight: deployment.finalizedHeight}
  await assert.rejects(recoverPair(restoreWorker(stale, 14n), deployment),
    /wrong finalized PairWitness receipt/)
})

test("rejects the wrong finalized total", async () => {
  await assert.rejects(recoverPair(restoreWorker(receipt(2), 13n), deployment),
    /wrong finalized PairWitness total/)
})
