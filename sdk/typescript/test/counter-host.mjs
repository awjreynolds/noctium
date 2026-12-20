import assert from "node:assert/strict"
import {resolve} from "node:path"
import {test} from "node:test"
import {fileURLToPath} from "node:url"
import {build} from "esbuild"

const [, , bindingPath, variant, ...extra] = process.argv
if (!bindingPath || (variant !== undefined && variant !== "--spent-map") || extra.length)
  throw Error("expected a generated PrivateStateCounter.advance TypeScript module and optional --spent-map")
const generatedPath = resolve(bindingPath)
const mapEnabled = variant === "--spent-map"
const {outputFiles} = await build({
  stdin: {
    resolveDir: fileURLToPath(new URL(".", import.meta.url)),
    contents: 'export * from "./proof/counter.ts"\nexport {protocolVersions, SdkError} from "../dist/index.js"'
  },
  alias: {
    "@noctium/sdk": fileURLToPath(new URL("../dist/index.js", import.meta.url)),
    "@noctium/sdk/transaction-host": fileURLToPath(new URL("../dist/transaction-host.js", import.meta.url))
  },
  plugins: [{
    name: "generated-counter",
    setup(build) {
      build.onResolve({filter: /^\.\/NoctiumExamples\.PrivateStateCounter\.advance\.js$/},
        () => ({path: generatedPath}))
    }
  }],
  bundle: true, platform: "neutral", format: "esm", target: "es2022", write: false
})
const {counterBinding, counterReadName, deployCounter, submitCounter, recoverCounter, protocolVersions, SdkError} =
  await import("data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"))

const address = "a".repeat(64)
const id = number => number.toString(16).padStart(64, "0")
const metadata = {...protocolVersions, binding: counterBinding, contractAddress: address}
const receipt = number => ({
  attemptId: id(number), transactionId: id(number + 10), contractAddress: address,
  finalizedHeight: BigInt(number), finalizedHash: id(number + 20), contractStateSha256: id(number + 30)
})
const deployment = receipt(1)
const read = {operation: "private_state.read.v1", capability: "private_state:NoctiumExamples.Wallet"}
const next = {operation: "noctium.witness.NoctiumExamples.nextValue.v1", capability: "NoctiumExamples.nextValue"}
const noop = () => {}

function callWorker(number, {close = noop, previous, request, omitNext = false, acknowledge = false} = {}) {
  return {metadata, close,
    async openCall(call) {
      assert.deepEqual(call.public, {expected: String(number - 1)})
      assert.deepEqual(call.private, {})
      const attemptId = id(number)
      const saved = await call.respond(counterReadName, {}, {...read, attemptId, requestId: "1"})
      if (!omitNext) {
        const input = previous ?? saved
        const output = await call.respond(next.capability, {previous: input},
          {...next, attemptId, requestId: "2", ...request})
        assert.equal(output, String(BigInt(input) + 1n))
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

function restoreWorker(response, count, {close = noop, mapReads = [], mapAvailable = mapEnabled,
    spent = key => key > 0n && key <= count ? true : undefined} = {}) {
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
          assert.deepEqual(request, {abiVersion: 1, name: "count", keys: [], planSha256,
            stateSha256: response.contractStateSha256})
          return {kind: "cell", abiVersion: 1, value: count.toString()}
        },
        ...(mapAvailable && {readMap(request) {
          const key = BigInt(request.key)
          assert.deepEqual(request, {abiVersion: 1, name: "spent", keys: [], key: String(key), planSha256,
            stateSha256: response.contractStateSha256})
          mapReads.push(key)
          const value = spent(key)
          return {abiVersion: 1, kind: "mapLookup", found: value !== undefined, value: value ?? null}
        }})
      }
    }
  }
}

test("deploys and recovers two advances with sequential counter values", async () => {
  let closes = 0
  const close = () => closes++
  let previous = await deployCounter({metadata, close,
    async openDeployment(args) {
      assert.deepEqual(args, {})
      return {attemptId: deployment.attemptId, close, transaction: {async submit() { return deployment }}}
    },
    openCall() { assert.fail("unexpected call") }
  })
  assert.deepEqual(previous, deployment)
  let saved = 0n
  for (const number of [2, 3]) {
    await submitCounter(callWorker(number, {close}), id(number), saved, () => saved)
    const mapReads = []
    const recovered = await recoverCounter(restoreWorker(receipt(number), BigInt(number - 1), {close, mapReads}),
      previous, saved + 1n, mapEnabled)
    assert.deepEqual(mapReads, mapEnabled ? [1n, 2n, 0n] : [])
    previous = recovered.receipt
    saved = recovered.count
  }
  assert.equal(closes, 10)
  assert.equal(saved, 2n)
})

test("rejects a read from the wrong wallet revision", async () => {
  // Supply the correct nextValue argument independently to isolate the private-read check.
  await assert.rejects(submitCounter(callWorker(2, {previous: "0"}), id(2), 0n, () => 1n),
    {code: "provider_failed"})
})

test("rejects a changed nextValue argument", async () => {
  await assert.rejects(submitCounter(callWorker(2, {previous: "22"}), id(2), 0n, () => 0n),
    {code: "provider_failed"})
})

test("rejects a nextValue callback for the wrong attempt", async () => {
  await assert.rejects(submitCounter(callWorker(2, {request: {attemptId: id(9)}}), id(2), 0n, () => 0n),
    {code: "provider_failed"})
})

test("rejects reused correlation IDs", async () => {
  await assert.rejects(submitCounter(callWorker(2, {request: {requestId: "1"}}), id(2), 0n, () => 0n),
    {code: "provider_failed"})
})

test("rejects a skipped nextValue callback after a dropped acknowledgement", async () => {
  await assert.rejects(submitCounter(callWorker(2, {omitNext: true}), id(2), 0n, () => 0n),
    /missing counter callbacks/)
})

test("rejects a delivered acknowledgement", async () => {
  await assert.rejects(submitCounter(callWorker(2, {acknowledge: true}), id(2), 0n, () => 0n),
    /unexpectedly acknowledged/)
})

test("rejects a stale finalized public count", async () => {
  await assert.rejects(recoverCounter(restoreWorker(receipt(2), 0n), deployment, 1n, mapEnabled),
    /wrong finalized count/)
})

test("rejects a stale finalized state digest", async () => {
  const stale = {...receipt(2), contractStateSha256: deployment.contractStateSha256}
  await assert.rejects(recoverCounter(restoreWorker(stale, 1n), deployment, 1n, mapEnabled),
    /wrong finalized counter receipt/)
})

test("rejects a generated counter binding for the wrong map configuration", async () => {
  await assert.rejects(recoverCounter(restoreWorker(receipt(2), 1n), deployment, 1n, !mapEnabled),
    /counter binding does not match map configuration/)
})

if (mapEnabled) {
  test("requires the finalized map lookup adapter", async () => {
    await assert.rejects(recoverCounter(restoreWorker(receipt(2), 1n, {mapAvailable: false}), deployment, 1n, true),
      {code: "unavailable_capability"})
  })

  test("rejects a false value at the first spent key", async () => {
    const spent = key => key === 1n ? false : undefined
    await assert.rejects(recoverCounter(restoreWorker(receipt(2), 1n, {spent}), deployment, 1n, true),
      /wrong finalized spent entry for key 1/)
  })

  test("rejects the second spent key appearing before the second advance", async () => {
    const spent = key => key === 1n || key === 2n ? true : undefined
    await assert.rejects(recoverCounter(restoreWorker(receipt(2), 1n, {spent}), deployment, 1n, true),
      /wrong finalized spent entry for key 2/)
  })

  test("rejects a missing second spent key after the second advance", async () => {
    const spent = key => key === 1n ? true : undefined
    await assert.rejects(recoverCounter(restoreWorker(receipt(3), 2n, {spent}), receipt(2), 2n, true),
      /wrong finalized spent entry for key 2/)
  })

  test("rejects a present false value at the unspent key", async () => {
    const spent = key => key === 1n ? true : key === 0n ? false : undefined
    await assert.rejects(recoverCounter(restoreWorker(receipt(2), 1n, {spent}), deployment, 1n, true),
      /wrong finalized spent entry for key 0/)
  })
}
