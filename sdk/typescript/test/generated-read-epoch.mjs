// Bundle the emitted binding and recovery transport together so the read
// result and its authorization guard stay in the same SDK module instance.
import assert from "node:assert/strict"
import {resolve} from "node:path"
import {build} from "esbuild"

const work = resolve(process.argv[2])
const {outputFiles} = await build({
  absWorkingDir: work,
  stdin: {resolveDir: work, contents: `
    export {binding, client, schema} from "./TypedWitness.ScalarWitness.claim.ts"
    export {protocolVersions, recoveryTransport} from "@noctium/sdk"
  `},
  bundle: true, platform: "neutral", format: "esm", target: "es2022", write: false
})
const url = "data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64")
const {binding, client, schema, protocolVersions, recoveryTransport} = await import(url)

const capabilities = ["recover", "read"]
const host = {...protocolVersions, binding, capabilities}
const attemptId = "1".repeat(64)
const transactionId = "2".repeat(64)
const contractAddress = "3".repeat(64)
const planSha256 = "4".repeat(64)
const receipt = {attemptId, transactionId, contractAddress, finalizedHeight: 8n,
  finalizedHash: "5".repeat(64), contractStateSha256: "6".repeat(64)}
const request = {abiVersion: 1, name: "total", keys: [], planSha256,
  stateSha256: receipt.contractStateSha256}

for (const interruption of ["recover", "abort"]) {
  const controller = new AbortController()
  const nextReceipt = Promise.withResolvers()
  const reads = []
  let recoveries = 0
  let retry
  let interrupt = true
  const app = client(host, capabilities, recoveryTransport(schema.state, {
    attemptId, transactionId, contractAddress, planSha256,
    async recover(id) {
      assert.equal(id, transactionId)
      recoveries++
      return recoveries === 1 ? receipt : nextReceipt.promise
    },
    readCell(input) {
      reads.push(input)
      if (interrupt) {
        queueMicrotask(() => {
          if (interruption === "recover") retry = app.recover(attemptId)
          else controller.abort()
        })
      }
      return {abiVersion: 1, kind: "cell", value: "14"}
    }
  }))
  assert.deepEqual(await app.recover(attemptId), receipt)

  const code = interruption === "recover" ? "unavailable_capability" : "cancelled"
  await assert.rejects(app.read({signal: controller.signal}), {code})
  assert.deepEqual(reads, [request])
  if (interruption === "recover") {
    assert.equal(recoveries, 2)
    assert.ok(retry)
    await assert.rejects(app.read(), {code: "unavailable_capability"})
    assert.deepEqual(reads, [request])
    nextReceipt.resolve(receipt)
    assert.deepEqual(await retry, receipt)
  } else {
    assert.equal(recoveries, 1)
  }

  interrupt = false
  assert.deepEqual(await app.read(), {total: 14n})
  assert.deepEqual(reads, [request, request])
}
console.log("Emitted ScalarWitness binding refused revoked and cancelled reads")
