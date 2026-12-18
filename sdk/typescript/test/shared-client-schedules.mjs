// Exercise the exact bundled client with the two replay transport schedules.
import assert from "node:assert/strict"
import {resolve} from "node:path"
import {pathToFileURL} from "node:url"

const web = pathToFileURL(resolve(process.argv[2], "web") + "/")
const {runFresh} = await import(new URL("app.js", web))
const {recoverClaim} = await import(new URL("recover.js", web))

const attemptId = "1".repeat(64)
const transactionId = "2".repeat(64)
const contractAddress = "3".repeat(64)
const planSha256 = "4".repeat(64)
const receipt = {
  attemptId, transactionId, contractAddress, finalizedHeight: 8n,
  finalizedHash: "5".repeat(64), contractStateSha256: "6".repeat(64)
}
const deployment = {
  ...receipt, attemptId: "7".repeat(64), transactionId: "8".repeat(64),
  finalizedHeight: 5n, finalizedHash: "9".repeat(64), contractStateSha256: "a".repeat(64)
}

const witnessNames = ["cache", "cache", "lookup", "cache", "lookup"]
async function replay({prepareBeforeDeploy, dropAck}) {
  const phases = []
  const values = []
  async function prove(input) {
    phases.push("prove")
    assert.deepEqual(input.public, {expected: "14"})
    assert.deepEqual(input.private, {seed: "7"})
    for (const [slot, name] of witnessNames.entries()) {
      const lookup = name === "lookup"
      values.push(await input.respond(name, lookup ? {seed: "7"} : {}, {
        attemptId, requestId: String(slot),
        operation: lookup ? "noctium.lookup.v1" : "private_state.read.v1",
        capability: lookup ? "lookup" : "private"
      }))
    }
    return {publicIntent: Uint8Array.of(1), result: null}
  }

  const fresh = await runFresh(async prepare => {
    if (prepareBeforeDeploy) await prepare({prove})
    return {
      async deploy(args) {
        phases.push("deploy")
        assert.deepEqual(args, {})
        return deployment
      },
      async submit(input) {
        assert.deepEqual(input.public, {expected: "14"})
        assert.deepEqual(input.private, {seed: "7"})
        if (!prepareBeforeDeploy) await prove(input)
        phases.push("submit")
        if (dropAck) throw Object.assign(new Error("uncertain"), {code: "uncertain", attemptId})
        return {receipt, result: null}
      }
    }
  }, attemptId, dropAck)
  assert.deepEqual(phases, prepareBeforeDeploy ? ["prove", "deploy", "submit"] : ["deploy", "prove", "submit"])
  assert.deepEqual(fresh, {deployment, calls: witnessNames, receipt: dropAck ? undefined : receipt})
  assert.deepEqual(values, ["1", "1", "14", "1", "14"])

  const reads = []
  let recoveryRequests = 0
  const recovered = await recoverClaim({
    attemptId, transactionId, contractAddress, planSha256,
    async recover(id) {
      assert.equal(id, transactionId)
      recoveryRequests++
      return receipt
    },
    readCell(request) {
      reads.push(request)
      return {abiVersion: 1, kind: "cell", value: "14"}
    }
  })
  assert.equal(recoveryRequests, 1)
  assert.deepEqual(recovered, receipt)
  assert.deepEqual(reads, [{
    abiVersion: 1, name: "total", keys: [], planSha256, stateSha256: receipt.contractStateSha256
  }])
  return {fresh, recovered, values, reads}
}

for (const dropAck of [false, true]) {
  const early = await replay({prepareBeforeDeploy: true, dropAck})
  const late = await replay({prepareBeforeDeploy: false, dropAck})
  assert.deepEqual(early, late)
}
console.log("Shared app and recovery agree across both proof schedules and acknowledgement modes")

// A lost acknowledgement is the only failure the app treats as recoverable.
for (const prepareBeforeDeploy of [true, false]) {
  for (const [code, duringProof] of [
    ["signing_refused", false], ["cancelled", false],
    ["invalid_reply", true], ["artifact_mismatch", true]
  ]) {
    const failure = Object.assign(new Error(code), {code, attemptId})
    const phases = []
    const prover = {
      async prove() {
        phases.push("prove")
        if (duringProof) throw failure
        return {publicIntent: Uint8Array.of(1), result: null}
      }
    }
    await assert.rejects(runFresh(async prepare => {
      if (prepareBeforeDeploy) await prepare(prover)
      return {
        async deploy() {
          phases.push("deploy")
          return deployment
        },
        async submit(input) {
          if (!prepareBeforeDeploy) await prover.prove(input)
          phases.push("submit")
          throw failure
        }
      }
    }, attemptId, true), error => error === failure)
    const expected = prepareBeforeDeploy ? ["prove", "deploy", "submit"] : ["deploy", "prove", "submit"]
    assert.deepEqual(phases, duringProof ? expected.slice(0, expected.indexOf("prove") + 1) : expected)
  }
}
console.log("Shared app propagates wallet and proof refusals under both schedules")
