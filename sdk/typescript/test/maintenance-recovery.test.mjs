import assert from "node:assert/strict"
import { test } from "node:test"
import { protocolVersions } from "../dist/index.js"
import { transact, transactions } from "../dist/transaction.js"

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const contractAddress = "c".repeat(64)
const event = "Maintain"
const blockHash = "d".repeat(64)
const contractStateSha256 = "e".repeat(64)
const expectedReceipt = {
  attemptId, contractAddress, transactionId, finalizedHeight: 3n, finalizedHash: blockHash, contractStateSha256
}
const receipt = {
  contractAddress, transactionId, event, height: "3", blockHash, finalizedHeight: "4",
  finalizedHash: "f".repeat(64), contractStateSha256
}
const phases = {restore: "Uncertain", observe: "AwaitingCas", commit: "Committed"}

function maintenanceDriver(overrides = {}) {
  const calls = []
  return {
    calls, profile, attemptId, event, contractAddress,
    async checkpoint() { calls.push("checkpoint") },
    async wait() { calls.push("wait"); assert.fail("unexpected poll") },
    async step(command) {
      calls.push(command)
      assert.ok(Object.hasOwn(phases, command), `unexpected command: ${command}`)
      return {
        abiVersion: protocolVersions.abiVersion, status: "step_done", phase: phases[command],
        profile, attemptId, transactionId, contractAddress, event, durableAcknowledged: true,
        ...(command !== "restore" && {receipt}),
        ...(command === "commit" && {privateCommitted: true, privateAcknowledged: true}),
        ...overrides[command]
      }
    }
  }
}

test("maintenance recovery observes and commits the original transaction", async () => {
  const driver = maintenanceDriver()
  const progress = []
  const result = await transactions(driver).recover(transactionId, {
    onProgress: ({phase}) => { progress.push(phase) }
  })
  assert.deepEqual(result, expectedReceipt)
  assert.deepEqual(driver.calls, ["restore", "observe", "commit"])
  assert.deepEqual(progress, ["Accepted", "Committed"])
})

test("maintenance exposes recovery only and rejects untyped fresh attempts before dispatch", async () => {
  const driver = maintenanceDriver()
  const recovery = transactions(driver)
  assert.deepEqual(Object.keys(recovery), ["recover"])
  await assert.rejects(transact(driver), {code: "invalid_reply"})
  await assert.rejects(recovery.recover(undefined), {code: "invalid_reply"})
  assert.deepEqual(driver.calls, [])
})

test("maintenance recovery rejects a crossed restore identity", async () => {
  for (const restore of [{event: "Call"}, {attemptId: transactionId},
    {transactionId: attemptId}, {contractAddress: attemptId}, {profile: "other"}]) {
    const driver = maintenanceDriver({restore})
    await assert.rejects(transactions(driver).recover(transactionId), {code: "uncertain", attemptId})
    assert.deepEqual(driver.calls, ["restore"])
  }
})

test("maintenance recovery rejects a crossed observation before committing", async () => {
  for (const observe of [{event: "Deploy"}, {receipt: {...receipt, event: "Call"}},
    {receipt: {...receipt, transactionId: attemptId}}]) {
    const driver = maintenanceDriver({observe})
    await assert.rejects(transactions(driver).recover(transactionId), {code: "uncertain", attemptId})
    assert.deepEqual(driver.calls, ["restore", "observe"])
  }
})
