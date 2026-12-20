import { test } from "node:test"
import assert from "node:assert/strict"
import { SdkError } from "../dist/index.js"
import { submitPreparedMaintenance, transactions } from "../dist/transaction.js"

const attemptId = "a".repeat(64)
const transactionId = "b".repeat(64)
const contractAddress = "c".repeat(64)
const otherId = "d".repeat(64)
const profile = "midnight-ledger-9-zkir-3.2.1"
const event = "Maintain"
const identity = {profile, attemptId, contractAddress, event}
const uncertain = {code: "uncertain", attemptId, message: "uncertain"}

function preparedDriver(patches = {}) {
  const calls = []
  return {
    ...identity, calls,
    async step(command) {
      calls.push(command)
      assert.ok(command === "restore" || command === "submit")
      return {...identity, transactionId, abiVersion: 1, status: "step_done", busy: false,
        phase: command === "restore" ? "Prepared" : "Submitted", durableAcknowledged: true,
        ...patches[command]}
    }
  }
}

test("prepared maintenance restores and submits once, returning only its durable identity", async () => {
  const driver = preparedDriver()
  const result = await submitPreparedMaintenance(driver, transactionId)
  assert.deepEqual(driver.calls, ["restore", "submit"])
  assert.deepEqual(result, {attemptId, transactionId, contractAddress})
  assert.ok(Object.isFrozen(result))
})

test("prepared maintenance requires canonical driver and checkpoint identities before restore", async () => {
  for (const checkpoint of [undefined, null, 0, "", transactionId.toUpperCase(), transactionId.slice(1),
    {toString: () => transactionId}]) {
    const driver = preparedDriver()
    await assert.rejects(submitPreparedMaintenance(driver, checkpoint), {code: "invalid_reply"})
    assert.deepEqual(driver.calls, [])
  }
  for (const patch of [{attemptId: ""}, {contractAddress: "wrong"}, {profile: ""}, {profile: 1},
    {event: "Call"}, {event: "Deploy"}]) {
    const driver = {...preparedDriver(), ...patch}
    await assert.rejects(submitPreparedMaintenance(driver, transactionId), {code: "invalid_reply"})
    assert.deepEqual(driver.calls, [])
  }
})

test("prepared maintenance refuses crossed or incomplete native statuses before and after dispatch", async () => {
  const malformed = [{profile: "wrong"}, {attemptId: otherId}, {transactionId: otherId},
    {contractAddress: otherId}, {event: "Call"}, {abiVersion: 2}, {status: "step_error"},
    {busy: true}, {busy: undefined}, {durableAcknowledged: false}, {durableAcknowledged: "true"},
    {durableAcknowledged: undefined}, {receipt: {transactionId}}]
  for (const command of ["restore", "submit"]) {
    const expectedCalls = command === "restore" ? ["restore"] : ["restore", "submit"]
    for (const patch of malformed) {
      const driver = preparedDriver({[command]: patch})
      await assert.rejects(submitPreparedMaintenance(driver, transactionId), uncertain,
        `${command} with ${Object.keys(patch)[0]}`)
      assert.deepEqual(driver.calls, expectedCalls)
    }
  }
})

test("prepared maintenance accepts only the prebroadcast restore phase", async () => {
  for (const phase of ["Submitted", "Uncertain", "AwaitingCas", "Committed", "Rejected", "Cancelled"]) {
    const driver = preparedDriver({restore: {phase}})
    await assert.rejects(submitPreparedMaintenance(driver, transactionId), uncertain)
    assert.deepEqual(driver.calls, ["restore"])
  }
})

test("prepared maintenance never retries an ambiguous dispatch", async () => {
  for (const phase of ["Uncertain", "Prepared", "Conflicted", "AwaitingCas", "Committed"]) {
    const driver = preparedDriver({submit: {phase}})
    await assert.rejects(submitPreparedMaintenance(driver, transactionId), uncertain)
    assert.deepEqual(driver.calls, ["restore", "submit"])
  }
  const driver = preparedDriver()
  const step = driver.step
  driver.step = async command => {
    const result = await step(command)
    if (command === "submit") throw new SdkError("rejected", otherId)
    return result
  }
  await assert.rejects(submitPreparedMaintenance(driver, transactionId), uncertain)
  assert.deepEqual(driver.calls, ["restore", "submit"])
})

test("prepared maintenance reports a rejection only with the correlated durable status", async () => {
  const driver = preparedDriver({submit: {phase: "Rejected"}})
  const incomplete = preparedDriver({submit: {phase: "Rejected", durableAcknowledged: false}})
  await assert.rejects(submitPreparedMaintenance(driver, transactionId), {code: "rejected", attemptId})
  await assert.rejects(submitPreparedMaintenance(incomplete, transactionId), uncertain)
  assert.deepEqual(driver.calls, ["restore", "submit"])
  assert.deepEqual(incomplete.calls, ["restore", "submit"])
})

test("ordinary maintenance recovery keeps a prepared attempt out of the submit path", async () => {
  const driver = preparedDriver()
  const recovery = transactions(driver)
  assert.deepEqual(Object.keys(recovery), ["recover"])
  await assert.rejects(recovery.recover(transactionId), uncertain)
  assert.deepEqual(driver.calls, ["restore"])
})
