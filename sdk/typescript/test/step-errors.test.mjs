import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {test} from "node:test"
import {noResult, protocolVersions, SdkError} from "../dist/index.js"
import {openRecoveryHost, openTransactionHost} from "../dist/transaction-host.js"
import {submitPreparedMaintenance, transact} from "../dist/transaction.js"
import {browserAttempt} from "../../web/transaction.mjs"

// Swift, Kotlin and Node check the same rows.
const {stepErrors, observedPhases, submittedPhases} = JSON.parse(readFileSync(new URL("../../bridge/refusals.json", import.meta.url)))
const [attemptId, transactionId, contractAddress, other] = ["a", "b", "c", "d"].map(c => c.repeat(64))
const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const identity = {profile, attemptId, contractAddress, event: "Call"}
const base = {abiVersion: 1, profile, busy: false}
const encode = value => new TextEncoder().encode(JSON.stringify(value))
const decode = bytes => JSON.parse(new TextDecoder().decode(bytes))
const done = phase => ({...base, ...identity, transactionId, status: "step_done", phase, durableAcknowledged: true})
const pending = {prepare: "Prepared", submit: "Submitted", restore: "Submitted", observe: "Submitted"}

// Rust names the attempt only once it holds one. Preparation still names the contract.
function failed(command, error, guaranteedPartApplied) {
  if (command === "observe")
    return {...done("Submitted"), status: "step_error", error, ...(guaranteedPartApplied !== undefined && {guaranteedPartApplied})}
  return {...base, status: "step_error", error, ...(command === "prepare" && {contractAddress})}
}
const expected = (command, refusal) => ({
  code: refusal ?? (command === "prepare" ? "invalid_reply" : "uncertain"),
  attemptId: command === "prepare" ? undefined : attemptId
})

function driver(command, status) {
  const calls = []
  return {...identity, calls, async checkpoint() {}, async wait() { assert.fail("waited after a settled step") },
    async step(name) { calls.push(name); return name === command ? status : done(pending[name]) }}
}
const run = (io, command) => command === "restore" ? transact(io, transactionId) : transact(io)

test("each shared step error reaches the application with its own code", async () => {
  assert.equal(stepErrors.filter(({refusal}) => refusal).length, 9)
  for (const {command, error, refusal, guaranteedPartApplied} of stepErrors) {
    const io = driver(command, failed(command, error, guaranteedPartApplied))
    await assert.rejects(run(io, command), thrown => {
      assert.ok(thrown instanceof SdkError)
      assert.deepEqual({code: thrown.code, attemptId: thrown.attemptId}, expected(command, refusal), error)
      // Only a partial failure says what took effect. Every other error has no such field.
      assert.equal(Object.hasOwn(thrown, "guaranteedPartApplied"), guaranteedPartApplied !== undefined, error)
      assert.equal(thrown.guaranteedPartApplied, guaranteedPartApplied, error)
      return true
    })
    // A settled attempt gets no further command, so nothing can send the call again.
    assert.equal(io.calls.at(-1), command)
  }
  for (const {error, refusal, guaranteedPartApplied} of
    stepErrors.filter(({command, refusal}) => command === "observe" && refusal)) {
    const observed = driver("observe", failed("observe", error, guaranteedPartApplied))
    await assert.rejects(transact(observed, transactionId), {code: refusal, attemptId})
    assert.deepEqual(observed.calls, ["restore", "observe"])
  }
  // A partial failure that does not say what took effect is a malformed status.
  for (const applied of [undefined, null, "true", 1])
    await assert.rejects(run(driver("observe", failed("observe", "noctium_client_FailedInPart", applied)), "observe"),
      expected("observe", null))
})

test("only a durable rejection ends submission", async () => {
  assert.equal(submittedPhases.length, 2)
  for (const {phase, durableAcknowledged, refusal} of submittedPhases) {
    const io = driver("submit", {...done(phase), durableAcknowledged})
    await assert.rejects(transact(io), expected("submit", refusal))
    assert.deepEqual(io.calls, ["prepare", "submit"])
  }
})

test("only a journaled terminal phase ends an observed attempt", async () => {
  for (const {phase, durableAcknowledged, refusal, guaranteedPartApplied} of observedPhases) {
    // An attempt that can still land is observed again. Stop at that wait.
    const io = {...driver("observe", {...done(phase), durableAcknowledged}), async wait() { throw new Error("waited") }}
    for (const result of [transact(io), transact(io, transactionId)])
      await assert.rejects(result, {code: refusal ?? "uncertain", attemptId,
        ...(guaranteedPartApplied !== undefined && {guaranteedPartApplied})}, phase)
    assert.equal(io.calls.filter(name => name === "submit").length, 1)
  }
})

test("a step error counts only from its own command and with a matching identity", async () => {
  const mapped = stepErrors.filter(({refusal}) => refusal)
  for (const {command, error, guaranteedPartApplied} of mapped) {
    for (const {command: wrong} of mapped) {
      if (wrong === command) continue
      await assert.rejects(run(driver(wrong, failed(wrong, error)), wrong), expected(wrong, null), `${error} in ${wrong}`)
    }
    const crossed = [{abiVersion: 2}, {profile: "other"}, {busy: true}, {contractAddress: other}, {status: "step_done"},
      {attemptId: other}, {transactionId: other}, ...(command === "observe" ? [{event: "Deploy"}] : [{transactionId}])]
    for (const change of crossed) {
      // A finished observation is an ordinary pending one.
      if (command === "observe" && change.status) continue
      await assert.rejects(run(driver(command, {...failed(command, error, guaranteedPartApplied), ...change}), command),
        expected(command, null), `${error} with ${JSON.stringify(change)}`)
    }
  }
  for (const error of ["constructor", "__proto__", undefined, 7])
    await assert.rejects(run(driver("observe", failed("observe", error)), "observe"), expected("observe", null))
})

test("a prepared maintenance attempt reports a missing record", async () => {
  const submit = (error, change) => submitPreparedMaintenance({...identity, event: "Maintain",
    async step(name) { assert.equal(name, "restore"); return {...failed("restore", error), ...change} }}, transactionId)
  await assert.rejects(submit("noctium_client_NoRecord"), {code: "no_record", attemptId})
  await assert.rejects(submit("noctium_client_NoRecord", {profile: "other"}), {code: "uncertain", attemptId})
  await assert.rejects(submit("noctium_client_Persistence"), {code: "uncertain", attemptId})
})

test("the browser adapter reports the shared step errors", async () => {
  for (const {command, error, refusal, guaranteedPartApplied} of stepErrors) {
    const load = {...base, status: "need_host", operation: "journal.load.v1", requestId: "1",
      capability: "store", schema: "native.trusted-record.v1", hasPrivateArguments: true}
    let request = command === "restore" ? load : undefined
    let status = command === "restore" ? undefined : done("Submitted")
    const replies = []
    const client = {
      command(name) { status = name === command ? failed(command, error, guaranteedPartApplied) : done(pending[name]) },
      poll: () => encode(request ?? status),
      request: () => request ? encode(request) : new Uint8Array(),
      privateRequest: () => new TextEncoder().encode(attemptId),
      recoveryContext: () => new Uint8Array(),
      complete(id, wire) {
        assert.equal(id, "1")
        replies.push(decode(wire))
        request = undefined
        status = failed(command, error)
      }
    }
    const attempt = browserAttempt({...identity, client, checkpoint() {}, approve: assert.fail, provider: assert.fail,
      journal: {reply: async () => ({kind: "absent"})}})
    const result = command === "restore" ? attempt.recover(transactionId) : attempt.submit()
    await assert.rejects(result, expected(command, refusal), error)
    assert.deepEqual(replies, command === "restore" ? [{kind: "absent"}] : [])
  }
})

const binding = {profile, contract: "Vault", entrypoint: "claim"}
const generated = {binding, result: noResult}
const metadata = {...protocolVersions, binding, contractAddress}

// Every distinct outcome of the table. A durable phase ends an attempt as an observed step does.
const outcomes = [...new Map([...stepErrors, ...observedPhases.map(row => ({command: "observe", ...row}))]
  .filter(({refusal}) => refusal)
  .map(row => [`${row.refusal} ${row.guaranteedPartApplied}`, row])).values()]
// Nothing took effect and nothing still can, so the application may submit again.
const repeatable = ["stale_state", "outside_time_to_dismiss", "chain_parameters_changed", "no_record", "rejected"]
const unresolved = ["included_elsewhere", "state_superseded", "failed_in_part", "reported_expired", "conflicted"]

test("a transaction host keeps each code and stops after a call that took effect or still can", async () => {
  assert.equal(outcomes.length, 11)
  assert.deepEqual(new Set(outcomes.map(({refusal}) => refusal)), new Set([...repeatable, ...unresolved]))
  for (const {command, refusal, guaranteedPartApplied} of outcomes) {
    let submissions = 0
    const worker = {metadata, close() {}, openCall: async () => assert.fail("no call"), openDeployment: async () => ({
      attemptId, result: null, close() {}, transaction: {async submit() { submissions++; throw new SdkError(refusal, other, guaranteedPartApplied) }}
    })}
    const {transport} = openTransactionHost(generated, worker)
    await assert.rejects(transport.deploy({}), {...expected(command, refusal),
      ...(guaranteedPartApplied !== undefined && {guaranteedPartApplied})})
    const again = unresolved.includes(refusal) ? {code: "unavailable_capability"} : expected(command, refusal)
    await assert.rejects(transport.deploy({}), again, `a second submission after ${refusal}`)
    assert.equal(submissions, unresolved.includes(refusal) ? 1 : 2)
  }
})

test("the public host preserves the exact intent refusal before submission", async () => {
  for (const code of ["missing_intent_sha256", "intent_sha256_mismatch"]) {
    const worker = {metadata, close() {}, openCall: assert.fail, openDeployment: async () => ({
      attemptId, close() {}, transaction: {async submit() { throw new SdkError(code) }}
    })}
    const {transport} = openTransactionHost(generated, worker)
    await assert.rejects(transport.deploy({}), {code, message: code, attemptId: undefined})
  }
})

test("a recovery host reports a missing record and each final outcome", async () => {
  for (const code of ["no_record", "rejected", ...unresolved]) {
    const worker = {metadata, attemptId, close() {}, openRecovery: async () => ({
      identity: {attemptId, transactionId, contractAddress, planSha256: other}, close() {}, readCell: assert.fail,
      transaction: {recover: async () => { throw new SdkError(code, attemptId, code === "failed_in_part" || undefined) }}
    })}
    const {transport} = openRecoveryHost({binding, state: {decode: assert.fail}}, worker)
    await assert.rejects(transport.recover(attemptId), {code, attemptId})
  }
})

test("a host refuses a partial failure that does not say what took effect", async () => {
  const worker = {metadata, close() {}, openCall: async () => assert.fail("no call"), openDeployment: async () => ({
    attemptId, result: null, close() {}, transaction: {async submit() { throw new SdkError("failed_in_part", attemptId) }}
  })}
  const {transport} = openTransactionHost(generated, worker)
  await assert.rejects(transport.deploy({}), {code: "uncertain", attemptId})
})
