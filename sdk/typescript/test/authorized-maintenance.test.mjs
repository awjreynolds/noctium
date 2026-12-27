import { test } from "node:test"
import assert from "node:assert/strict"
import { approvals, maintenanceProposal, transactions } from "../dist/transaction.js"

const profile = "midnight-ledger-10-zkir-4.0.0-rc.2"
const [attemptId, transactionId, contractAddress, other] = ["a", "b", "c", "d"].map(c => c.repeat(64))
const lock = {kind: "lock"}
const replace = {kind: "replaceVerifier", operation: "updateValue"}
const change = {operation: "updateValue", priorVerifierSha256: "1".repeat(64), nextVerifierSha256: "2".repeat(64)}
const reply = (action = replace) => ({
  abiVersion: 1, profile, contractAddress, counter: 0, ttl: "1800", authorityKeyHex: "0a0b",
  currentStateSha256: "3".repeat(64), expectedStateSha256: "4".repeat(64),
  verifierChanges: action.kind === "lock" ? [] : [change], locksContract: action.kind === "lock",
  signingBytesHex: "00ff10", signingBytesSha256: "5".repeat(64)
})
const checked = (data, action = replace) => maintenanceProposal(data, {profile, contractAddress, action, ttl: 1800n})

test("a proposal gives the owner frozen facts and the exact bytes to sign", () => {
  for (const action of [replace, lock]) {
    const proposal = checked(reply(action), action)
    assert.deepEqual([...proposal.signingBytes], [0, 255, 16])
    assert.deepEqual(proposal.action, action)
    assert.deepEqual(proposal.verifierChanges, action === lock ? [] : [change])
    assert.equal(proposal.ttl, 1800n)
    assert.equal(proposal.locksContract, action === lock)
    assert.notEqual(proposal.action, action)
    for (const value of [proposal, proposal.action, proposal.verifierChanges, ...proposal.verifierChanges])
      assert.ok(Object.isFrozen(value))
  }
})

test("a proposal for another contract, action, TTL or malformed value never reaches the owner", () => {
  const changes = [
    {abiVersion: 2}, {profile: "wrong"}, {contractAddress: other}, {ttl: "1801"}, {ttl: 1800},
    {counter: -1}, {counter: 0.5}, {counter: "0"}, {counter: 0xffffffff}, {authorityKeyHex: ""},
    {signingBytesHex: "0"}, {signingBytesHex: "0G"}, {signingBytesHex: ""}, {signingBytesSha256: "5"},
    {expectedStateSha256: "4"}, {verifierChanges: [{...change, nextVerifierSha256: "2"}]},
    {currentStateSha256: "3"}, {expectedStateSha256: "3".repeat(64)}, {locksContract: true}, {extra: 1},
    {verifierChanges: []}, {verifierChanges: [change, change]}, {verifierChanges: {length: 1}},
    {verifierChanges: [{...change, operation: "readValue"}]}, {verifierChanges: [{...change, extra: 1}]},
    {verifierChanges: [{...change, priorVerifierSha256: null}]},
    {verifierChanges: [{...change, nextVerifierSha256: change.priorVerifierSha256}]}
  ]
  for (const patch of changes)
    assert.throws(() => checked({...reply(), ...patch}), {code: "invalid_reply"}, JSON.stringify(patch))
  for (const patch of [{locksContract: false}, {verifierChanges: [change]}])
    assert.throws(() => checked({...reply(lock), ...patch}, lock), {code: "invalid_reply"})
  assert.throws(() => checked(reply(lock)), {code: "invalid_reply"})
  assert.throws(() => checked(null), {code: "invalid_reply"})
})

// Return one value per read, then keep the last.
const changing = (fixed, name, values) => Object.defineProperty({...fixed}, name,
  {enumerable: true, get: () => values.length > 1 ? values.shift() : values[0]})

test("the owner sees the action that was checked, even when the caller's object changes", () => {
  const early = maintenanceProposal(reply(lock), {profile, contractAddress, ttl: 1800n,
    action: changing({}, "kind", ["lock", "replaceVerifier"])})
  assert.deepEqual(early.action, lock)
  assert.equal(early.locksContract, true)
  const renamed = checked(reply(), changing({kind: "replaceVerifier"}, "operation", ["updateValue", "readValue"]))
  assert.deepEqual(renamed.action, replace)

  const live = {...replace}
  const proposal = checked(reply(), live)
  live.kind = "lock"
  live.operation = "readValue"
  assert.deepEqual(proposal.action, replace)
})

test("an action must have exactly the fields of its kind", () => {
  for (const action of [{...lock, operation: "updateValue"}, {...lock, note: "routine"}, {...lock, [Symbol("a")]: 1},
    {...lock, toJSON: () => replace}, Object.create(lock), Object.assign([], lock), null, undefined, "lock", {}])
    assert.throws(() => checked(reply(lock), action), {code: "invalid_reply"})
  for (const action of [{...replace, note: "routine"}, {...replace, toJSON: () => replace}, {kind: "replaceVerifier"},
    {...replace, operation: ""}, {...replace, operation: {toString: () => "updateValue"}}])
    assert.throws(() => checked(reply(), action), {code: "invalid_reply"})
})

test("proposal facts are read once and must be plain values", () => {
  const facts = {profile, contractAddress, action: replace, ttl: 1800n}
  for (const [name, wrong] of [["profile", "other"], ["contractAddress", other], ["ttl", 9n]]) {
    const proposal = maintenanceProposal(reply(), changing(facts, name, [facts[name], wrong]))
    assert.equal(proposal[name], facts[name])
  }
  assert.throws(() => maintenanceProposal(reply(), {...facts, ttl: {toString: () => "1800"}}), {code: "invalid_reply"})
  assert.throws(() => maintenanceProposal(reply(), {...facts, ttl: "1800"}), {code: "invalid_reply"})
  for (const [name, wrong] of [["counter", 9], ["authorityKeyHex", "ff"], ["signingBytesHex", "ff"],
    ["signingBytesSha256", "0".repeat(64)], ["currentStateSha256", other], ["expectedStateSha256", other]])
    assert.deepEqual(checked(changing(reply(), name, [reply()[name], wrong])), checked(reply()), name)
  for (const [name, wrong] of [["priorVerifierSha256", other], ["operation", "readValue"]]) {
    const row = changing(change, name, [change[name], wrong])
    assert.deepEqual(checked({...reply(), verifierChanges: [row]}).verifierChanges, [change])
  }
})

function driver(patch = {}, replies = {}) {
  const calls = []
  const receipt = {transactionId, contractAddress, event: "Maintain", height: "7", blockHash: "6".repeat(64),
    finalizedHeight: "8", finalizedHash: "7".repeat(64), contractStateSha256: "4".repeat(64)}
  const phases = {prepare: "Prepared", submit: "Submitted", observe: "AwaitingCas", commit: "Committed",
    cancel: "Cancelled"}
  return {
    profile, attemptId, contractAddress, event: "Maintain", authorized: true, calls,
    wait: async () => {},
    checkpoint: async id => { calls.push(["checkpoint", id]) },
    async step(command) {
      calls.push(command)
      return {abiVersion: 1, profile, attemptId, contractAddress, event: "Maintain", transactionId,
        status: "step_done", busy: false, durableAcknowledged: true, phase: phases[command],
        ...(command === "observe" || command === "commit" ? {receipt} : {}),
        ...(command === "commit" ? {privateCommitted: true, privateAcknowledged: true} : {}),
        ...replies[command]}
    },
    ...patch
  }
}

test("authorized maintenance submits once, after its checkpoint, and commits the finalized receipt", async () => {
  const fresh = driver()
  const result = await transactions(fresh).submit()
  assert.deepEqual(fresh.calls, ["prepare", ["checkpoint", transactionId], "submit", "observe", "commit"])
  assert.equal(result.finalizedHeight, 7n)
  assert.equal(result.transactionId, transactionId)
})

test("only an explicitly authorized maintenance driver can submit", () => {
  for (const authorized of [undefined, false, "true", 1])
    assert.equal(transactions(driver({authorized})).submit, undefined)
})

test("maintenance with a crossed event or lost acknowledgement stays uncertain", async () => {
  const crossed = driver({}, {submit: {event: "Call"}})
  await assert.rejects(transactions(crossed).submit(), {code: "uncertain", attemptId})
  assert.deepEqual(crossed.calls.slice(-1), ["submit"])
  const lost = driver({}, {submit: {phase: "Uncertain"}})
  await assert.rejects(transactions(lost).submit(), {code: "uncertain", attemptId})
  assert.equal(lost.calls.filter(call => call === "submit").length, 1)
})

test("a failed checkpoint cancels maintenance before broadcast", async () => {
  const failed = driver({checkpoint: async () => { throw new Error("disk") }})
  await assert.rejects(transactions(failed).submit(), {code: "provider_failed"})
  assert.deepEqual(failed.calls, ["prepare", "cancel"])
})

test("wallet approval binds the maintenance event", async () => {
  const policy = {entrypoint: null, intentSha256: "9".repeat(64), networkId: "undeployed", maxDust: "1000000"}
  const request = {requestId: "1", capability: "wallet", operation: "funding.native.v1", profile, attemptId,
    contractAddress, event: "Maintain", ...policy}
  const decide = event => approvals({profile, attemptId, contractAddress, ...policy, event}, async () => true)
  assert.equal(await decide("Maintain")(request), true)
  await assert.rejects(decide("Deploy")(request), {code: "invalid_reply"})
  await assert.rejects(decide("Maintain")({...request, event: "Call"}), {code: "invalid_reply"})
  await assert.rejects(decide("Upgrade")({...request, event: "Upgrade"}), {code: "invalid_reply"})
})
