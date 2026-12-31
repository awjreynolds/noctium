import assert from "node:assert/strict"
import {openRecoveryHost} from "@noctium/sdk/transaction-host"
import {test} from "node:test"
import {boolean, entrypoint, ledgerList, ledgerMap, ledgerSet, nativeBoolMap, noResult, protocolVersions, record, recoveryTransport,
  structBoolean, structInteger, structure} from "@noctium/sdk"

const binding = {profile: "midnight-ledger-10-zkir-4.0.0-rc.2", contract: "Test.MapRecovery", entrypoint: "read"}
const capabilities = ["recover", "read"]
const host = {...protocolVersions, binding, capabilities}
const state = record({spent: nativeBoolMap})
const appClient = entrypoint(binding, {
  public: record({}), private: record({}), witnesses: {}, constructor: record({}), result: noResult, state
})
const attemptId = "e".repeat(64)
const transactionId = "f".repeat(64)
const contractAddress = "1".repeat(64)
const planSha256 = "5".repeat(64)
const receipt = {attemptId, transactionId, contractAddress, finalizedHeight: 7n,
  finalizedHash: "a".repeat(64), contractStateSha256: "b".repeat(64)}

function makeApp(overrides = {}) {
  const source = {
    attemptId, transactionId, contractAddress, planSha256,
    async recover() { return receipt },
    readMap(request) {
      return {abiVersion: 1, kind: "mapLookup", found: true, value: true}
    },
    ...overrides
  }
  return {app: appClient(host, capabilities, recoveryTransport(state, source)), source}
}

test("native bool map recovery distinguishes false from a missing key", async () => {
  const requests = []
  const {app} = makeApp({readMap(request) {
    requests.push(request)
    return request.key === "7"
      ? {abiVersion: 1, kind: "mapLookup", found: true, value: false}
      : {abiVersion: 1, kind: "mapLookup", found: false, value: null}
  }})
  await app.recover(attemptId)
  const recovered = await app.read()
  assert.equal(recovered.spent.get(7n), false)
  assert.equal(recovered.spent.get(8n), undefined)
  assert.deepEqual(requests.map(({abiVersion, name, keys, key, planSha256: plan, stateSha256}) =>
    ({abiVersion, name, keys, key, planSha256: plan, stateSha256})), [
      {abiVersion: 1, name: "spent", keys: [], key: "7", planSha256, stateSha256: receipt.contractStateSha256},
      {abiVersion: 1, name: "spent", keys: [], key: "8", planSha256, stateSha256: receipt.contractStateSha256}
    ])
})

test("invalid map keys fail before dispatch", async () => {
  let requests = 0
  const {app} = makeApp({readMap() { requests++; return {abiVersion: 1, kind: "mapLookup", found: true, value: true} }})
  await app.recover(attemptId)
  const recovered = await app.read()
  for (const key of ["7", -1n, 1, 52435875175126190479447740508185965837690552500527637822603658699938581184513n]) assert.throws(() => recovered.spent.get(key))
  assert.equal(requests, 0)
})

test("new recovery and abort revoke recovered map access", async () => {
  let resolveRecovery
  let requests = 0
  const controller = new AbortController()
  const {app} = makeApp({recover() { return new Promise(resolve => { resolveRecovery = resolve }) },
    readMap() { requests++; return {abiVersion: 1, kind: "mapLookup", found: true, value: true} }})
  const first = app.recover(attemptId)
  resolveRecovery(receipt)
  await first
  const recovered = await app.read()
  const replacement = app.recover(attemptId)
  assert.throws(() => recovered.spent.get(7n))
  resolveRecovery(receipt)
  await replacement
  const next = await app.read()
  assert.equal(next.spent.get(7n), true)
  const abortedRead = await app.read({signal: controller.signal})
  controller.abort()
  assert.throws(() => abortedRead.spent.get(7n))
  assert.equal(requests, 1)
})

test("a malicious map reply getter that starts recovery revokes the lookup", async () => {
  let latest
  const {app} = makeApp({readMap() {
    return {abiVersion: 1, kind: "mapLookup", get found() {
      latest = app.recover(attemptId)
      return true
    }, value: true}
  }})
  await app.recover(attemptId)
  const recovered = await app.read()
  assert.throws(() => recovered.spent.get(7n))
  await latest
})

for (const reply of [null, {}, {abiVersion: 2, kind: "mapLookup", found: true, value: true},
  {abiVersion: 1, kind: "cell", found: true, value: true},
  {abiVersion: 1, kind: "mapLookup", found: false, value: true},
  {abiVersion: 1, kind: "mapLookup", found: true, value: null}]) {
  test(`malformed map lookup reply is rejected (${String(reply)})`, async () => {
    const {app} = makeApp({readMap() { return reply }})
    await app.recover(attemptId)
    const recovered = await app.read()
    assert.throws(() => recovered.spent.get(7n), {code: "invalid_reply"})
  })
}

test("missing readMap and provider failures are sanitized", async () => {
  const missing = makeApp()
  delete missing.source.readMap
  await missing.app.recover(attemptId)
  await assert.rejects(missing.app.read(), {code: "unavailable_capability"})

  const throwing = makeApp({readMap() { throw new Error("private map provider detail") }})
  await throwing.app.recover(attemptId)
  const throwingState = await throwing.app.read()
  assert.throws(() => throwingState.spent.get(7n), error =>
    error.code === "provider_failed" && !error.message.includes("private map provider detail"))
})

test("map lookups never dispatch through readCell", async () => {
  let mapReads = 0
  const {app} = makeApp({readMap() { mapReads++; return {abiVersion: 1, kind: "mapLookup", found: true, value: true} },
    readCell() { assert.fail("map lookup dispatched through readCell") }})
  await app.recover(attemptId)
  const recovered = await app.read()
  assert.equal(recovered.spent.get(7n), true)
  assert.equal(mapReads, 1)
})

test("recovery still decodes tagged record cells and rejects an untagged reply", async () => {
  const pair = structure("Pair", {enabled: structBoolean, amount: structInteger(65535n)})
  const stored = record({flat: pair, nested: structure("Envelope", {item: pair})})
  const client = entrypoint(binding, {
    public: record({}), private: record({}), witnesses: {}, constructor: record({}), result: noResult, state: stored
  })
  const values = {flat: {enabled: true, amount: 65535n}, nested: {item: {enabled: false, amount: 513n}}}
  const encoded = stored.encode(values)
  const {source} = makeApp({readCell({name}) {
    return {abiVersion: protocolVersions.abiVersion, kind: "cell", value: encoded[name]}
  }})
  const app = client(host, capabilities, recoveryTransport(stored, source))
  await app.recover(attemptId)
  assert.deepEqual(await app.read(), values)
  encoded.nested = values.nested
  await assert.rejects(app.read(), {code: "invalid_reply"})
})

test("snapshot collections refuse point recovery before the provider sees a request", async () => {
  for (const field of [ledgerMap(boolean, boolean), ledgerSet(boolean), ledgerList(boolean)]) {
    let requests = 0
    const {source} = makeApp({readMap() { requests++ }, readCell() { requests++ }})
    const stored = record({items: field})
    const transport = recoveryTransport(stored, source)
    await transport.recover(attemptId)
    await assert.rejects(transport.read(), {code: "unavailable_capability"})
    assert.equal(requests, 0)
    assert.throws(() => stored.decode({items: []}), {code: "invalid_value"})
  }
})

test("transaction host forwards the map reader and revokes the view on close", async () => {
  const worker = {
    metadata: {...host, contractAddress}, attemptId, close() {},
    async openRecovery() {
      return {
        identity: {attemptId, transactionId, contractAddress, planSha256},
        transaction: {async recover() { return receipt }}, close() {},
        readCell() { assert.fail("unexpected cell") },
        readMap(request) {
          assert.equal(this.identity.planSha256, request.planSha256)
          return {abiVersion: 1, kind: "mapLookup", found: true, value: false}
        }
      }
    }
  }
  const session = openRecoveryHost({binding, state}, worker)
  const app = appClient(session.host, capabilities, session.transport)
  await app.recover(attemptId)
  const {spent} = await app.read()
  assert.equal(spent.get(1n), false)
  await session.close()
  assert.throws(() => spent.get(1n), {code: "unavailable_capability"})
})
