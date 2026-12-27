import assert from "node:assert/strict"
import {createHash} from "node:crypto"
import {readFileSync} from "node:fs"
import {runInNewContext} from "node:vm"
import {test} from "node:test"

const nodeSource = readFileSync(new URL("../../node/tests/pair-witness-replay.mjs", import.meta.url), "utf8")
const webSource = readFileSync(new URL("../../web/tests/pair-witness-replay.mjs", import.meta.url), "utf8")

function declaration(source, name) {
  const match = source.match(new RegExp(`^(?:async )?function ${name}\\b[\\s\\S]*?^\\}`, "m"))
  assert.ok(match, `missing source helper ${name}`)
  return match[0]
}

function loadHelpers(source, names, dependencies = {}) {
  const body = names.map(name => declaration(source, name)).join("\n")
  return runInNewContext(`${body}\n({${names.join(",")}})`, {assert, ...dependencies})
}

const sha256 = bytes => createHash("sha256").update(bytes).digest("hex")
const encode = value => Buffer.from(JSON.stringify(value))
const parse = bytes => JSON.parse(bytes.toString("utf8"))
const planSha256 = "c".repeat(64)
const contractAddress = "a".repeat(64)
const transactionId = "b".repeat(64)
const notEqual = (actual, expected) => ({name: "AssertionError", actual, expected})

function nodeHelpers(source = nodeSource) {
  const driverAssert = {
    ok: assert.ok,
    equal: assert.equal,
    deepEqual(actual, expected) {
      // Remove VM realm prototypes without changing primitive types.
      assert.deepEqual(structuredClone(actual), structuredClone(expected))
    }
  }
  return loadHelpers(source, ["checkInclusion", "finalized"], {
    assert: driverAssert, Buffer, BigInt, parse, digest: sha256, json: encode,
    protocolVersions: {abiVersion: 1}, pairPlanSha256: planSha256
  })
}

function inclusionFixture() {
  const receipt = {transactionId, contractAddress, finalizedHeight: 14n, finalizedHash: "d".repeat(64),
    contractStateSha256: "e".repeat(64)}
  const native = {transactionId, contractAddress, height: "14", blockHash: receipt.finalizedHash,
    contractStateSha256: receipt.contractStateSha256}
  return {receipt, native}
}

function finalizedFixture({state = Buffer.from("pair-final-state"), cellValue = "14", phase = "Committed",
    durableAcknowledged = true, privateAcknowledged = true, privateCommitted = true} = {}) {
  const receipt = {event: "Call", transactionId, contractAddress, height: "14", blockHash: "d".repeat(64),
    finalizedHeight: "14", finalizedHash: "d".repeat(64), extrinsicHash: "f".repeat(64), extrinsicIndex: 2,
    contractStateSha256: sha256(state), contractStateBytes: state.length}
  const status = {phase, durableAcknowledged, privateAcknowledged, privateCommitted, receipt, transactionId}
  const cellRequests = []
  const client = {
    advance: () => encode(status),
    finalizedState: () => state,
    receiptCell(bytes, plan) {
      cellRequests.push({request: parse(bytes), plan})
      return encode({abiVersion: 1, kind: "cell", value: cellValue})
    }
  }
  return {client, receipt, cellRequests, state}
}

test("Node driver inclusion assertion checks native receipt identity and finality", () => {
  const {checkInclusion} = nodeHelpers()
  const {receipt, native} = inclusionFixture()
  assert.doesNotThrow(() => checkInclusion(receipt, native))
  assert.throws(() => checkInclusion({...receipt, transactionId: "9".repeat(64)}, native),
    notEqual("9".repeat(64), transactionId))
  assert.throws(() => checkInclusion(receipt, {...native, height: "13"}), notEqual(14n, 13n))
})

test("Node finalized assertion accepts committed state and checks its receipt cell", () => {
  const {finalized} = nodeHelpers()
  const fixture = finalizedFixture()
  const returned = finalized(fixture.client, "Call", contractAddress, 14n, Buffer.from("plan"))
  assert.equal(returned.event, "Call")
  assert.equal(returned.transactionId, transactionId)
  assert.equal(returned.contractStateBytes, fixture.state.length)
  assert.deepEqual(fixture.cellRequests, [{request: {abiVersion: 1, name: "total", keys: [],
    planSha256, stateSha256: fixture.receipt.contractStateSha256}, plan: Buffer.from("plan")}])
})

test("Node finalized assertion rejects wrong state digest, cell value, or commit status", () => {
  const {finalized} = nodeHelpers()
  const badState = finalizedFixture()
  badState.client.finalizedState = () => Buffer.from("fake-final-state")
  assert.throws(() => finalized(badState.client, "Call", contractAddress, 14n, Buffer.from("plan")),
    notEqual(sha256(Buffer.from("fake-final-state")), badState.receipt.contractStateSha256))
  const badCell = finalizedFixture({cellValue: "13"})
  assert.throws(() => finalized(badCell.client, "Call", contractAddress, 14n, Buffer.from("plan")),
    notEqual({abiVersion: 1, kind: "cell", value: "13"}, {abiVersion: 1, kind: "cell", value: "14"}))
  const badStatus = finalizedFixture({privateCommitted: false})
  assert.throws(() => finalized(badStatus.client, "Call", contractAddress, 14n, Buffer.from("plan")),
    {name: "AssertionError", operator: "==", message: /assert\.ok\(status\.phase === 'Committed'/})
})

function webHelpers(source = webSource) {
  return loadHelpers(source, ["check", "checkPair", "privateValue", "attemptRow", "finality"], {
    BigInt, Number, String, Object, RegExp, TextDecoder,
    pairNamespace: "pair-state", pairKey: "saved",
    digest: async bytes => sha256(bytes),
    decode: bytes => JSON.parse(new TextDecoder().decode(bytes))
  })
}

const pairWire = amount => ({kind: "struct", id: "TypedWitness.Pair", fields: [
  {name: "amount", value: {kind: "uint", maximum: "255", value: String(amount)}},
  {name: "okay", value: {kind: "bool", value: true}}
]})

test("Web driver pair assertion checks the generated pair wire shape", () => {
  const {checkPair} = webHelpers()
  assert.doesNotThrow(() => checkPair(pairWire(7)))
  assert.throws(() => checkPair(pairWire(8)))
  assert.throws(() => checkPair({...pairWire(7), id: "Other"}))
})

test("Web driver private state assertion handles empty and committed state", async () => {
  const {privateValue} = webHelpers()
  assert.equal(await privateValue({async read(path) {
    assert.equal(path, "state/pair-state")
    return undefined
  }}, 0n), 0n)
  const state = {revision: 1n, values: {saved: {type: "UIntRange<256>", value: "14"}}}
  assert.equal(await privateValue({async read() { return state }}, 14n), 14n)
  await assert.rejects(privateValue({async read() { return {...state, revision: 2n} }}, 14n))
  await assert.rejects(privateValue({async read() {
    return {revision: 1n, values: {...state.values, extra: {type: "other", value: "1"}}}
  }}, 14n))
})

test("Web driver attempt row assertion verifies journal bytes, phase, and identity", async () => {
  const {attemptRow} = webHelpers()
  const attemptId = "1".repeat(64)
  const id = "2".repeat(64)
  const record = {phase: "Uncertain", identity: {attemptId, transactionId: id, baseRevision: "r0"}, cas: null}
  const bytes = new TextEncoder().encode(JSON.stringify(record))
  const row = {phase: "Uncertain", bytes, digest: sha256(bytes), revision: 3n, body: "saved"}
  const result = await attemptRow({async read(key) {
    assert.equal(key, "attempt/" + attemptId)
    return row
  }}, {attemptId, transactionId: id}, "Uncertain", "r0")
  assert.equal(result.revision, 3n)
  assert.equal(result.body, "saved")
  assert.deepEqual(result.record, record)
  assert.ok(bytes.every(byte => byte === 0), "attempt bytes are cleared after verification")

  const bad = {...row, bytes: new TextEncoder().encode(JSON.stringify(record)), digest: "0".repeat(64)}
  await assert.rejects(attemptRow({async read() { return bad }}, {attemptId, transactionId: id}, "Uncertain", "r0"))
  assert.ok(bad.bytes.every(byte => byte === 0))
})

function finalityFixture({event = "Call", extrinsicIndex = 2, contractStateBytes = 48} = {}) {
  const receipt = {transactionId, contractAddress, finalizedHeight: 14n, finalizedHash: "d".repeat(64),
    contractStateSha256: "e".repeat(64)}
  const nativeReceipt = {event, transactionId, contractAddress, height: "14", blockHash: receipt.finalizedHash,
    finalizedHeight: "14", finalizedHash: receipt.finalizedHash, extrinsicHash: "f".repeat(64),
    extrinsicIndex, contractStateBytes, contractStateSha256: receipt.contractStateSha256}
  return {receipt, status: {receipt: nativeReceipt}}
}

test("Web driver finality assertion checks inclusion, extrinsic bounds, and state size", () => {
  const {finality} = webHelpers()
  const fixture = finalityFixture()
  const result = finality(fixture.status, "Call", fixture.receipt)
  assert.equal(result.event, "Call")
  assert.equal(result.extrinsicIndex, 2)
  assert.equal(result.contractStateBytes, 48)
  assert.throws(() => finality(finalityFixture({event: "Deploy"}).status, "Call", fixture.receipt))
  assert.throws(() => finality(finalityFixture({extrinsicIndex: 2 ** 32}).status, "Call", fixture.receipt))
  assert.throws(() => finality(finalityFixture({contractStateBytes: 0}).status, "Call", fixture.receipt))
})

test("in-memory Node digest mutation is killed by the finalized-state test", () => {
  const needle = "assert.equal(digest(state), receipt.contractStateSha256);"
  assert.equal(nodeSource.split(needle).length, 2)
  const mutant = nodeHelpers(nodeSource.replace(needle, "void digest(state);"))
  const fixture = finalizedFixture()
  fixture.client.finalizedState = () => Buffer.from("fake-final-state")
  const testExpectation = () => assert.throws(() =>
    mutant.finalized(fixture.client, "Call", contractAddress, 14n, Buffer.from("plan")),
    notEqual(sha256(Buffer.from("fake-final-state")), fixture.receipt.contractStateSha256))
  assert.throws(testExpectation, /Missing expected exception/)
})

test("in-memory Web pair-value mutation is killed by the pair wire test", () => {
  const needle = 'request.fields[0].value.value === "7" && '
  assert.equal(webSource.split(needle).length, 2)
  const mutant = webHelpers(webSource.replace(needle, ""))
  const testExpectation = () => assert.throws(() => mutant.checkPair(pairWire(8)))
  assert.throws(testExpectation, /Missing expected exception/)
})
