import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import {createRequire} from "node:module"
import {pathToFileURL} from "node:url"

const [bindingPath, framesPath, cellsPath] = process.argv.slice(2)
if (process.argv.length !== 5) {
  throw new Error("Usage: node sdk-constructor-abi.mjs BINDING_PATH FRAMES CELLS")
}

const bindingUrl = pathToFileURL(bindingPath)
const {binding, client, schema} = await import(bindingUrl.href)
const {constructor, state} = schema
assert.equal(binding.contract, "ConstructorPreflight")
assert.equal(binding.entrypoint, "inspect")
assert.deepEqual(constructor.names, ["seedValue"])
assert.deepEqual(state.names, ["initialAmount", "spent"])
assert.deepEqual(Reflect.ownKeys(schema.witnesses), [])

const rowCount = 65536
async function readRows(path, label) {
  const rows = (await readFile(path, "utf8")).split("\n")
  assert.equal(rows.length, rowCount + 1, `${label} must contain exactly ${rowCount} LF-terminated rows`)
  assert.equal(rows.pop(), "", `${label} has data after the final LF`)
  return rows
}

function checkRow(codec, row, decoded, wire, label) {
  assert.equal(row, JSON.stringify(wire), `${label} has a missing or noncanonical frame`)
  assert.deepEqual(codec.decode(JSON.parse(row)), decoded, `${label} decoded values`)
  const encoded = codec.encode(decoded)
  assert.deepEqual(encoded, wire, `${label} encoded values`)
  assert.equal(JSON.stringify(encoded), row, `${label} encoded frame`)
}

const [frames, cells] = await Promise.all([
  readRows(framesPath, "Constructor corpus"),
  readRows(cellsPath, "Native initial-state corpus"),
])
const invalidValue = {code: "invalid_value"}
const nonRecords = [null, undefined, [], true, "", 19]
const invalidAmounts = {
  encode: [-1n, 65536n, 65537n, 19, "19", null, undefined, false, [], {}],
  decode: ["", "-0", "-1", "00", "019", "+19", "19.0", "1e1", "0x13", " 19",
    "19 ", "19\n", "19\r", "１９", "65536", "99999999999999999999",
    19n, 19, null, undefined, false, [], {}],
}
const badDeployInputs = [...nonRecords, {}, Object.create({seedValue: 19n}),
  ...invalidAmounts.encode.map(seedValue => ({seedValue}))]

for (const direction of ["encode", "decode"]) {
  const amount = direction === "encode" ? 19n : "19"
  const projectedAmount = direction === "encode" ? "19" : 19n
  for (const value of nonRecords) {
    assert.throws(() => constructor[direction](value), invalidValue, `Constructor ${direction} requires a record`)
    assert.throws(() => state[direction](value), invalidValue, `State ${direction} requires a record`)
  }
  for (const value of [{}, Object.create({seedValue: amount})]) {
    assert.throws(() => constructor[direction](value), invalidValue,
      `Constructor ${direction} requires an own seedValue`)
  }
  for (const value of [
    {spent: false}, {initialAmount: amount},
    Object.assign(Object.create({initialAmount: amount}), {spent: false}),
    Object.assign(Object.create({spent: false}), {initialAmount: amount}),
  ]) {
    assert.throws(() => state[direction](value), invalidValue, `State ${direction} requires both own fields`)
  }
  for (const value of invalidAmounts[direction]) {
    const label = `${direction} rejects ${typeof value} ${String(value)}`
    assert.throws(() => constructor[direction]({seedValue: value}), invalidValue, `Constructor ${label}`)
    assert.throws(() => state[direction]({initialAmount: value, spent: false}), invalidValue, `State ${label}`)
  }
  for (const spent of [0, 1, "false", "true", null, undefined]) {
    assert.throws(() => state[direction]({initialAmount: amount, spent}), invalidValue,
      `State ${direction} requires a boolean spent`)
  }
  const extraField = {get unrelated() { throw new Error("Projected record accessed an unrelated field") }}
  assert.deepEqual(constructor[direction](Object.assign(Object.create(extraField), {seedValue: amount, extra: 1})),
    {seedValue: projectedAmount})
  assert.deepEqual(state[direction](Object.assign(Object.create(extraField), {
    initialAmount: amount, spent: true, extra: 1,
  })), {initialAmount: projectedAmount, spent: true})
}

const sdkPath = createRequire(bindingUrl).resolve("@noctium/sdk")
const {protocolVersions} = await import(pathToFileURL(sdkPath).href)
const capabilities = ["read", "transact"]
const deploymentReceipt = Object.freeze({})
const dispatched = []
let stateReply
let resultReply
const app = client({...protocolVersions, binding, capabilities}, capabilities, {
  async deploy(wire) {
    dispatched.push(wire)
    return deploymentReceipt
  },
  async read() {
    return stateReply
  },
  async submit(call) {
    assert.deepEqual(call.public, {allowCall: true})
    assert.deepEqual(call.private, {})
    await assert.rejects(async () => call.respond("unexpected", {}, {}), {code: "invalid_reply"})
    return {receipt: deploymentReceipt, result: resultReply}
  },
})

for (let seed = 0; seed < rowCount; seed++) {
  const amount = BigInt(seed)
  const decimal = String(seed)
  checkRow(constructor, frames[seed], {seedValue: amount}, {seedValue: decimal}, `Constructor seed ${seed}`)
  checkRow(state, cells[seed], {initialAmount: amount, spent: false},
    {initialAmount: decimal, spent: false}, `Native initial state for seed ${seed}`)
  stateReply = JSON.parse(cells[seed])
  assert.deepEqual(await app.read(), {initialAmount: amount, spent: false}, `Readback for seed ${seed}`)
}

for (const input of badDeployInputs) {
  await assert.rejects(async () => app.deploy(input), invalidValue, "Deploy rejects invalid constructor input")
  assert.equal(dispatched.length, 0, "Invalid constructor input reached the deploy transport")
}
assert.equal(await app.deploy({seedValue: 19n, extra: 1}), deploymentReceipt)
assert.deepEqual(dispatched, [JSON.parse(frames[19])], "Deploy sends only the canonical constructor frame")

stateReply = JSON.parse(cells[19])
assert.deepEqual(await app.read(), {initialAmount: 19n, spent: false})
stateReply = {...stateReply, spent: "false"}
await assert.rejects(() => app.read(), {code: "invalid_reply"})

const input = {
  public: {allowCall: true, extra: 1},
  private: {extra: 1},
  witnesses: {unexpected() { assert.fail("Undeclared witness was invoked") }},
}
resultReply = {amountResult: "19"}
assert.deepEqual(await app.submit(input), {receipt: deploymentReceipt, result: {amountResult: 19n}})
resultReply = {amountResult: "019"}
await assert.rejects(() => app.submit(input), {code: "invalid_reply"})
