import assert from "node:assert/strict"
import {createReadStream} from "node:fs"
import {createRequire} from "node:module"
import {pathToFileURL} from "node:url"

const [bindingPath, framesPath, resultsPath] = process.argv.slice(2)
if (process.argv.length !== 5) {
  throw new Error("Usage: node sdk-inspect-readback.mjs BINDING_PATH INSPECTION_FRAMES RESULTS")
}

const bindingUrl = pathToFileURL(bindingPath)
const {binding, client, schema} = await import(bindingUrl.href)
const sdkPath = createRequire(bindingUrl).resolve("@noctium/sdk")
const {protocolVersions, SdkError} = await import(pathToFileURL(sdkPath).href)
assert.equal(binding.contract, "ConstructorPreflight")
assert.equal(binding.entrypoint, "inspect")
assert.deepEqual(Reflect.ownKeys(schema.witnesses), [])

async function* rows(path, label) {
  let pending = ""
  for await (const chunk of createReadStream(path, {encoding: "utf8", highWaterMark: 16 * 1024})) {
    const pieces = (pending + chunk).split("\n")
    pending = pieces.pop()
    assert(pending.length <= 256, `${label} row exceeds 256 characters`)
    yield* pieces
  }
  assert.equal(pending, "", `${label} final row lacks its LF terminator`)
}

async function nextRow(stream, expected, label) {
  const row = await stream.next()
  assert(!row.done, `Missing ${label}`)
  assert.equal(row.value, JSON.stringify(expected), `Noncanonical or out-of-order ${label}`)
  return JSON.parse(row.value)
}

const capabilities = ["read", "transact"]
const testReceipt = Object.freeze({})
let inspection
let storedState
let dispatches = 0
const app = client({...protocolVersions, binding, capabilities}, capabilities, {
  async deploy() {
    assert.fail("Inspection invoked deploy")
  },
  async submit(call) {
    dispatches++
    assert.deepEqual(call.public, inspection.publicInput, "Inspection transport received another public input")
    assert.deepEqual(call.private, inspection.privateInput, "Inspection transport received another private input")

    // These refusals exercise SDK routing only. The native replay checks actual Rust refusal behavior.
    if (!call.public.allowCall || storedState.spent) {
      const reason = call.public.allowCall ? "spent" : "permission"
      throw Object.assign(new SdkError("rejected"), {reason})
    }

    if (inspection.checkUndeclaredWitness) {
      await assert.rejects(async () => call.respond("unexpected", {}, {}), {code: "invalid_reply"})
    }
    assert(inspection.nativeReply, "A refusal frame has no native success reply")
    const [result, successor] = inspection.nativeReply
    storedState = successor
    return {receipt: testReceipt, result}
  },
  async read() {
    return storedState
  },
})

const cases = [
  {allowCall: false, spent: false, refusal: "permission"},
  {allowCall: false, spent: true, refusal: "permission"},
  {allowCall: true, spent: false},
  {allowCall: true, spent: true, refusal: "spent"},
]
const frames = rows(framesPath, "Inspection corpus")
const results = rows(resultsPath, "Native result corpus")
try {
  for (let seed = 0; seed < 65536; seed++) {
    const amount = BigInt(seed)
    const decimal = String(seed)
    const nativeReply = await nextRow(results, [{amountResult: decimal}, {initialAmount: decimal, spent: true}],
      `native result for seed ${seed}`)
    for (const {allowCall, spent, refusal} of cases) {
      const label = `seed ${seed}, allowCall=${allowCall}, spent=${spent}`
      const [publicInput, privateInput, state] = await nextRow(frames,
        [{allowCall}, {}, {initialAmount: decimal, spent}, {amountResult: decimal}], `inspection frame for ${label}`)
      inspection = {publicInput, privateInput, nativeReply: refusal ? undefined : nativeReply}
      storedState = state
      const priorDispatches = dispatches
      const input = {public: {allowCall}, private: {}, witnesses: {}}
      if (refusal) {
        await assert.rejects(() => app.submit(input), {code: "rejected", reason: refusal}, `Synthetic refusal for ${label}`)
        assert.deepEqual(await app.read(), {initialAmount: amount, spent}, `State after synthetic refusal for ${label}`)
      } else {
        const {receipt, result} = await app.submit(input)
        assert.equal(receipt, testReceipt, `Transport receipt for ${label}`)
        assert.deepEqual(result, {amountResult: amount}, `Decoded native result for ${label}`)
        assert.deepEqual(await app.read(), {initialAmount: amount, spent: true}, `Decoded native successor for ${label}`)
      }
      assert.equal(dispatches, priorDispatches + 1, `Submit dispatch count for ${label}`)
    }
  }
  assert((await frames.next()).done, "Unexpected extra inspection frame")
  assert((await results.next()).done, "Unexpected extra native result")
} finally {
  await Promise.all([frames.return(), results.return()])
}

const result = {amountResult: "19"}
const successor = {initialAmount: "19", spent: true}
const before = {initialAmount: "19", spent: false}
const validInput = {public: {allowCall: true}, private: {}, witnesses: {}}
const invalidReply = {code: "invalid_reply"}
for (const [label, badResult] of [
  ["noncanonical amount", {amountResult: "019"}],
  ["result of the wrong type", {amountResult: 19}],
  ["state in place of result", successor],
]) {
  inspection = {publicInput: {allowCall: true}, privateInput: {}, nativeReply: [badResult, successor]}
  storedState = before
  await assert.rejects(() => app.submit(validInput), invalidReply, `Submit rejects a ${label}`)
}
for (const [label, badState] of [
  ["noncanonical amount", {...successor, initialAmount: "019"}],
  ["spent value of the wrong type", {...successor, spent: "true"}],
  ["result in place of state", result],
]) {
  inspection = {publicInput: {allowCall: true}, privateInput: {}, nativeReply: [result, badState]}
  storedState = before
  const submitted = await app.submit(validInput)
  assert.deepEqual(submitted.result, {amountResult: 19n})
  await assert.rejects(() => app.read(), invalidReply, `Read rejects a ${label}`)
}

inspection = {
  publicInput: {allowCall: true},
  privateInput: {},
  nativeReply: [result, successor],
}
storedState = before
const priorDispatches = dispatches
for (const input of [
  {...validInput, public: {}},
  {...validInput, public: Object.create({allowCall: true})},
  {...validInput, public: {allowCall: "true"}},
  {...validInput, private: null},
  {...validInput, witnesses: null},
]) {
  await assert.rejects(() => app.submit(input), {code: "invalid_value"}, "Submit rejects malformed invocation")
  assert.equal(dispatches, priorDispatches, "Malformed invocation reached the submit transport")
}

inspection.checkUndeclaredWitness = true
inspection.nativeReply = [{...result, extra: 1}, {...successor, extra: 1}]
const projected = await app.submit({
  public: {...validInput.public, extra: 1},
  private: {extra: 1},
  witnesses: {unexpected() { assert.fail("Undeclared witness was invoked") }},
})
assert.equal(dispatches, priorDispatches + 1)
assert.deepEqual(projected.result, {amountResult: 19n})
assert.deepEqual(await app.read(), {initialAmount: 19n, spent: true})
